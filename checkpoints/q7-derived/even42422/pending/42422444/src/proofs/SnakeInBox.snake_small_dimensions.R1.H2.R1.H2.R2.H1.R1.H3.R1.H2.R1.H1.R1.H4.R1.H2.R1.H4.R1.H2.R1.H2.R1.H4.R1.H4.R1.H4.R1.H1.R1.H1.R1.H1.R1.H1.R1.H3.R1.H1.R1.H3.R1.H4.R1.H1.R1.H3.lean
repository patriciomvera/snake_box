import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s29343 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987273641295883) (lf 7674737340853250474026) (lf 90117)) (node (lf 95119232770189) (lf 864785691555921964) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995624981) (lf 1026940568519524436) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 7305631306099873546252) (lf 2039929) (lf 2039929))) (node (node (lf 11544002701) (lf 123155772080156) (lf 909834883848290372) (lf 11544002701)) (node (lf 9076653869361651925142) (lf 900819986669961270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867162) (lf 972858891627593748) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 828752501322055700) (lf 3277079) (lf 3277079))) (node (node (lf 10404224881745549475850) (lf 1144000075715477532) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 869299194305118384) (lf 981886979388637242) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 972886379418288198) (lf 1859683) (lf 1859683)) (node (lf 3359043) (lf 7453367393773962166294) (lf 3359043) (lf 3359043))) (node (node (lf 2617548835) (lf 136352327729216) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 109956934762568) (lf 57730333745221) (lf 57730333745221)) (node (lf 15973761226) (lf 936849886690279432) (lf 15973761226) (lf 15973761226)) (node (lf 3482023) (lf 882793494874718240) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106663500726404) (lf 981886979388424203) (lf 7969903263730184568880) (lf 106663500726404)) (node (lf 4228243495) (lf 94563771973676) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 1117012562409111638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 208915397443676) (lf 8191120057635816423436) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1543675923) (lf 819740899189112860) (lf 999907975907491910) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 981884780365381686) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853149) (lf 134702523744288) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 972878684514615316) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 9150611967044938924060) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 9150593969139103825978) (lf 14161633475) (lf 14161633475)) (node (lf 59930162520101) (lf 5903588682303826657288) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490125) (lf 8781587010278994346006) (lf 3490125) (lf 3490125))) (node (node (lf 6778363941) (lf 15435874380) (lf 6778363941) (lf 6778363941)) (node (lf 119311039013001) (lf 1026930672914841672) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040730801) (lf 891787499989942280) (lf 16040730801) (lf 16040730801)) (node (lf 3391869) (lf 882806693040783396) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221601413) (lf 125351037075467) (lf 909835988728627270) (lf 13221601413)) (node (lf 3959840787) (lf 1144008871808516140) (lf 3959840787) (lf 3959840787)) (node (lf 6510288981) (lf 9371972930014716657754) (lf 6510288981) (lf 6510288981)) (node (lf 140204243140798) (lf 8191246158425383026700) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5704491029) (lf 9150422815860589019164) (lf 5704491029) (lf 5704491029)) (node (lf 35738356244535) (lf 8486511180285328752694) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862875) (lf 134702523793446) (lf 140202833862875) (lf 140202833862875)) (node (lf 3506477) (lf 936830093333495828) (lf 3506477) (lf 3506477))) (node (node (lf 121506572181645) (lf 139649520484396) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 105558754033728) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273482279) (lf 7010438362724686807048) (lf 57731273482279) (lf 57731273482279)) (node (lf 3391835) (lf 7305703371390492999706) (lf 3391835) (lf 3391835))) (node (node (lf 127005875298467) (lf 123159932829786) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162629) (lf 119852807913548) (lf 59928820162629) (lf 59928820162629)) (node (lf 13651140118577370775602) (lf 6272559594774731063308) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 864776894657298443) (lf 828759099599880230) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1638537) (lf 1144034160575987723) (lf 122058139566174) (lf 1638537)) (node (lf 11437512784544503578646) (lf 8043618185729653817398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 1103490769484300296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 7969669061156398088212) (lf 3293449) (lf 3293449))) (node (node (lf 2214780949) (lf 9150485866255372320796) (lf 2214780949) (lf 2214780949)) (node (lf 140200551866551) (lf 900822185693216826) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944727638820388896) (lf 1103490773108179006) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391803) (lf 828753600967917590) (lf 3391803) (lf 3391803))) (node (node (lf 1827007) (lf 12482936890) (lf 1827007) (lf 1827007)) (node (lf 15436677319) (lf 1035933474257289280) (lf 15436677319) (lf 15436677319)) (node (lf 1108016365720846502) (lf 7969714090555602108424) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375461) (lf 7305658338692754096160) (lf 3375461) (lf 3375461))) (node (node (lf 26941055131685) (lf 7084369473998944649260) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 1026943867054456908) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147495) (lf 7969669056758351577100) (lf 8121147495) (lf 8121147495)) (node (lf 688139) (lf 7453376409769309945894) (lf 688139) (lf 688139))))) (node (node (node (node (lf 155659) (lf 100060658843659) (lf 891813893100847152) (lf 155659)) (node (lf 846773498580123812) (lf 8265006130714777223212) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12544200349672429731908) (lf 1026943867054456916) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 206716307046488) (lf 6272631652368769122316) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 647179) (lf 139648446742556) (lf 972885278631592004) (lf 647179)) (node (lf 136902151184567) (lf 8486403093894271664182) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 134702523662358) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 7969732111551181389844) (lf 3490073) (lf 3490073))) (node (node (lf 10537361555) (lf 1035913683047989276) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 1116994970223018042) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 1103512764146368586) (lf 6913024035) (lf 6913024035)) (node (lf 3162439) (lf 7674737329858134196246) (lf 3162439) (lf 3162439))) (node (node (lf 3422904355) (lf 13422477384) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852041) (lf 1035937872303718472) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 7674701293364533772296) (lf 7315693645) (lf 7315693645)) (node (lf 3506547) (lf 8781541979780278698016) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483101701) (lf 105558217064459) (lf 891817192172601406) (lf 2483101701)) (node (lf 11215908654132681342992) (lf 1144008871808434220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 1117015860944044118) (lf 1777753) (lf 1777753)) (node (lf 16376365244) (lf 891813890684928012) (lf 16376365244) (lf 16376365244))) (node (node (lf 10403094675) (lf 8264961085922410414108) (lf 8191291228506517274698) (lf 10403094675)) (node (lf 855787295844221082) (lf 1144014369366638646) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 1103492970118201376) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 7305793440084505690132) (lf 3211559) (lf 3211559))) (node (node (lf 10478164982626875818004) (lf 100067101294636) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 55530505150531) (lf 9150620990736868098106) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 5534689829625983565832) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 828750302701420570) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565637) (lf 14630469716) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882211819656) (lf 8412697192288196706376) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15973613744) (lf 7969930263337716285448) (lf 15973613744) (lf 15973613744)) (node (lf 3506557) (lf 7305766427282834440228) (lf 3506557) (lf 3506557)))) (node (node (node (lf 73735) (lf 119852807913483) (lf 108864000032838) (lf 73735)) (node (lf 12550824099) (lf 9371927868729675431980) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 9371972933313251541088) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 909804097522712588) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 864776895999770652) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956079) (lf 9371981917422762115126) (lf 69823350956079) (lf 69823350956079)) (node (lf 139653010940122) (lf 1103490772168654896) (lf 139653010940122) (lf 139653010940122)) (node (lf 3309873) (lf 7453178242589612261398) (lf 3309873) (lf 3309873))) (node (node (lf 8117414157133615939724) (lf 12214435894) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1026926274868248640) (lf 1630279) (lf 1630279)) (node (lf 61029808365607) (lf 675614717875765256) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539291) (lf 7674728324857902694426) (lf 3539291) (lf 3539291))) (node (node (lf 15436529831) (lf 139652607492186) (lf 15436529831) (lf 15436529831)) (node (lf 100344827939107644646129676) (lf 136347495596108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007219) (lf 7231790286609372577804) (lf 2007219) (lf 2007219)) (node (lf 85767678558219) (lf 882806693175001126) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 352267) (lf 1117018059967332363) (lf 7969885257028256448574) (lf 352267)) (node (lf 101717107957927) (lf 9150422830154240180278) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 134699302060040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 7305604288900155785236) (lf 3244301) (lf 3244301))) (node (node (lf 5972959255) (lf 981870486714155036) (lf 5972959255) (lf 5972959255)) (node (lf 1581121) (lf 8412616119798322495546) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 1103490773510832196) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 7453250300183650320406) (lf 3522875) (lf 3522875))) (node (node (lf 6509830173) (lf 125356808634426) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964805) (lf 8412697187890150195264) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 7969732104954111623176) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 7305703374689027883040) (lf 3506533) (lf 3506533))) (node (node (lf 59926403964965) (lf 8043600165833586163756) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396576851988690042896) (lf 1035953265466703948) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800663) (lf 828747003226963980) (lf 8523800663) (lf 8523800663)) (node (lf 15033171979) (lf 999890383721447462) (lf 15033171979) (lf 15033171979))))) (node (node (node (node (lf 548899) (lf 1008906378532012043) (lf 101166881767472) (lf 548899)) (node (lf 846773498580074636) (lf 900814488574951468) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12544200349672429617172) (lf 1117018059967332436) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1121531563521802424) (lf 8781388846397831544844) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473613) (lf 774704903586414620) (lf 7969903275824812474438) (lf 3288473613)) (node (lf 16644513974) (lf 100061330112566) (lf 16644513974) (lf 16644513974)) (node (lf 6241869853) (lf 1103500666028621846) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 7969741118750436147220) (lf 3244315) (lf 3244315))) (node (node (lf 120407060603027) (lf 8412697168098940895260) (lf 120407060603027) (lf 120407060603027)) (node (lf 97322144410151951708749891) (lf 1035930175722405946) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789603) (lf 1103503968992739416) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 8781541974282720559126) (lf 3293511) (lf 3293511))) (node (node (lf 15235063971) (lf 126457259802696) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 981894675970031688) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438291535) (lf 7453367386077380771848) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424633) (lf 8191327234213792120864) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483200005) (lf 1008911876090232843) (lf 999903583229689918) (lf 2483200005)) (node (lf 12886352044) (lf 1026915279752036396) (lf 12886352044) (lf 12886352044)) (node (lf 5973401685) (lf 1144039658134208598) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544902529086) (lf 7305766414088694906892) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013723795) (lf 7084387479601361141788) (lf 8781623067663315697738) (lf 12013723795)) (node (lf 12953559227) (lf 1035927976699150390) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701911) (lf 1103475378200330276) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 7453376399873705295892) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682651) (lf 11543347244) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 900825484228100160) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134550210374361710628) (lf 828743704423596040) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473749) (lf 7453205266386399789082) (lf 3473749) (lf 3473749))) (node (node (lf 125355399856260) (lf 16643981396) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175202411205714526218) (lf 8412724213885960978504) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974931) (lf 972852293282758664) (lf 974931) (lf 974931)) (node (lf 3408255) (lf 7453376408669798318116) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122313) (lf 119852807929867) (lf 111063023288394) (lf 1122313)) (node (lf 20669939748) (lf 9150611975841031946284) (lf 20669939748) (lf 20669939748)) (node (lf 136904298930377) (lf 9372063008604333998182) (lf 136904298930377) (lf 136904298930377)) (node (lf 3318163) (lf 8781650055176219508748) (lf 3318163) (lf 3318163))) (node (node (lf 85771907383428) (lf 9150449837458353291292) (lf 85771907383428) (lf 85771907383428)) (node (lf 11732696719070832541742) (lf 864793388674187322) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 53332690018337) (lf 134702926594110) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 7969714098252183502870) (lf 3473717) (lf 3473717))) (node (node (lf 1319063) (lf 123157516910646) (lf 1319063) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 981890277923520576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 7453178234893030866952) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 7969930273233320935450) (lf 3318163) (lf 3318163))) (node (node (lf 10994466657705893576714) (lf 139653010145376) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 125351037157452) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 7969660049559096819724) (lf 1859795) (lf 1859795)) (node (lf 1116978477548142603) (lf 972878685722574886) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 80999653353768227677749252) (lf 100066027552796) (lf 7969930293024530235454) (lf 80999653353768227677749252)) (node (lf 101717107859607) (lf 864791189785149494) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 1103489670241091596) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 6125039689778361270292) (lf 3162383) (lf 3162383))) (node (node (lf 5972860937) (lf 1116978477548535836) (lf 5972860937) (lf 5972860937)) (node (lf 1441187619047604256) (lf 102260219150394) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961569) (lf 1103500669115629636) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326271) (lf 7453277321781414592534) (lf 3326271) (lf 3326271))) (node (node (lf 6510092321) (lf 109964048269376) (lf 6510092321) (lf 6510092321)) (node (lf 57729796874311) (lf 8486511185782886891584) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004680) (lf 7969741112153366380552) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3228009) (lf 909828290536620064) (lf 3228009) (lf 3228009))) (node (node (lf 59926403915789) (lf 9371765739143089799212) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1144050653250650188) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 7453178237092054122508) (lf 7986667575) (lf 7986667575)) (node (lf 16643981323) (lf 855785095679164458) (lf 16643981323) (lf 16643981323))))) (node (node (node (node (lf 1597573) (lf 900822184887795723) (lf 7453376415266868084784) (lf 1597573)) (node (lf 7449485359) (lf 8412616112101741101100) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470487) (lf 1144050653250650196) (lf 52232641470487) (lf 52232641470487)) (node (lf 1007675) (lf 7010528436916257636364) (lf 1007675) (lf 1007675))) (node (node (lf 5435957257) (lf 9371720694350722990108) (lf 936857581124190278) (lf 5435957257)) (node (lf 34638576050203) (lf 1035927976699068470) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 134700510019610) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 855785094202769428) (lf 3375389) (lf 3375389))) (node (node (lf 120409073868947) (lf 8486511165991677591580) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 8412697184591615311930) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1071975466825269336) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 909809595080851478) (lf 3244363) (lf 3244363))) (node (node (lf 12013887651) (lf 704588) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125705) (lf 1117002666804412488) (lf 119310502125705) (lf 119310502125705)) (node (lf 1958119) (lf 882780300735184904) (lf 1958119) (lf 1958119)) (node (lf 3539321) (lf 8191102056431446442020) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074084997) (lf 5637767179) (lf 936856486981271620) (lf 11074084997)) (node (lf 417827) (lf 981879282807259180) (lf 417827) (lf 417827)) (node (lf 5973401673) (lf 8412724223781565628506) (lf 5973401673) (lf 5973401673)) (node (lf 140204310257855) (lf 7453367388276404027404) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220629) (lf 837755298369716252) (lf 1071975465952804952) (lf 1220629)) (node (lf 12953559197) (lf 8412697182392592056374) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418639) (lf 1103492970386636836) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326251) (lf 8781541973183208931348) (lf 3326251) (lf 3326251))) (node (node (lf 103914654638229) (lf 123156845821996) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907571876035) (lf 8412616123096857378880) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788370084) (lf 7969660047360073564168) (lf 134155788370084) (lf 134155788370084)) (node (lf 3408215) (lf 7010510430214329516058) (lf 3408215) (lf 3408215))) (node (node (lf 10846928735012479320070) (lf 15301640278) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 9371972920119112007752) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007667) (lf 5682263784414951669772) (lf 1007667) (lf 1007667)) (node (lf 10469212171) (lf 7969903257133114802212) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1122436) (lf 139646433148939) (lf 1071971072872398928) (lf 1122436)) (node (lf 1499191) (lf 7379535399074901999670) (lf 1499191) (lf 1499191)) (node (lf 16644776136) (lf 1103473177297993736) (lf 16644776136) (lf 16644776136)) (node (lf 3383707) (lf 828744804740546580) (lf 3383707) (lf 3383707))) (node (node (lf 5838921751) (lf 900805693153017884) (lf 5838921751) (lf 5838921751)) (node (lf 12953575607) (lf 8412580091001303466042) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 134704671424600) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408183) (lf 7231862349700968775702) (lf 3408183) (lf 3408183))) (node (node (lf 1564827) (lf 139650191573046) (lf 1564827) (lf 1564827)) (node (lf 127007083520195) (lf 1144019866924777536) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941383) (lf 7010483398720960593928) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 7231862355198526914592) (lf 3440993) (lf 3440993))) (node (node (lf 12550774955) (lf 136354877866086) (lf 12550774955) (lf 12550774955)) (node (lf 6375989319) (lf 1008926169741606988) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 6272568601973985820684) (lf 2040053) (lf 2040053)) (node (lf 12482723851) (lf 7305766428382346068006) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 95118293049477) (lf 10469605404) (lf 7969885260326791331908) (lf 95118293049477)) (node (lf 100617327796375) (lf 8486367065097252634678) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 720657312494387220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 7305631310497920057364) (lf 3293455) (lf 3293455))) (node (node (lf 1261056276323024904) (lf 1008892084881096732) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115691323553) (lf 1035930175722324026) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764448) (lf 1103512763743715396) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440961) (lf 936849887629803542) (lf 3440961) (lf 3440961))) (node (node (lf 15101075617) (lf 119859653066816) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 9150620994035402981440) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040878283) (lf 7969786148149640167432) (lf 16040878283) (lf 16040878283)) (node (lf 3260783) (lf 7305766425083811184672) (lf 3260783) (lf 3260783))) (node (node (lf 97318390292645) (lf 8043618180232095678508) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 126450683002964) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 6051252709085342334988) (lf 17114783975) (lf 17114783975)) (node (lf 94563637493767) (lf 7305766430581369323562) (lf 94563637493767) (lf 94563637493767)))))) (node (node (node (node (node (lf 155653) (lf 1144008871808172043) (lf 7969885246033140170794) (lf 155653)) (node (lf 103915460059277) (lf 864785692092792876) (lf 103915460059277) (lf 103915460059277)) (node (lf 46734814781461) (lf 1035947767908483156) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264484952) (lf 7453205258689818394636) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 94568470126724) (lf 125354795368476) (lf 7969930296323065118788) (lf 94568470126724)) (node (lf 9076626847213796245654) (lf 900819986804178998) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253801626) (lf 134700107366420) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 7010501419716539875348) (lf 3293463) (lf 3293463))) (node (node (lf 10404368996933625331722) (lf 981870486714236956) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 869299194305118368) (lf 1008908577555513402) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6913040483) (lf 1103512763877933126) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 7674728322658879438870) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 139650862661696) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 981894675969966152) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973761194) (lf 972878683709308936) (lf 15973761194) (lf 15973761194)) (node (lf 3359091) (lf 7453376406470775062560) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1089541) (lf 1026922976333217803) (lf 972874283515314224) (lf 1089541)) (node (lf 7449468967) (lf 981879282807177260) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1144034160575987798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007261) (lf 7453277316283856453644) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 819740899725983772) (lf 8781650087062056714310) (lf 1812111379)) (node (lf 105016045559979) (lf 1008906378532257846) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101304989) (lf 101165808181280) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 999900282278887444) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 9371972895929856196636) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 9371954898024021098554) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 7305541231908302716936) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178833) (lf 972859989864153110) (lf 3178833) (lf 3178833))) (node (node (lf 6778298373) (lf 16643981388) (lf 6778298373) (lf 6778298373)) (node (lf 972891882211819716) (lf 1035937872303800392) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1949904) (lf 8781541966586139164680) (lf 1949904) (lf 1949904)) (node (lf 3416479) (lf 891813892295540772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 136347495530507) (lf 936857586492899398) (lf 11074183301)) (node (lf 12550856883) (lf 8265123224305089069100) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865737) (lf 9372063002007264231514) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203706269886) (lf 8781541968785162420236) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 696341) (lf 9371783744745506291740) (lf 696341) (lf 696341)) (node (lf 69823350956091) (lf 9371954895824997842998) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 1103486373450989606) (lf 15101321435) (lf 15101321435)) (node (lf 3178801) (lf 8781587009179482718228) (lf 3178801) (lf 3178801))) (node (node (lf 6936696433977169445004) (lf 102266795671606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026930679425286276) (lf 105558888251456) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029942616135) (lf 7305586267904576503816) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 909828290133966874) (lf 3440987) (lf 3440987))) (node (node (lf 12215181474) (lf 125358956118106) (lf 12215181474) (lf 12215181474)) (node (lf 44535388872717) (lf 123151745450060) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 6493920523659648335884) (lf 2023669) (lf 2023669)) (node (lf 900805692213133323) (lf 7305703377987562766374) (lf 900805692213133323) (lf 900805692213133323)))) (node (node (node (lf 13422895236) (lf 1026943867054456843) (lf 130854232637544) (lf 13422895236)) (node (lf 11437512780695877238806) (lf 8264979114614571089974) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 1103496267042521096) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 6125012668180596998164) (lf 3326217) (lf 3326217))) (node (node (lf 1543675913) (lf 9371846795140289593372) (lf 1543675913) (lf 1543675913)) (node (lf 17114325179) (lf 900822185827434554) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212121) (lf 1103492972131467326) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440955) (lf 7674593214670058078230) (lf 3440955) (lf 3440955))) (node (node (lf 999903581619568790) (lf 12482953274) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15436669122) (lf 1116998268757917760) (lf 15436669122) (lf 15436669122)) (node (lf 1071983720075411622) (lf 720650714149552136) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391845) (lf 7969741125347505913888) (lf 3391845) (lf 3391845))) (node (node (lf 26941055131661) (lf 7379517379178834346028) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 1035951066443415628) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 8191029985643268849676) (lf 8121147479) (lf 8121147479)) (node (lf 704523) (lf 7674737338654227218470) (lf 704523) (lf 704523))))) (node (node (node (node (lf 286731) (lf 100061195714571) (lf 909828291610361904) (lf 286731)) (node (lf 792728653582860428) (lf 8412580083304722071596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544200349672429731860) (lf 1035951066443415636) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775325369) (lf 7453223273088327909388) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647215) (lf 7379472334386467536924) (lf 8781623064364780814404) (lf 647215)) (node (lf 12886417590) (lf 9150485880549023481910) (lf 12886417590) (lf 12886417590)) (node (lf 6510321755) (lf 1103486372377247766) (lf 6510321755) (lf 6510321755)) (node (lf 3522841) (lf 8191093040436098662420) (lf 3522841) (lf 3522841))) (node (node (lf 12550643867) (lf 1116978477548617756) (lf 12550643867) (lf 12550643867)) (node (lf 4765294659) (lf 1144016568389894202) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1103500669920936016) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 7969885235038023893014) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 119860189937736) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 1117002666804346952) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 7969849198544423469064) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 7969903254934091546656) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 105558753935371) (lf 909831590682116158) (lf 4630585349)) (node (lf 1369121227842879504) (lf 94563772039212) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287348821) (lf 1144037459110920278) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 936849886958714892) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 8412535038512355262492) (lf 936859780147445834) (lf 12013707411)) (node (lf 855787295844155546) (lf 981884780365398070) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034767) (lf 1103500666699710496) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 7453367392674450538516) (lf 3227943) (lf 3227943))) (node (node (lf 10478164982626875817996) (lf 102266124582956) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 46734412161093) (lf 9371981919621785370682) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162274341) (lf 5682263782215928414216) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375445) (lf 7010483408616565243930) (lf 3375445) (lf 3375445))) (node (node (lf 94569074278532) (lf 15033172052) (lf 94569074278532) (lf 94569074278532)) (node (lf 972891882211803272) (lf 8486484168583169130568) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1704112) (lf 8191291192222633558024) (lf 1704112) (lf 1704112)) (node (lf 3539325) (lf 7674701308757696561188) (lf 3539325) (lf 3539325)))) (node (node (node (lf 188423) (lf 125351037141003) (lf 1071965575314260038) (lf 188423)) (node (lf 12550824083) (lf 8412724198492798189612) (lf 12550824083) (lf 12550824083)) (node (lf 6510288969) (lf 9371981940512506298464) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 8781559983183671934988) (lf 3252619) (lf 3252619))) (node (node (lf 85771907383428) (lf 8043645193033766928412) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216705591) (lf 9372062982216054931510) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1103492971191943216) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 828750302432985110) (lf 3375413) (lf 3375413))) (node (node (lf 8117414155484147122316) (lf 12214501430) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47833655337027) (lf 1035933474257207360) (lf 47833655337027) (lf 47833655337027)) (node (lf 56631493189671) (lf 5903651732698609958920) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211615) (lf 882790196339834906) (lf 3211615) (lf 3211615))) (node (node (lf 126456052375714) (lf 125359358771296) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465227) (lf 139646433132620) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651)) (node (lf 981870486713761803) (lf 891813892429758502) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 614411) (lf 1144039658134208523) (lf 891817186803892286) (lf 614411)) (node (lf 101717107957911) (lf 7379562420672666271798) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584816600607743361050) (lf 1103463281961631756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260685) (lf 7453178241490100633620) (lf 3260685) (lf 3260685))) (node (node (lf 5972877321) (lf 1008892084881031196) (lf 5972877321) (lf 5972877321)) (node (lf 35738356162593) (lf 8486403096093294919738) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179297) (lf 891820486613844036) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244351) (lf 7674611229068567592982) (lf 3244351) (lf 3244351))) (node (node (lf 35736342732817) (lf 126456320278586) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729259987013) (lf 8486484164185122619456) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 828753600028393480) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539301) (lf 7969786161343779700768) (lf 3539301) (lf 3539301))) (node (node (lf 26941055082509) (lf 8264961094718503436332) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 1117018059967332428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 7010456379322219577356) (lf 8523800631) (lf 8523800631)) (node (lf 15301640199) (lf 8781650069469870669862) (lf 15301640199) (lf 15301640199))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026920777309929483) (lf 7305766433879904206896) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 900814489111822380) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 1144039658134208596) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905573990584) (lf 828753600296828940) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5435957261) (lf 8043555121041219354652) (lf 8191264204709729747014) (lf 5435957261)) (node (lf 136352328261814) (lf 981884780365316150) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 134700241584150) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 828755799856988180) (lf 3277083) (lf 3277083))) (node (node (lf 120409073885339) (lf 9150566931048665137180) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 1116994970223034426) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 999917872787210328) (lf 1892579) (lf 1892579)) (node (lf 3342663) (lf 7674755344256643710998) (lf 3342663) (lf 3342663))) (node (node (lf 11476983971) (lf 136352864600136) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 1008916274136907848) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648378493358686254) (lf 7674728314962298044424) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3449251) (lf 972865487422292000) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 1026926274868150283) (lf 104465953521726) (lf 4630814725)) (node (lf 1466419) (lf 1035922479140995116) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1117019159478976598) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902398014) (lf 7453340366678639755276) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 7379535384781250838556) (lf 972891875701358672) (lf 14161207443)) (node (lf 12685107373) (lf 1116992771199778870) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701903) (lf 1103478676735262756) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 7674737328758622568468) (lf 3162411) (lf 3162411))) (node (node (lf 121506572230805) (lf 11543412780) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681079912863791333380) (lf 900825484362317888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134568224772871192612) (lf 7010429355525432049672) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3490133) (lf 7969714100451206758426) (lf 3490133) (lf 3490133))) (node (node (lf 1026915284114751620) (lf 17046683732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 8486511190180933402696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 999873891047030792) (lf 974899) (lf 974899)) (node (lf 3441023) (lf 7969885242734605287460) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4899020805) (lf 123151745466379) (lf 1071967774337515594) (lf 4899020805)) (node (lf 20669939732) (lf 9371972904725949218860) (lf 20669939732) (lf 20669939732)) (node (lf 136354476007624) (lf 16443179131) (lf 136354476007624) (lf 136354476007624)) (node (lf 3449251) (lf 5682272796012252938260) (lf 3449251) (lf 3449251))) (node (node (lf 10470203524) (lf 9371810766343270563868) (lf 10470203524) (lf 10470203524)) (node (lf 106115691405495) (lf 864793388808405050) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332689952801) (lf 134703329247300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 720658410730946582) (lf 3506485) (lf 3506485))) (node (node (lf 1564833) (lf 125356540198966) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 1008911876090396736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214755541699262988326) (lf 7674539163777948139528) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342687) (lf 936833391868379162) (lf 3342687) (lf 3342687))) (node (node (lf 10994520702000933650442) (lf 126459138850916) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 126450683002956) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 8191020978444014092300) (lf 1859763) (lf 1859763)) (node (lf 1144000075715018763) (lf 999900283486847014) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 81000833945388945089052676) (lf 102265050841116) (lf 8191327250706466537534) (lf 81000833945388945089052676)) (node (lf 135802102669479) (lf 8043645207327418089526) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 1103490769752735756) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211535) (lf 828750302298767380) (lf 3211535) (lf 3211535))) (node (node (lf 5972959241) (lf 1144000075715411996) (lf 5972959241) (lf 5972959241)) (node (lf 175926222913568) (lf 102260353368122) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 972885279906660420) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 7674638250666331865110) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293649) (lf 12885524544) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 747672311913824264) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3309929) (lf 936849888300892192) (lf 3309929) (lf 3309929))) (node (node (lf 11068262641749675245580) (lf 7084387488397454164012) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 119852807929940) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 7969687071156861091852) (lf 17114800375) (lf 17114800375)) (node (lf 17046683659) (lf 891813892698193962) (lf 17046683659) (lf 17046683659))))) (node (node (node (node (lf 1335443) (lf 102259682131979) (lf 7674737344151785357360) (lf 1335443)) (node (lf 3154468903) (lf 9150485875051465343020) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 1008926169741606998) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007725) (lf 7305676342096147333132) (lf 1007725) (lf 1007725))) (node (node (lf 3288604689) (lf 6863008536317934354460) (lf 8781587036667273412678) (lf 3288604689)) (node (lf 11585104751532957909034) (lf 1116992771199696950) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820701) (lf 1103472079396962336) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 882806691967041556) (lf 3391773) (lf 3391773))) (node (node (lf 981886983818403986) (lf 9150593952646429409308) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13624729795) (lf 8486484160886587736122) (lf 13624729795) (lf 13624729795)) (node (lf 59930430972003) (lf 134705073422430) (lf 59930430972003) (lf 59930430972003)) (node (lf 3260747) (lf 8781559988681230073878) (lf 3260747) (lf 3260747))) (node (node (lf 15235113123) (lf 14630469708) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013061) (lf 1144024264971288648) (lf 119311039013061) (lf 119311039013061)) (node (lf 2089199) (lf 7453376393276635529224) (lf 2089199) (lf 2089199)) (node (lf 3187075) (lf 7969759141945038684196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 5771984907) (lf 972885284000301124) (lf 13221568645)) (node (lf 417811) (lf 1008900880974135340) (lf 417811) (lf 417811)) (node (lf 8120901719) (lf 9150593986731289870426) (lf 8120901719) (lf 8120901719)) (node (lf 140203773386943) (lf 7969876222341210996748) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1946329107) (lf 8043618171436002656284) (lf 1071978764487688286) (lf 1946329107)) (node (lf 12684992669) (lf 9150566945342316298294) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756520526) (lf 1103500666968145956) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3391789) (lf 7674755343157132083220) (lf 3391789) (lf 3391789))) (node (node (lf 121506840682645) (lf 125355869110316) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907571875973) (lf 8486403099391829803072) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 666607518621007880) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424599) (lf 7305676349792728727578) (lf 3424599) (lf 3424599))) (node (node (lf 10847144907794593103878) (lf 15435874390) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162635) (lf 9371981927318366765128) (lf 59928820162635) (lf 59928820162635)) (node (lf 811091) (lf 5903624713299868942348) (lf 811091) (lf 811091)) (node (lf 774704900767711243) (lf 936838889426518052) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 13422895236) (lf 1008926169741606923) (lf 999917876880851032) (lf 13422895236)) (node (lf 34638307581975) (lf 837769591349788726) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007624) (lf 134702523547656) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178761) (lf 7010438369321756573716) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044238822162438) (lf 8043681221830785957916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 140200686117047) (lf 8486367067296275890234) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517664) (lf 134705074077790) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 7305649325995941199894) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 105565599039546) (lf 1826971) (lf 1826971)) (node (lf 13423403202) (lf 981890277923536960) (lf 13423403202) (lf 13423403202)) (node (lf 131407143297191) (lf 7231844327605877866504) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 7305649331493499338784) (lf 3490145) (lf 3490145))) (node (node (lf 12550758563) (lf 139653412798566) (lf 12550758563) (lf 12550758563)) (node (lf 7449731143) (lf 1026940568519524428) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 7010438364923710062604) (lf 2007269) (lf 2007269)) (node (lf 12885426187) (lf 7969849215037097885734) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 94568470126724) (lf 10469670940) (lf 891820485338775620) (lf 94568470126724)) (node (lf 105015642742935) (lf 9150449851752004452406) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 1103472078591655956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 7453205263087864905748) (lf 3326223) (lf 3326223))) (node (node (lf 1261056276323008520) (lf 1026906483659014172) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115557171377) (lf 1116994970222952506) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976714698912) (lf 1103492972668338246) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506497) (lf 972878684648833046) (lf 3506497) (lf 3506497))) (node (node (lf 123708011454621) (lf 123158187999296) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852101) (lf 9371981922920320254016) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040878251) (lf 855785093397463048) (lf 16040878251) (lf 16040878251)) (node (lf 3285391) (lf 7969849211738563002400) (lf 3285391) (lf 3285391))) (node (node (lf 103915728511147) (lf 8412553061706957799468) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569875) (lf 136347495612500) (lf 14698569875) (lf 14698569875)) (node (lf 17114783927) (lf 828750301761896460) (lf 17114783927) (lf 17114783927)) (node (lf 94563637493771) (lf 7969849217236121141290) (lf 94563637493771) (lf 94563637493771)))))) (node (node (node (node (node (lf 286725) (lf 837769590141796363) (lf 7969930282029413957674) (lf 286725)) (node (lf 103915728511141) (lf 864785692227010604) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972254741) (lf 1117012562409111636) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161192) (lf 7969714092754625363980) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 647185) (lf 126454307012636) (lf 8191291225207982391364) (lf 647185)) (node (lf 9076653869361651826838) (lf 8265042165009354391606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 1103472078725873686) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 7305649324896429572116) (lf 3326231) (lf 3326231))) (node (node (lf 10404369013426366930954) (lf 1008892084881113116) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 869299194305052832) (lf 1026922976333430842) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6778806307) (lf 1103496271471706186) (lf 6778806307) (lf 6778806307)) (node (lf 3195205) (lf 7969876227838769135638) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 13422395464) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 1008916274136842312) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973564586) (lf 999900281473581064) (lf 15973564586) (lf 15973564586)) (node (lf 3391859) (lf 7674737335355692335136) (lf 3391859) (lf 3391859)))) (node (node (node (lf 872488965) (lf 1116994970222805003) (lf 8781623053369664536624) (lf 872488965)) (node (lf 7449600047) (lf 1008900880974053420) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 1026943867054456918) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007229) (lf 7969786150348663422988) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 819740899860201500) (lf 1071965570348154950) (lf 1812127763)) (node (lf 105015911211163) (lf 1026920777310175286) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160135155868) (lf 1103486373048336416) (lf 123160135155868) (lf 123160135155868)) (node (lf 3309861) (lf 101165002719252) (lf 3309861) (lf 3309861))) (node (node (lf 18143888187405) (lf 9371981903129110954012) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 8486529196882861523002) (lf 1613893) (lf 1613893)) (node (lf 59930430971973) (lf 7453115184498247565320) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211601) (lf 8781623039076013375510) (lf 3211601) (lf 3211601))) (node (node (lf 10773348923200854310916) (lf 17046683724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 936859236700815496) (lf 1117002666804428872) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1949872) (lf 7674755336560062316552) (lf 1949872) (lf 1949872)) (node (lf 3441021) (lf 936849888569327652) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221666949) (lf 139646433067019) (lf 972886383511928902) (lf 13221666949)) (node (lf 12282388643) (lf 8412697176895033917484) (lf 12282388643) (lf 12282388643)) (node (lf 5973385289) (lf 8486529217773582450784) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 7969903243938975268876) (lf 3187075) (lf 3187075))) (node (node (lf 5704491029) (lf 7379562406379015110684) (lf 5704491029) (lf 5704491029)) (node (lf 35738356211759) (lf 9150611981338590085174) (lf 35738356211759) (lf 35738356211759)) (node (lf 17114603743) (lf 972868787232243750) (lf 17114603743) (lf 17114603743)) (node (lf 3211569) (lf 972858890352525332) (lf 3211569) (lf 3211569))) (node (node (lf 8117288054694580748428) (lf 105565330604086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125357547602052) (lf 981890277923455040) (lf 125357547602052) (lf 125357547602052)) (node (lf 61029942616103) (lf 7674521149379438624776) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473755) (lf 7305766421785276301338) (lf 3473755) (lf 3473755))) (node (node (lf 15436406946) (lf 126458467762266) (lf 15436406946) (lf 15436406946)) (node (lf 59928820162573) (lf 125351037141068) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007267) (lf 828743704692031500) (lf 2007267) (lf 2007267)) (node (lf 85767007469579) (lf 7969786164642314584102) (lf 85767007469579) (lf 85767007469579)))) (node (node (node (lf 106507) (lf 1117015860944044043) (lf 7453376422963449479230) (lf 106507)) (node (lf 11437512784544503480342) (lf 8412553067204515938358) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357961290) (lf 936823497538797576) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 828747003763834900) (lf 3178765) (lf 3178765))) (node (node (lf 5972877333) (lf 85767544733724) (lf 5972877333) (lf 5972877333)) (node (lf 17114325175) (lf 8043681238323460374586) (lf 17114325175) (lf 17114325175)) (node (lf 123710025212113) (lf 1103500668712976446) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473723) (lf 7969741119849947774998) (lf 3473723) (lf 3473723))) (node (node (lf 1318945) (lf 119859250413626) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 1144019866924793920) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 7231862342004387381256) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424613) (lf 7305676353091263610912) (lf 3424613) (lf 3424613))) (node (node (lf 59926672416811) (lf 819749695282135084) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395921) (lf 1117015860944044108) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147447) (lf 8781325796003048243212) (lf 8121147447) (lf 8121147447)) (node (lf 14630469643) (lf 8191246172719034187814) (lf 14630469643) (lf 14630469643))))) (node (node (node (node (lf 548875) (lf 100061329932299) (lf 936849889374634032) (lf 548875)) (node (lf 846773498580123788) (lf 9150449846254446313516) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12544182333624451366932) (lf 1117015860944044116) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905708437720) (lf 7969732107153134878732) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 9961593105863934033926) (lf 774704902915325980) (lf 999906876395864132) (lf 9961593105863934033926)) (node (lf 136352328261814) (lf 9371846809433940754486) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 1103489670912180246) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 8781388850795878055956) (lf 3162395) (lf 3162395))) (node (node (lf 14698127515) (lf 1144000075715493916) (lf 14698127515) (lf 14698127515)) (node (lf 5033730115) (lf 981886979388653626) (lf 5033730115) (lf 5033730115)) (node (lf 1876195) (lf 134704133898320) (lf 1876195) (lf 1876195)) (node (lf 3227975) (lf 8191246163922941165590) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 1144024264971223112) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315497005) (lf 855758702970912776) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 936836690403262496) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 105558888153099) (lf 936853188446388286) (lf 2483134469)) (node (lf 1369129474381430800) (lf 981879282807242796) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48934106603593) (lf 1035953265466703958) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826438225983) (lf 972878683977744396) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 9150404801462079504412) (lf 8781587038866296668234) (lf 14161191059)) (node (lf 846779546229620890) (lf 1008906378532274230) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701915) (lf 1103503965234642976) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 7674728321559367811092) (lf 3260711) (lf 3260711))) (node (node (lf 10478164980977407000588) (lf 105564659515436) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55530505183301) (lf 9372062984415078187066) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134568226422340206660) (lf 5903624711100845686792) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3391829) (lf 7231844337501482516506) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642914) (lf 15301640276) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 9150566955237920948296) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 936823496263729160) (lf 1007735) (lf 1007735)) (node (lf 3359103) (lf 7969849213937586257956) (lf 3359103) (lf 3359103)))) (node (node (node (lf 319495) (lf 136347495596043) (lf 936859785516154954) (lf 319495)) (node (lf 837769598262853778) (lf 9150593961442522431532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120967257) (lf 9372063005305799114848) (lf 8120967257) (lf 8120967257)) (node (lf 3260675) (lf 972854492306014220) (lf 3260675) (lf 3260675))) (node (node (lf 10470203538) (lf 8412580074508629049372) (lf 10470203538) (lf 10470203538)) (node (lf 69823216672815) (lf 7379562422871689527354) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690051161) (lf 1103500667773452336) (lf 53332690051161) (lf 53332690051161)) (node (lf 3391797) (lf 7010483406417541988374) (lf 3391797) (lf 3391797))) (node (node (lf 8117414157133615890572) (lf 12214517814) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56629748359235) (lf 1116998268757835840) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808136231) (lf 7231817306008113594376) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 7453376403172240179226) (lf 3277151) (lf 3277151))) (node (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 119852807929932) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635)) (node (lf 1008892084880637963) (lf 909828290939273254) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1155085) (lf 1144050653250650123) (lf 8781541996272953114686) (lf 1155085)) (node (lf 105015777091751) (lf 864791189114060854) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825607806998102042) (lf 720652914447876108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293453) (lf 7969687075554907602964) (lf 3293453) (lf 3293453))) (node (node (lf 2214764553) (lf 1026906483658948636) (lf 2214764553) (lf 2214764553)) (node (lf 175926223028272) (lf 9150485882748046737466) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 1103492972534120516) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277119) (lf 7969759134248457289750) (lf 3277119) (lf 3277119))) (node (node (lf 53330676293661) (lf 136351925076026) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 9150566950839874437184) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 7305658325498614562824) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457383) (lf 855785095008075808) (lf 3457383) (lf 3457383))) (node (node (lf 59926672416805) (lf 8412535047308448284716) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206729) (lf 1144039658134208588) (lf 15101206729) (lf 15101206729)) (node (lf 7986798679) (lf 7231817308207136849932) (lf 7986798679) (lf 7986798679)) (node (lf 15301640203) (lf 7305703380186586021930) (lf 15301640203) (lf 15301640203))))) (node (node (node (node (lf 1204357) (lf 1144014369366392843) (lf 7969849220534656024624) (lf 1204357)) (node (lf 3288719399) (lf 900814489246040108) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 1117019159478976596) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 7453232280287582666764) (lf 1040507) (lf 1040507))) (node (node (lf 2214731785) (lf 8412490002516081475612) (lf 8781560015069509140550) (lf 2214731785)) (node (lf 16644571321) (lf 1008906378532192310) (lf 16644571321) (lf 16644571321)) (node (lf 6510321741) (lf 1103472078994309146) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 7969759133148945661972) (lf 3293467) (lf 3293467))) (node (node (lf 14698111123) (lf 9371927859933582409756) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 1144016568389910586) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 134704670769240) (lf 1859779) (lf 1859779)) (node (lf 3162443) (lf 7969903249436533407766) (lf 3162443) (lf 3162443))) (node (node (lf 12013854883) (lf 139651399532616) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013063) (lf 1026930672914825288) (lf 119311039013063) (lf 119311039013063)) (node (lf 1648386740299874350) (lf 7969876220142187741192) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3473785) (lf 8781623044573571514400) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9463472261) (lf 1116998268757737483) (lf 891820490707484740) (lf 9463472261)) (node (lf 450611) (lf 1116987273641623596) (lf 450611) (lf 450611)) (node (lf 6510288983) (lf 1144040757645852758) (lf 6510288983) (lf 6510288983)) (node (lf 14093884496544365527102) (lf 7969849200743446724620) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013756563) (lf 837755297698627612) (lf 8781623070961850581072) (lf 12013756563)) (node (lf 12685107357) (lf 1144014369366655030) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451415) (lf 134702523777060) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 7969885233938512265236) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230797) (lf 11543429164) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681115941660810297348) (lf 8043681241621995257920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134568226422339960868) (lf 7305577260705321746440) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3539285) (lf 6272640667264605274138) (lf 3539285) (lf 3539285))) (node (node (lf 125355869642884) (lf 14630469718) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698504387) (lf 9150593976835685220424) (lf 14698504387) (lf 14698504387)) (node (lf 1007715) (lf 1071931485487693832) (lf 1007715) (lf 1007715)) (node (lf 3506559) (lf 8191246171619522560036) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4899086345) (lf 125351037157387) (lf 972891881070067792) (lf 4899086345)) (node (lf 169328146415636) (lf 9371981911925203976236) (lf 169328146415636) (lf 169328146415636)) (node (lf 15034163400) (lf 1103464381204840456) (lf 15034163400) (lf 15034163400)) (node (lf 3514795) (lf 5903633724897170210836) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 900805692481929244) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 8043645209526441345082) (lf 12953575611) (lf 12953575611)) (node (lf 53332555800609) (lf 134703463465030) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522869) (lf 828752501456273430) (lf 3522869) (lf 3522869))) (node (node (lf 1826977) (lf 126456051843126) (lf 1826977) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 1026926274868314176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526599) (lf 693629116385280008) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 972862188887408666) (lf 3375457) (lf 3375457))) (node (node (lf 102815948431523) (lf 136354743648356) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 136347495612492) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 666609717644263436) (lf 1728691) (lf 1728691)) (node (lf 11543085067) (lf 101166210678822) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 81000834017446539126980612) (lf 105563585773596) (lf 972881980096708670) (lf 81000834017446539126980612)) (node (lf 135802102669463) (lf 8265006136212335362102) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 1103464382010146836) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 7010483405318030360596) (lf 3244303) (lf 3244303))) (node (node (lf 1261056276323024916) (lf 85767679016988) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691389105) (lf 981886979388571706) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622460577) (lf 1103503967650562116) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375425) (lf 7969786155846221561878) (lf 3375425) (lf 3375425))) (node (node (lf 12953329821) (lf 12885590080) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745223) (lf 9371954901322555981888) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757368004680) (lf 8781397851398063046664) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342697) (lf 972878685319921696) (lf 3342697) (lf 3342697))) (node (node (lf 11068532857727317475340) (lf 7379535393577343860780) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 123151745466452) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 8191048000041778364428) (lf 16712130791) (lf 16712130791)) (node (lf 819749693805658123) (lf 936849888971980842) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 1597587) (lf 102260219002891) (lf 7969885249331675054128) (lf 1597587)) (node (lf 4228243499) (lf 9371846803936382615596) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 1026940568519524438) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007709) (lf 7453250294686092181516) (lf 1007709) (lf 1007709))) (node (node (lf 5436088337) (lf 7084369465202851627036) (lf 972886378143219782) (lf 5436088337)) (node (lf 11585104751532957909018) (lf 1144014369366573110) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241755165) (lf 1103473178908606496) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 891813891221798932) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 9371954881531346681884) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 9150566947541339553850) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264581) (lf 5460866824533992112136) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391821) (lf 7969930271034297679894) (lf 3391821) (lf 3391821))) (node (node (lf 1351717) (lf 15033172044) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 981894675970048072) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 7674737322161552801800) (lf 17114718439) (lf 17114718439)) (node (lf 3219847) (lf 7969786163542802956324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 119852807847947) (lf 999906881764573252) (lf 10000375941)) (node (lf 3959873587) (lf 1026915279752052780) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 8486529214475047567450) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204243271902) (lf 7453376395475658784780) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5704425491) (lf 8264979100320919928860) (lf 5704425491) (lf 5704425491)) (node (lf 864795044787617948) (lf 9371927874227233570870) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913288357932669026382) (lf 1103503965503078436) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3440941) (lf 7969903248337021779988) (lf 3440941) (lf 3440941))) (node (node (lf 103914654638221) (lf 126455380754476) (lf 103914654638221) (lf 103914654638221)) (node (lf 125357748953282) (lf 9150485886046581620800) (lf 125357748953282) (lf 125357748953282)) (node (lf 134155788124324) (lf 5903633718300100444168) (lf 134155788124324) (lf 134155788124324)) (node (lf 3490135) (lf 7969759136447480545306) (lf 3490135) (lf 3490135))) (node (node (lf 10847144912193109417990) (lf 16643981398) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 9372062992111659581512) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 6051198665889813790732) (lf 811059) (lf 811059)) (node (lf 819740897712504843) (lf 8781623046772594769956) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 13422895236) (lf 1026940568519524363) (lf 118759604682840) (lf 13422895236)) (node (lf 11437260579116744491030) (lf 837769591886659638) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007624) (lf 1103486371437723656) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211529) (lf 7231799298206673846292) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 8265042150715703230492) (lf 12282159251) (lf 12282159251)) (node (lf 17114341567) (lf 9150449853951027707962) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600452128) (lf 16443179112) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522871) (lf 7453223278585886048278) (lf 3522871) (lf 3522871))) (node (node (lf 1564823) (lf 109963645616186) (lf 1564823) (lf 1564823)) (node (lf 126457260597442) (lf 1008911876090413120) (lf 126457260597442) (lf 126457260597442)) (node (lf 135805189808295) (lf 7305631303900850290696) (lf 135805189808295) (lf 135805189808295)) (node (lf 3514795) (lf 7969732118148251156512) (lf 3514795) (lf 3514795))) (node (node (lf 102266125508770) (lf 139654620758136) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449862223) (lf 1117012562409111628) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7305586270103599759372) (lf 2023543) (lf 2023543)) (node (lf 622599) (lf 855775195645329446) (lf 622599) (lf 622599)))) (node (node (node (lf 10470137988) (lf 10469687324) (lf 8781541999571487998020) (lf 10470137988)) (node (lf 7010591510958326464662) (lf 9371810780636921724982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 134702523645972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 7674566191972782178324) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1035913683047972892) (lf 1269787) (lf 1269787)) (node (lf 106115557105825) (lf 1144016568389828666) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976446263456) (lf 1103496271203270726) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522881) (lf 999900282413105174) (lf 3522881) (lf 3522881))) (node (node (lf 123158188531868) (lf 125357211287616) (lf 123158188531868) (lf 123158188531868)) (node (lf 57729796874309) (lf 9372062987713613070400) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040681643) (lf 882806691161735176) (lf 16040681643) (lf 16040681643)) (node (lf 3309935) (lf 855771897110446112) (lf 3309935) (lf 3309935))) (node (node (lf 97318390292621) (lf 9150422824656682041388) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860928987282) (lf 139646433149012) (lf 119860928987282) (lf 119860928987282)) (node (lf 16577781943) (lf 7010483400919983849484) (lf 16577781943) (lf 16577781943)) (node (lf 94563771711499) (lf 7969876238833885413418) (lf 94563771711499) (lf 94563771711499)))))) (node (node (node (node (node (lf 548869) (lf 864791188308672523) (lf 972870984980430890) (lf 548869)) (node (lf 97318390243469) (lf 8043645201829859950636) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995510293) (lf 1144034160575987796) (lf 51132995510293) (lf 51132995510293)) (node (lf 206716307161176) (lf 6125057699778824273932) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385035) (lf 136349911810076) (lf 936856481612562500) (lf 385035)) (node (lf 9076653868811560468630) (lf 8412616117599299239990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 1103478675795738646) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408153) (lf 7674584206371291693076) (lf 3408153) (lf 3408153))) (node (node (lf 10404369013426299748362) (lf 1026906483659030556) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 869298094524989600) (lf 1035930175722389562) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6913024067) (lf 972888578441543754) (lf 6913024067) (lf 6913024067)) (node (lf 3227973) (lf 7453376400973216923670) (lf 3227973) (lf 3227973))) (node (node (lf 3422871587) (lf 13422461000) (lf 3422871587) (lf 3422871587)) (node (lf 57730333810761) (lf 1026930672914759752) (lf 57730333810761) (lf 57730333810761)) (node (lf 15168258218) (lf 7305766411889671651336) (lf 15168258218) (lf 15168258218)) (node (lf 3424627) (lf 891800694129475616) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409359877) (lf 1144016568389681163) (lf 882809992917844030) (lf 1409359877)) (node (lf 1450033) (lf 1116987273641558060) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 1035951066443415638) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1810621) (lf 855785093665898508) (lf 1810621) (lf 1810621))) (node (node (lf 10134659219) (lf 8043600157037493141532) (lf 7969930299621600002122) (lf 10134659219)) (node (lf 855787295844221098) (lf 1035927976699134006) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 1103489671583268896) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7969849205141493235732) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521685) (lf 9372062967922403770396) (lf 51129505521685) (lf 51129505521685)) (node (lf 46734143692867) (lf 9371972912422530613306) (lf 46734143692867) (lf 46734143692867)) (node (lf 59930430971941) (lf 7969624018563054534664) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244369) (lf 6051252716781923729434) (lf 3244369) (lf 3244369))) (node (node (lf 125905692565667) (lf 704596) (lf 125905692565667) (lf 125905692565667)) (node (lf 972888033719779464) (lf 1144024264971305032) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15973613744) (lf 909801898499457032) (lf 15973613744) (lf 15973613744)) (node (lf 3473789) (lf 972878685588357156) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221798021) (lf 5772050443) (lf 999907981276201030) (lf 13221798021)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 8120901717) (lf 9150612004428334268512) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 8191264172823892541452) (lf 3195139) (lf 3195139))) (node (node (lf 5704425477) (lf 864776895462899740) (lf 5704425477) (lf 5704425477)) (node (lf 69823350956087) (lf 9371972910223507357750) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587355) (lf 1103490771766001706) (lf 17114587355) (lf 17114587355)) (node (lf 3244337) (lf 8781623037976501747732) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615939732) (lf 109963377180726) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125357748953220) (lf 1008911876090331200) (lf 125357748953220) (lf 125357748953220)) (node (lf 57731273252903) (lf 7969669054559328321544) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 855768598575562778) (lf 3490139) (lf 3490139))) (node (node (lf 126456052375714) (lf 136354072559706) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939109294114947140) (lf 126450682986572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007251) (lf 7010429357724455305228) (lf 2007251) (lf 2007251)) (node (lf 85767544340491) (lf 855785095410728998) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 221195) (lf 1144037459110920203) (lf 7674737351848366751806) (lf 221195)) (node (lf 105015777091763) (lf 8486340043499488362550) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357961242) (lf 1103500665089097736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 7010456383720266088468) (lf 3195149) (lf 3195149))) (node (node (lf 2214780937) (lf 85767678951452) (lf 2214780937) (lf 2214780937)) (node (lf 1144019871287689398) (lf 8265042167208377647162) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 123710025212065) (lf 1103503967247908926) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506491) (lf 7305676347593705472022) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 123157785346106) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453701) (lf 8265123235300205346880) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 7674584199774221926408) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457381) (lf 7969759139746015428640) (lf 3457381) (lf 3457381))) (node (node (lf 24741897609229) (lf 819749695819005996) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 1144037459110920268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 6272586616372495335436) (lf 8523800679) (lf 8523800679)) (node (lf 15033171975) (lf 7969930279830390702118) (lf 15033171975) (lf 15033171975))))) (node (node (node (node (lf 286739) (lf 981884780365135883) (lf 972878686393663536) (lf 286739)) (node (lf 846771849111306380) (lf 9371810775139363586092) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544200348022960848916) (lf 1035953265466703956) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905708437688) (lf 738667311682322444) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1140957193) (lf 774704903452196892) (lf 7674755370644922777670) (lf 1140957193)) (node (lf 136352328261814) (lf 100061195894838) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869901) (lf 1103496267982045206) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 828753600833699860) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 8265123215508996046876) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 1026922976333447226) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1103512764549021776) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 891795196571336726) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 125357748158536) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 109956934828104) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 8781587015776552484896) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 981890277923356683) (lf 972881985465417790) (lf 4630618117)) (node (lf 12953460909) (lf 1008900880974118956) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882133) (lf 1117018059967332438) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902529118) (lf 101164465848332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403111059) (lf 9371765730346996776988) (lf 8191327257303536304202) (lf 10403111059)) (node (lf 855786745484361882) (lf 1026920777310191670) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001999) (lf 134700912672800) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 7969876226739257507860) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875768844) (lf 109962706092076) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 55531042054213) (lf 900825483691229248) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568226422340206628) (lf 6051198663690790535176) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3424597) (lf 7305631313796454940698) (lf 3424597) (lf 3424597))) (node (node (lf 1026915284114751620) (lf 15435874388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 9371927884122838220872) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 8191327221019652587528) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 7674728330355460833316) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 139646433132555) (lf 972888582535184458) (lf 581639)) (node (lf 3422855189) (lf 9371954890327439704108) (lf 3422855189) (lf 3422855189)) (node (lf 8120901705) (lf 9371981942711529554020) (lf 8120901705) (lf 8120901705)) (node (lf 3293443) (lf 8781623033578455236620) (lf 3293443) (lf 3293443))) (node (node (lf 10000416900) (lf 8486367050803601473564) (lf 10000416900) (lf 10000416900)) (node (lf 11732417495893935570990) (lf 864793388137316410) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332690018385) (lf 1103503966308384816) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 7674566193072293806102) (lf 3424565) (lf 3424565))) (node (node (lf 1319067) (lf 119858981978166) (lf 1319067) (lf 1319067)) (node (lf 56630687899719) (lf 105558888316992) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 7305604282303086018568) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293535) (lf 7674737332057157451802) (lf 3293535) (lf 3293535))) (node (node (lf 90067113590792198824411146) (lf 136354475212896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 123151745466444) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7674512144379207122956) (lf 2023603) (lf 2023603)) (node (lf 1026906483658555403) (lf 936849888703545382) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 42334217805837) (lf 94568469331996) (lf 7969903271426765963326) (lf 42334217805837)) (node (lf 105015777091735) (lf 864791189650931766) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350219) (lf 134702523580428) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 6051252713483388846100) (lf 3326221) (lf 3326221))) (node (node (lf 5972959253) (lf 1035913683047907356) (lf 5972959253) (lf 5972959253)) (node (lf 175926223028256) (lf 9371846811632964010042) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890961617) (lf 1103496271069052996) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309887) (lf 7305703369191469744150) (lf 3309887) (lf 3309887))) (node (node (lf 6509830161) (lf 139650460008506) (lf 6509830161) (lf 6509830161)) (node (lf 48933703852103) (lf 8412724209487914467392) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 7674593206973476683784) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211625) (lf 891813892027105312) (lf 3211625) (lf 3211625))) (node (node (lf 59926672416781) (lf 9150404810258172526636) (lf 59926672416781) (lf 59926672416781)) (node (lf 15034097864) (lf 1144040757645852748) (lf 15034097864) (lf 15034097864)) (node (lf 7986798647) (lf 7305604284502109274124) (lf 7986798647) (lf 7986798647)) (node (lf 15435874315) (lf 7969786166841337839658) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 1335429) (lf 864793387331960843) (lf 7969876242132420296752) (lf 1335429)) (node (lf 4228259887) (lf 8265042159511796252716) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 1144040757645852756) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 8191102043237306908684) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 9150359765465805717532) (lf 7969930297422576746566) (lf 3288473609)) (node (lf 1531963) (lf 1026920777310109750) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 972862190162477082) (lf 6510321693) (lf 6510321693)) (node (lf 3326235) (lf 7969786154746709934100) (lf 3326235) (lf 3326235))) (node (node (lf 14698373275) (lf 8412724189696705167388) (lf 14698373275) (lf 14698373275)) (node (lf 14161584323) (lf 8265123232001670463546) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1103512765085892696) (lf 1859747) (lf 1859747)) (node (lf 3195211) (lf 8191264178321450680342) (lf 3195211) (lf 3195211))) (node (node (lf 15235080355) (lf 688204) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 1035937872303784008) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538181550126) (lf 8191237149027105013768) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506553) (lf 828753601907441700) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 1144019866924613643) (lf 909834889216999492) (lf 10000343173)) (node (lf 483379) (lf 1144008871808499756) (lf 483379) (lf 483379)) (node (lf 66526426882121) (lf 1144050653250650198) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310388927) (lf 8191210129628363997196) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7748434236364146507923) (lf 837755298235498524) (lf 999913473465630800) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 8265123229802647207990) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 1103486373316771876) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 891794097059708948) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 119858310889516) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115943860034904068) (lf 8265042170506912530496) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 134155788370116) (lf 7674512142180183867400) (lf 134155788370116) (lf 134155788370116)) (node (lf 3359063) (lf 828753601236353050) (lf 3359063) (lf 3359063))) (node (node (lf 56628540137507) (lf 15033172054) (lf 56628540137507) (lf 56628540137507)) (node (lf 14631395522) (lf 9150611991234194735176) (lf 14631395522) (lf 14631395522)) (node (lf 1007699) (lf 5534689831825006821388) (lf 1007699) (lf 1007699)) (node (lf 3539327) (lf 8781541981979301953572) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740205138888510980100) (lf 136347495612427) (lf 114361558171728) (lf 9740205138888510980100)) (node (lf 20669825044) (lf 9372062976718496792620) (lf 20669825044) (lf 20669825044)) (node (lf 16644833497) (lf 1103472077786349576) (lf 16644833497) (lf 16644833497)) (node (lf 3547567) (lf 6051207677487115059220) (lf 3547567) (lf 3547567))) (node (node (lf 3691175955) (lf 900805693018800156) (lf 3691175955) (lf 3691175955)) (node (lf 140200686117051) (lf 8265006138411358617658) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332287299617) (lf 134704134553680) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 7010501420816051503126) (lf 3359031) (lf 3359031))) (node (node (lf 1269911) (lf 136351656640566) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848774) (lf 1116998268757901376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 828750301493461000) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 7010501426313609642016) (lf 3408225) (lf 3408225))) (node (node (lf 11611234467) (lf 139653278580836) (lf 11611234467) (lf 11611234467)) (node (lf 7449731147) (lf 139646433149004) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 8781316788803793485836) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 12214255627) (lf 1071957877524906022) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 81000834017453136398098442) (lf 109961632350236) (lf 7674737355146901635140) (lf 81000834017453136398098442)) (node (lf 105015642841255) (lf 8412580088802280210486) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 675621316220600340) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 7231844334202947633172) (lf 3260687) (lf 3260687))) (node (node (lf 1261056275651919880) (lf 981870486714220572) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691389089) (lf 1008908577555447866) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714764496) (lf 134703328591940) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408193) (lf 855785094336987158) (lf 3408193) (lf 3408193))) (node (node (lf 15100813469) (lf 12885606464) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964745) (lf 9371972915721065496640) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621361843598295112) (lf 7969759126551875895304) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3244399) (lf 999900283084193824) (lf 3244399) (lf 3244399))) (node (node (lf 11068532859376786243596) (lf 837764093791649836) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107619411) (lf 125351037157460) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 8781343810401557757964) (lf 16712130743) (lf 16712130743)) (node (lf 837764092583575563) (lf 972878685991010346) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 1597603) (lf 102260353220619) (lf 8781541988576371720240) (lf 1597603)) (node (lf 7449468971) (lf 94563637755948) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 1035947767908483158) (lf 65426780905495) (lf 65426780905495)) (node (lf 893021) (lf 7969759128750899150860) (lf 893021) (lf 893021))) (node (node (lf 5436219409) (lf 7379517370382741323804) (lf 8781623065464292442182) (lf 5436219409)) (node (lf 11585104751532957843482) (lf 100061330178102) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305051) (lf 1103478676466827296) (lf 15101305051) (lf 15101305051)) (node (lf 3473693) (lf 936849887495585812) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236565) (lf 8486529180390187106332) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 8412724206189379584058) (lf 15235342531) (lf 15235342531)) (node (lf 59930162520133) (lf 5682227753418909384712) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457357) (lf 936831192845123606) (lf 3457357) (lf 3457357))) (node (node (lf 6778298403) (lf 15301640268) (lf 6778298403) (lf 6778298403)) (node (lf 119310502109321) (lf 1008916274136924232) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718439) (lf 7969885227341442498568) (lf 17114718439) (lf 17114718439)) (node (lf 3375485) (lf 855785095276511268) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074117765) (lf 123151745384459) (lf 107764488405060) (lf 11074117765)) (node (lf 3959840803) (lf 1116987273641639980) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769429) (lf 9150612001129799385178) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271870) (lf 7969885229540465754124) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 237589) (lf 8412553052910864777244) (lf 237589) (lf 237589)) (node (lf 1564735) (lf 8412724203990356328502) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668993614) (lf 134701181108260) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3457325) (lf 8191291198819703324692) (lf 3457325) (lf 3457325))) (node (node (lf 121506840682637) (lf 136350985551916) (lf 121506840682637) (lf 121506840682637)) (node (lf 109964384813188) (lf 9371846814931498893376) (lf 109964384813188) (lf 109964384813188)) (node (lf 1892455) (lf 828744803935240200) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 8781415875692177211418) (lf 3359067) (lf 3359067))) (node (node (lf 88859811120685952352403462) (lf 17046683734) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 5772050508) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 6124985642184786214924) (lf 679987) (lf 679987)) (node (lf 837755296490422283) (lf 828755801064947750) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 13422895236) (lf 1117012562409111563) (lf 1071975470918910040) (lf 13422895236)) (node (lf 11437512784544503578662) (lf 837769592020877366) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1103489669972656136) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 7674521155976508391444) (lf 3227913) (lf 3227913))) (node (node (lf 12215050386) (lf 8412616103305648078876) (lf 12215050386) (lf 12215050386)) (node (lf 12819325111) (lf 900822185156345914) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738332016672) (lf 1103489673596534846) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359035) (lf 7969732112650693017622) (lf 3359035) (lf 3359035))) (node (node (lf 1826967) (lf 12482871354) (lf 1826967) (lf 1826967)) (node (lf 126457260597442) (lf 1026926274868330560) (lf 126457260597442) (lf 126457260597442)) (node (lf 1108016365720846534) (lf 7674566185375712411656) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539297) (lf 828753601639006240) (lf 3539297) (lf 3539297))) (node (node (lf 1417261) (lf 6863008545114027376684) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1144034160575987788) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 7453160222693544607756) (lf 8523817079) (lf 8523817079)) (node (lf 622603) (lf 7305793449980110340134) (lf 622603) (lf 622603)))) (node (node (node (lf 11543879812) (lf 119857237147676) (lf 7674755369545411149892) (lf 11543879812)) (node (lf 9076653869361651925158) (lf 900819986133090358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867210) (lf 101165002874900) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 7969714097152671875092) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 1116978477548601372) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288670369) (lf 102260353433658) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013430876934635680) (lf 1103500669249847366) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3547567) (lf 7969849206241004863510) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 126456722931776) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 109956800544840) (lf 44535120437257) (lf 44535120437257)) (node (lf 15235375275) (lf 891813890416492552) (lf 15235375275) (lf 15235375275)) (node (lf 3342703) (lf 7305793446681575456800) (lf 3342703) (lf 3342703))) (node (node (lf 103915460059301) (lf 9371783753541599313964) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995625029) (lf 1008926169741606996) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050661371723958) (lf 7231844329804901122060) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 981879282806915079) (lf 7453376411968333201450) (lf 981879282806915079) (lf 981879282806915079)))))))
set_option maxRecDepth 524288 in
private def p29343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bce379877e8eeb1bcc3ba47538de61d4a3a8c7510ef91dce3a887728d4b1d44352474d8ef61d32323c79d0c8d1c163ce87048c431eac31047a18f5218823c4c7a10c411e0e3d386208e031e9431045c18f121702327c7830b810c4638083108027193c009464d8c9a004a324c6490025191e3238012a3e301348f851c58c2e4712319c6150c6514e62ed85388a7b176c29e453b8bb614ea307c5d90c1d18462ec8610a40b17d4306520386360d6a87ac03b21e9480603380a3023e04028ffc51500411afe36881458f021afa0a1c1450c4e050a8fec4f502f9477601e80c8a2df166c32146ef8ea21bba355c221009a4774355916e8dd7088414c916f05a21aae355878b0dd546c62e686408d1b1e6c34646af802646c435751fb803a0d1233bc03900b9023633b808ca3f30bfc14551f7807201628fac03500b122c600b80589137226c16388b080c700ec03147238e12196a338c08d0e4619c28f9c68f0e1545ee8bd808ca3e3086c8b751ef8e161c5e3ce8716a1e3012404686710f36196c02b800503690fae87883eaa3db019c052825b0cfd47ae01280748cf3023433c87510efa165a325c09707b2151c3254675811a19d432f80568cf719ec04651e98c5a0b42877c4d321dd192e1bc80490c95479e338808c836b06d40dd47858f461e142e051e58586250a8f1c313067d478602180c8a3bf08bc18251dd85320b3a8edc65f0d8d4766175822ca3af18b42cb517ba2f606f2376c77b0dd91ade3a886b6a3ab0bdc14a47078f161c1a8e9c18d04191c4e3798712a3a346948add15b232d473e01f8201239b06340d546738ce602328e5c2ff052943be04683eb21de19c28e4d1b305e5471e1368304839f0a640e751c589160fdc2548466a38712a462451c180d2073a8dfc2c305d946f63d886e18f461b828ddc42909f146e68d28729846e4572337c7290de619ba8dbc31306b519b635b87510cd946d61039186a3671e4437c51b18ea2193a8d7c605235b18843c787a30f4146ae05380dea3530fd4223848d22c9195632a8732a34f1d6426d51a58bbe18128d1c7b10e831e8c3a051a18b1e16928cfc4db0eb2181a3c8c7930f21467633c808ca3370fb427f51998e7a1d743da472d8f461cb28a4c23704a51b7e17691490dbd18ce2f484b10c65465e11b8250a2eb15a486847ad847a0b2c14e46ad8f5e1eb48af4591809a19dc356808d0b2206fa35ac1d1011a45d435a46b38f361aca8cac78b0d55197e3c5865e8cff012c046867f01b5464e3d786dea3230944362d15b0c09199e3628666a31f1ad4362c6c5045546363ce8666a2db45b411550d58b82188486a8782a317196431951898cb2457a8c3c03f00f54606034804d030a46040e886a9230b1e7435a517ba2f61aaa8bcc17b060d1a9e02691808ca302440f5822a8c8b1a9c35786450ca2196c38891788e1b19d4046464b811a19c433a86450c96196c3869179a2f2015a8c1c78b0e1946060c281baa2ff01c411486670d8b1e74362517d806e016233fc67f22f71e2c33a46c98ca21b228bcc00706a51a4e3bd8692a2e745cc35351778f361a9a347c79d0d1d1c263cd8708a2eb1e74339471b8d261dec38d46818d021dec35651738f36196a8b8c6510d5d06d6357808d0ca219e20d6c1ad002e06d28b7c185037145b604686c30f3619c28b5c18b038545a600c801f0355438601d90e0a2cf18c432cc7ad0cb21e7e3cf8620a197177c86546dd8b3a18fa32bc6570db944de89b86de832f06540cb85d6a2cb102c8b1c7330c0e195632a8796a2c3125c0b484daa2bf177c89d5127a24e1b7a8aec25322b71e3c366c7a30d9945663c78606a2af44d426c46538f22194c37c82eca2ab089c17647238c8a1c8c1f451538bee1764144860ea2a317b41a78420a29f0f7c2d3514d8bee17641448610a2971d6c32a86fb05dd452632c86f4a28f063401f81aea28b17ac319514382e20bba36bc7af0dad450626c913f8e5a1e8c3ab513d82da0bba89dc6150c651b3e36782ef0ca61be289cc7ad226f1ebc36550fd84a6188487e86cea26b0f7c2d1513381b209823c3c7870b8144c634e872f8f261cba39fc73f0f5e1a62897c5f30c7d1a2632a8688a25b1d1c3ae86e6a2571cac894c7af0e7d449e3d7878c8c1b1764306512581b23c2a891c17b09fd448632986db04c1447e39587378f5e1cda88ec69d22371e4c36751198be210d406c8422a22f0ae4314511589b21d663c887930eb114de2ed8536a22710b4888c3f30811443e00a801d067d44360c7818d0559442e0c681ff03b9442616b82a8a20f0c6c1db4d9fa20e36a41b88d9ea20f44046d683751b39441615982aca2070adc3145101870e0dbc6d0470f8e1e1dec34050ff8c421d9487ec7930f4906460c781910bad43ee2f984c8a1f318342fa8362a1ef02b41fe50f5873e016a309c4510c2543ce2ec8612a1e31c24877c79b0e4543b62798628a1d7139431450e9862a0eda873c38f21cb0c4c1ae50e3872e0d72870c39d00b5437e1cb835aa1bb188417687a10f461bda86dc2bb0c51436623290d78c421cfc86ac7af0f3d434e0c981dca1a3181429790cf8f1e1d8e3d18762a19b188435f87810f4d432e302863121931e34863c7af0f5943162f28606a18716cc12850c18c3208f4160829aa17f064c0e550bd8916185c25483f708c9) (ReplayFast.packedGroup 6 0x195c130534384c2181c32bc6570f314d0611b90fca67f12b4233533d8ef61eca94fd29f0e014cee96c8408a673189c18353378b36169a733ce67024a37aa99ac11f0242371a999c1231c094cc60c981c4a65f0e14294898ea65b26b44cb832d130d07c6366877103e2095a0ccc1990336175a995d0bd086612a4994c7410eae136a993c18b03894c9603f82bb00f94c8e17f8230899f133c25f53218bce18c298fce9f06fe3a6a98ec1f9263706340ee46ad8d5a1e32867d0cf0c094c661de83b91b914c5e8d690c4a62b37440758db6a383468c23342658516184212ec25d0b6609921d7c461075d19b60f180710cda4702989c55b03954c4605080a51b714c3e37b82eea61b011c010530b8bfa175a984c3db0a860d4a983d11b0df14c161698243054d4c0e16590c52603432489d526b857e49aa97fc5030a5d4bf61f9842b08154bd61f992f4a5f712c431992f989b64bde3ad87b4a5eb10ac319840b25e71cbc3d952f181da362a069c5f70c1d0336069801501994bbe15f8632a5db1a6c3ab52eb864a1022965c58925954ba63a0875702e2136a973c31b06b94b96351812ca5c709542de8532a5c3176486d43478c2a1e0a19ec33d00320d1a96fc315067d4b7611a86d504a14b6e30a92d98e661e8296bc16509f14b5638f83c8a5a712b4968c48b09b54b3e39687630a5a16ec20452cd89324b2e19883c888db12d423652c985860a7a963c5db0c514b160ce8250a58712c421984daa58308d41638260862f174429c8537008e0c5c19f52bf894e457a95ed2af25771b8c88d9148a57316fc12952b783b244128b2c42f22c94ad615a8628a56714342c052b18b9218a2957c06700d249da956c17b06054aae15f82a8a54b128495252a98d421e82953c72d09621d5c26c52a582261202234c4ad08d14a8e3cb8606a543019c035926707ea1d0c94fc72f08154a762df82a0a537177c30352998f22102c2d88606a52f05c427052958a22143c0105273892e49ca949c2b30c51499e2469266a52346cc177528f818a04b2946c42f24e94a2e15f82eea513464c34c528783b2160a942c6210b5a181a941c50d0a714a0630c879f046e464c150527fa35a180a93ec1d9054d49ee11785a6a4f3166c31f5277846e0a8293ad1ad0c0d18e631c82a8a4e7019c032927182da04aa937d1c524db49a43a1526b82ca0c0a934c7910c0d499e1fa846aa4cb0134388918322e21c3400581baa4c700540d5526186260e441ad525f808201f292ec29905a1496e02181b0a4b30c3c1bc872386a61c8c02b52578bb606c292ac02b012e0e1402b52538a261602928c4a30299493e2a1859280eb024c01783c300e9493601e80cea497010403f524987420182923c41501b549161ca80df24820d6a8ffc02900ad42a628b91fea11f42a41e783d9211d42a685483cd2125481e9038424a48747d40a1524184d609d418fc31f063a175a91fc01b019d48f68b981baa4770bf431452398732017291bc2fb0c5148d601e807ea467005402c52318a1a14da917c59b0b0948b62818532840f00fc103807ea4570c2c1a85229808e0cfa913c3190685489624c8620a16314342c350afa1620f748574139827204ec3145223846e0a6a910c3c300e505060a0807c8683007c1a040078e2a19ec32d871300ae001c1a845758bb218a219ac1bb0d521ac438287130eea0cd41aa842f0ae9487e20e80daa43b027c8c0510da21a06aa90dc31306c5486624e91eaa42f197c02b52158bb20a3a909c54706160d4a908c03500f9483e1f685aaa41b43fc299520b803606ca904c1852303084c8c052078e7a17028f6c313068546261099188a3d718848f3c6fd05dd0c6618c83170bad476609e813f0c51475e01f807ca31f1b5c365518b842607848c4c1832303463c0e8517f8f4245ee3ad84d8a28b029c880c043019d00b6048802d03d61eaa1e3c3c70e421e8287cc7012236465a333c66700e1432e05391e08f5f46540dc4285807e01fa13ec27d0b9e0a123d6c3dd23ad1eae032917e836b01340da47a9809a45ea3d3c6152315164611185908c9708543254645809e1912375c04d0dd5073e03481ce8f4b085c8ec47a3844247b23cec61523111e6e30a90ca8f27176487c478b80ca47aa3c4c21b23011e1e30c87ac8f0318548a2477f871244023bec04301a5184e2ec861280af012402b446d8c2e11b2234c61708d1119630b84648203019c08041b9809a06e203ac06500e9074603481d08207019c081410780ce041a1aac04f06a90d4e027835280e3019403843b180d60ec21a8c04f06a10d5e0278356820b019c08241bf809a06fa0ddc04d037506f602681bc81b7012c06d43af80d60eba039c06500e501de032807683a701a40e943b380d60eca317c6150c5d0a6e30c829a88d7185c23544678c2e119a150c61905410a7e30c829e853b186414e46318c2a18c231ac6150c691dee3c987868e771e4c39d46db8f261b6a3b2c7930ec91dc63d187888e3b1e8c38e46bb8f461aea34dc7a30d3519263c586488ebb1e2c3b847158f36479a37fc79b0e291bf637f86fc8dd31bfc37446d58dfe1b52351c6ff0d451a2e37f868a8eb71d743ad47478eba1d1a39ec75d0e791cce3ae87328e431d7439046a18eba1a823b6c7810ed91c7e3c0871e8ecf1e043b3464f8f5e193a188c7af0621)) (q (ReplayFast.packedGroup 6 0x95aa43c4ad09622fcaa42c5670f1d367e1fa937a8eff367c3bf5483a8ae103aa40c4ad27f151fe17991b30c0951be1f9946ea8fb44a43aa547b803206c2a3cc5c30c5145961f991648eb31d643045477a4ee44dc8cb46ad8d5a181aa3ac4b109b551ce258914125f951c61979112a8df03148b2c5e322c951b639a86d526a951ae94890c4a8d31e448d25467a236094aa32c70128c7446c9aa54618ee21e3c8d2545f8c2a1dc43c79382a8bb1e3c3014ea39d3e39cc2698ea2a8b70314a2cc41128af4d0c12b443d887a10ac59952ed82da13849768128a8ab17cc3205453887a10fc2158ba4a37b46f43185451a572102a972c0c525c9513e30a85df24e951368d68608a8970a3466c542f886649d29bbc49b26ed000e10b8002a73f11349cf53038bd64c0a3d5c0910f554e662b49398899f0f3c267525d843a4972927c3db249d4ffe1ef942ea76b124c9da507b86f241ea83cd3ff20f14d462469350a443024c910534987e64d22236c3f708d911a62458468839f08740e747a581361e92a18c195286151261638780a5fb124c97e52a1891a4a823c5c08f0f1544261589108828300f40a054478916125441e54458a9a1912a21c4810baa0ab2a20d11d04a550fe30a861710c150f62e782a6a87706840fa54398f2218129c3c17b270d50de061934aa86b0b6c0805433803600540d8543184d2071a391c16509bd0d5618583548c8b1c8c3224f33891a3cca999cbc10b1a28b2799c49b093223a26f9cdf326663cca628c5ed0bc617a4628542f86e641da9f7c5fd0a16157a6cfd3ef1b3d1dfe9f78dad0efe36c29fdcb95018a237a9f7d3fb27dd50b6198832f130950ae0c08221037150a60c681aea84f00cc1be85290665509643781a11105508e25190daa8430764104541f886210d421d8c0ca83b00641ad541b8b1214b29ccc5e10a064e643025419846a4352a0bc48d07ea1022a0ac62f2192181aa09c6530c1150462cc8562a81f07ec118540d89de18a2a05c1ab0a7550262ec84529be7049408f8df28d4b17342ea8286834b1a940d25077a0ee0dfc1c29098a7d70e1467452a3894618a239ec5e308421cf4951507b86e24faa83bd077071641ea9f6ceb327da34d2a03c6d504ad50166988e9d06e63a7aa01c5e30c0d45768ae8604a13b0dd469d5079a13a41e41c6907aa13b0e0c1c2909ca8034ffc67f838319d14ffe1b6837906ee42229fec0e71e454fee1bb837906e642ca353c21b0d4d4fe635691a4a7ef044c12182a8a7eb12349a753f3a6b645229f8c5b304a54fbe9f78389071642729f7d097071a42629f6c38b1d6d4fae1b58d92a7d3142c29c53e78a0614b22b3c6cd04ad158e2b385cb0ac54f967f981e3201137be6f78f2f024638026f7c125023e37ba9f1c5df0c5d4f86161915ea7bf1e3c6a5c6cd04a11ca639486089a5734846968d1d024234aa690d3df1a42048c6a553df824a047c68f53dd8d9e45229edc72d0eae4f6624984da8e47004400287229e1f3c3c0738f86a7870ad49e153d7856e08bc18353d585724eea9e9c0c308214f462fb860ca79f4d6412851dba3b608aa9e6c2bf050d35a676f8d6901ce3d729e5cd8301d234fa88fc0e11a7d42ee85d80e701da396285dce7301c63b2a340c1bf0d02036a850cd451fd7038469b4d859b0a3bf40718ea29fd3124c88f4fe5a1423fa47f285431fd5428685d90a10a8a428a85dc5470a9a42ea9e4c2c70f024f1e17693c58dfa1eda9e1c4a10226051a9e0c6cd04a54efe07380ed1cbd4ef61588304a777128431453b9a68645229dbc50b0ac9447e1f993b5223e44629dac0c325f94ece02c801703854ec62be857f0abd191632281baa75f090c9d6c2b305514eae250814ca42f060411181ba8d6f485c393466d8a26157a335c0a30246040a080c5fb0c7d000e14c81e30cd60404001800f0cd919ae34a86930d6e19ac0e7800500e147a611291e88cdb084c33653a9809646729d3c3230bad4e960228344a747074435c86f30b254e869a98592a73f05c49ced2910c114c161589304a73702fc06188faa7331e3c3b1852c8e7f1cfc09553978be618329cac2b10c514e4e2ce85f90c794e461b183a6a71f00dc02f538d865e4b8c20685bb0b7e14cc9ac8252a5c71cc439a87670daa4b8a9c5c5bd04a94e262d885b3268d4e1e25184faa70b17ec16d8640a707177c30144038b76100c29952f589264bd29c0d235028d4dfe88590b0a6fb142c29b52df8a7214dc02392dea6f7122c2568464a6f30ce419d8020a6ef04bc898840ea3f700548fd5375858e0bba9b9c04101054dc688d8250a47b48f402b536f8e561cdc211536d893603049a546dd8bf21b729b5c5f30c1d4da62fa860e8b8317049b3c73308114d9624c9274a6c71ccc2e053618b1e18c29afc5990b4939967398e65024237129aec25326b71b543cc8606a6b31d9c3685357846a02fc1295355846a094a9a9c75123394b969728620a533124c21f87a10e021ccc94c535188824d3e1fa840aa69b4d34075825b1d21394e7298db7024239529a6cd3301d63a9a899c5f122654d2e1f9843108154d2624d85f101b210c40608423223e102a9a3c40b268b094c9a1c6d50e694cd63c187670a5949661e992589ceb18643b84e679cea399a890c5e5268539d699a8e75024637f2795d1210f65399e7338f2a8caf) (ReplayFast.packedGroup 6 0x30ca9252e9886a122c8e284a925d1581ea249605a272549aa44c1a1291207d2345c68b0ebd580e8a19601a60e094aaffc6cd0d0d1cee39d8422abfb15ac97f528b82e24a2aafdca012a5229b2afcc0c328c956e608995b8abef0c7c1b1534581864d1296ad2d50e8957d60a3924d029157ce0619550abe314dcaf7c04703554dbe1f9936e8897112c21a8b8eabdb181c8648630a4df178c93755eb8166037aaf4c73b2179579e8639360abcb038426d50d58eae1ec486a55e3a252119aaf0c45521e548fe00b923eabbf4504a0b50d58bd212c486a511987ee12a488c535181864d149a855dda6f214daaedc26d054d57662f38ba2aa6b030ca9a55d78656444aaeac0c326a155662239558a51b178c94655d3894e1902ae8c23504c1573e2178bceab8b05c4179555baab65712ae6c4430656458ca0b55cba22a181aae4c07f0295571e00b801f067d5716ae2849509162f02ae2cbc3091e2ffaae1d2750b624cea985c5db0a164c2aadfcb7f092a2e4a2d9d2850daa16cc128533f87ea4cfaadec9af0ada261aa9ed5b5054d514ea9e9453089a507c5fd553dab7e54f4ade55c189623fa2adfcbf5181a10dc5c955bd976a10b461455bb8bbe17942f08ac8ab730ad41548153028d56deada82a8973f10ec2278b9eab6b09241258020ab670bac7c555b19eba0bac7ce55af8c0e56b62f285e314e153d6a7a95a8ab570b5c18152858f324a122d9c5b90b6649d2ad4c2d70c81569e2588433299e4f8aad2c0fd05514f1e9e38630ab4752dc16393c6ab4306748c8559f832206aaa44d4890d79567612182e10551566e12182e1054d558630b9560ab331bdc179559782da561eac3812eab2b12c426c53db88564f6aac9c50b0a7545862589160ab2307ac12b473b8e761d0aa33d4672b1f16b42dc935cab1b46946a5d0d10f1e16f46a553cf8b664f3aac5c5890f4156260b48128ab0f1a74351911b0c4216e412955818b165602976c49725d9532625694c8ab0b0b1c3195583834224e2a4ac0bf02ce5252ac0c1a125b955fe0d0893eaafb12d42568c28aaf3177cabc557b834224daabcc5e3184551fe0b6947eaaef174c1535441846a02fca20812caaeb125448c5467a4ea1c042d994668ac7480c2b15571aae2125424b88ecaae71274440557197c2127448b52ab82da4dd28afd15f01fa4aaaab7c5d9048617dc2eb556da236549a329c6530c0955ae12182aeaad30fdc5fd55678b161dc29b3d3670ed155961fa956387e63082496c1a1125944d6246849917b54356317913509b1147628e90d4a1871b54861556187ea4cea8acc2350f0a4562aafc331259d557625a8c24aab7123424c849317b1556606194a2aaaf05b4a4a555580de04baaa9c43f157d55469a28410aa9f1dcc388554d896218baaa5c5f7051209faaa4c4990f0546c608b82e323621202aa3c1a122eb140c2f09174aa8b08d42f7864ea2ab0afc8aa5543a6b2095aaa0c4b10f4d51b6a3692fcaa7f17dc22a860caa7b10bc2218b9eaa6f54dc3d0553b856a15d2a9cc1a129b3536486253dfa7be181aa9bc733286d54d69a29436aa67095c12985bf0b66103c2948604aa6317cc31e552f88a21832a79c5e129e554b61ef858f0b4d54ae2c782270b5154a60d09527846a09429d3c321274d5496a038620aa470ac42ba55218342095a191c01f00320c8aa8fc06f0791547611885a4aa370fb42d1514f844e453aa8cc06f03e94b7696e8620a9e3089ca7855178b8e1202a8ac2b104860b4c154540ba19a07d2390c06f0f421c841e4432386460c54a055513887e544606294a2aa1f543ca8888e5092a23e2a88c497093a2f0aa87c4990926126c475550d91fe12745e4550b968212744645509886623d2962c2352589541e0b691eaaa0b163ca81c2270b49540616391eaa9f71da43b586d50e6653ec12a54ff844e0822a51d389294553f62158bd4a92b0b1ca4a42f18d461bf40b682b3220a0a9c07e82bf24e20bc40368227041953ee2df840ea26b163c89a54f9818a4e24a4254f787f6046424054f58b9e4422a79c5690c0953c61ef85aaa9df1b4c36a87330c4216dc20754ed8b124e62a5ec2e10bf6190295cd2b9081d4f6e25893db25f94b6696c8410988f52f462354eb86624442a74c3310b124ceaa73c3a300760ea2a1ed43d0c81539655082c7180d538e1fa83f3183953862178904a9bf090c16f82a6a9bb44140ac82a6a9b743fc29754d9846a4f7aa6bd289255d535689892fca9a74524129823514c953462b689d2a90b521430354cfa5ee1362a66c1691199532e226844f176153262588c1ca98f059ca6252698bbe49a2a62c2c728d550be2f1942ea987007400c80cea983030c12951c9a392181aa5fc0c3235152f62158c2ea9770a5465a54b98b7e0942a5bc5eb058e18c2a5ac0fd029552ce06291b8a96344dc91153418c324d02a57c2c3234a449c911512da25a499aa56c7330ed1435e86b9266a9570c8ca54c3150a6d49b60cd818d0a71367e2ef843f24da367aa34d4690f65529e89c8630a94b10fc93a54a38c0e52863c7949f8d9a1cb4a28549d8b7e102aa4dc429268d52660ce83250a75525e9ef8608a92b1b3c9aa54618c2a5182a49c78f0c114fc63b887010f1e446c9f88604a92303f49d6548f82da04ba954d2a9025d523696c840ea91717d42af5489a236))) (q (q (ReplayFast.packedGroup 6 0x447e88f8b4509322d42001c0910005143e287853caac31234ab056c18ba6172c1404c338bbe30ca928c2b902f64942b5ec3f5081d56feadf849309322e122b2c5fd0ac95a9e24a942e8b4f14440d3853880ef5ac415d85db0c525a9cb5896c10942128cb5e966b00ee4c741f785a6ad7b14f487496bcad83510cb585691ad222df2b5fc1530285598e2888538821f008408795b698a33144b3156bd80ee4aca8bfc4b122fd529e16194a7232d5aee2268bc2a5af129c96b82eeaca3594421784431665447e246848f168142ee85d8d57223e34c2b5cc2372d655ade15a92a2a1f3186487c562d8b32160ab0dc19d232d3fde7fb961b18193fde249962c9f373fdc80781e31c59387e1f98b9c9c1b058415441e79c1a3fbc71281e71f39383670681e103d6387a706ce0d03c63e6ab5ac2c70586277ab59c2c305395ac628692df27055abe24984e0accb15b44ed411182225992b56c50d27d21664b55d31d0b054e0e28685392d464e0ab54d2832d3b5a748e6850d2d455a9e2ed82b925465a9a910c02f24415a9e15c85db2d4e18a2af8c5d3031e57c2b53d6932d4d498e00d9262ad4f143425092832d3a5a968e696a3808e14dab50c315004134e6b4b8e7f1a72039c730569f8b2a1bcc378569d8a1a161cb4dc323076d5a661178210ad2f35846a380ed1da1358607080e31ac1423e1ea908ead2b0a449eb5693845e5a1a9fec2b9258d0c8619083b6984355f461084b118751b3e3678250986731446194f939f264ff46d841098212051c0a880b6a58317ac9605691965a0b04565568f85860bba89cd139232d57b62868587031a57b27bdcd8b1ef6039c77f568da05e416c316905eaac755a4ab18c04a31f549c8c792c0ad17043424056678586599ab44ca81150a10fc54546578bbe195c94d567bacf63a9a53dc5fd290e175a534ca6914f54bce9798410ace3516460c565785862962a0ac95912de0b044c151e5a82a47944a24b9f889a2e7a7d6d0151f5a07847fd565596ae0b0c5844fa7a01e3e9c0f08ff6abdb07742c353838a1a161c8e68538a603177c9c182bf2601521e12282470041505616382cb12b52de62ef95ec965318bc31a85e716520b0c5bc52598bbe5052873c5b1081129ee56e82cb14f52ffea438bfe8a1f14e4287833e80ef0aec2cc966b0afa075c0e694430a1a077cb4485370a724c7410080770b56415e1cd90118c1a38be87983bd8bee0a2a03bc539033a176c95180772cea0ce4b3796572ca90ce6a0f896280ef14dc08e829500ee14dc2ed81c5077a0ce414a92a308ae38b4807904f1fa241146c180910a8e009492c4077a1c20e7c03b904f061e0e4c82243bd838a14dc2ed92a32ce20a548288e2f1faa40448739057077a26742208996a023404410a804d1c5e0244828806b20920f4c8b656718a6e59c419cc33906c559c608e829520ba0e6cb3856898bb60aec951966b28864a0c98e968787de16aa03bce2d201e413c82a8091077a0f2c03b5685a32e2c2ab41c5d504fd46f616191bd053d297e16182c714bd59eeb3d8efead0340bc80782eb1ee959fe161829aacfb35ec74c80ed1ed92ffe5fa84b517fd59ee0718d8a889711042255679808a033a537cad1059629ba534c2c7058629a2b3bc4a30ae902ae05580ad0bad59d64e8844d13b92ace2ef8ab2ace7030c9ed5671a0a259c41879048ace3414482490111c5e415c1e98091077a01de1d8866500ed59be8cb82c3296159b611b823514c559ae15d850d0bb6161c29b831527760edab02d605296d59a689c862eaccf1b3c8cb566587f61202b31c5e118694d962179364a8870aec0ec94a902261284a218161055552a628681d90b0e52a41db562b858e58aaa34d46927c5598608582aaacbf128c881565d984610e45d75659acba1114b2c565d97fa10e45cd565bacba1114b2d565d969e10e45985655acaa2d5ab2bc4472cad596e2188b32acb310c45d3565788762d3ab27d64f088a10c45d2565588622d8ab29c447087628aa509ca13088610bc50a4a13945610dc5095651966210dc5a755e387ea1234af1564f97f610e45cc564d96660364535564b8752539c02c558d83425632b24c113090930ce2f38c32ac8f123424c8a92ac8b0b1c1765637866258dab21c28b0c1d59060d089328f671ecca5b563f8bee54baaf1d5e30f3d58f62f491990c5d2ace2f485eb156558ee2fa952ea38317a425a83f7238218bab1cd639091a123c5e45639980a12645ee5637865e2e2aab4c3f52ad158a6b148c08ac4f124cb135317a62e513c56353cfa79e14ba9e6c0d5279958d625a915ea3334664211563387ea457e3c7878d0e82431c8af8466ac631cb486a46ad8bbe1ab2934c63324d21ecab17c433087e28aa937c43324dd58b624c8be48ef708d42f5877aac57124c256933f23461e02b14c49917c1589e24a8bc4ac4b19bc1f35493887e124c2d987712ac214a4a495623813e0fa2b10c1a10b651bfe0b093928ccb1bfc332561f8ad227328acc5e522b158763c795aeac3712545e45619a686103a39dc3f70e75585e19896168e771cec2335617865e2e12b0ac5e907ee12d48e0913aa6d70a2c9b556138e72108aa60c235298158460d08940ac1f03f40a352f9a5f244ea905c04324154ca62458435265242f2b06c4410186527638090fd0e5e5272b05c4932c13) (ReplayFast.packedGroup 6 0x2ac461a91530bee0a1c5b0824305862c426a1c15f0b4616641b081211a860de41b88d449a87057c2d1859906c204846a183731a91353e2d1859906c204846a183731a9e05846c64d4f8b4616641b081211a860dcc69a8d4f04b60d046b94d4f8b4616641b081211a6a05546a183731ac602741e683411ae6353c0ad8d549a9f088403387a3069e1ea26a1c1551b5a3e340af80e71e3d34d62d1859906c20484030907b1a46421c1b68dac9a470dcc1b38d988e371dfc02e803b0e360dd41b5837121051c6e38d908706d242ca38dc36706de4222090c12100c236840af81551e1d048603085ab02aa5da42ec877f2f5236746ae837d1b1e048438d84c902be350c6bf923704625d2c07080cd1a691c6e261845486134b7c19e412189c650c46cd83cb0992117c2508471067a353c94190b1008e46d498e833f1a460a5c184812107661c6c08257a982aa0e2c7c2815f01ce3c22a18c46f21d10d06993928328620d040e554318bb217dc30781c52862005c91357a7886234e2bd2c49b093a2f1abd1c38f0a6d5e8637e91beaa670314a9953658bc64d92bcfc06f018a04babbcc3f3085e102a893c0c52ef139b68629127218137ce6f98e6ca8cf02fca33579d8bbe459a9a8c23726a15d5e2c4948c8eeb5d5ca244663804a15dcbad87750cc5541e24b9506ac033db40738ef69e8b038c74c47ab804a1eaa79ccf450a8e3ce283bc2372c013c9e1bc90769bf337e479381231cdd4f96a0685aa9b47151c6d14e698d9a549a714d3e51c5137be6f78e688cdb36f42948dc88b3b17e42ce866caf370acc0fe979982b20ab258bd799162e125c45d57998922122c45e4119803a076412590b1220a04641db579783b20acc03e820e817708ec05d8252af2b176422c57938b12352a0c3c181030e0942bc8c589177d5e3e2f286c52a4d560eac189caaf1b16f412851ada35a53cabb8c58b2ee15e2e0bd84f8af13076498251ed807647b2605c44d18155e1e06188feaf0b0b1c79557838186269abc0c5fd050d5dfe2f5977d8c2a0b2c8b357698b365da2a7ac155029e53d2bbdc5130b3e160aa7fc2c121820bb40e694feaef3126c87e57778582186486e577581560082bb9c27f02ba0a0abb8c1a11a955dbe967945c8683005c1a0576d8b3e50d2706c15b1c195dae2fc859f0ac156362ef858b2b195da6a98976782c244babb2c4ad27c546661f985e90c6612c42159198806b00d403f5761859608f414d562d83b2056c1554f298a2658b26fdd7611e5237eabb1c59924a55d860928dfaaebf40a42a38fc6ad071734b41575d96f62b6c1658a78a88b0f6ca22575b811e015a36fd0c105821b7abacc32d28355d5e9e29374aeab007c796c481076d37fe24d87709bdb37b4091811f1bfd37b66f681251e5939a67348dca9cc7398c6df4e7980320172738c01d06b539b66e88e6d024239fa734ce79024239a2731ce63024239c26fdcdfb023e37a29e5c369080a235a794c1231e5109ce9e580f301ce3bea0cbc1c9038a09cc0cb4eb785720522694cec106e63ada114c0e91a51084e0f18213045106660cc81dcaea70e3c8db5751943a01bc5c6429d847a0a72ba7c6c90f495d3603480671bcd5d2e15d9676919f24640b888ceae93064c0e1574782a2051aba2c037019d499618d8362a42f151490b86b10eea15ca008d26506a6003400881b4ae875d0c5ba816911a55d0e0b8816712395d061ee83d109b15cfe025804d04c54f3e24f84c109014f0606193c09a97352c2d793ce9a97352c302573d818a126ca51573b812e476c02b52d189524b42b9cd1110caa500ab9bd19713ed5cd61e583e8a4d310cc9345733a78a52da99ed33d227553c639a872d0dfa1d5c17994f109c11d2e25d81030d1e1d2ab98c5fd2e5f144c2b0572d876a11fa8efc2b723bd5cae02396a0ae5310bcb72929a815f56dc0578020ae4f2e3453f9607165d42b61ea83cf07ba42b28c7c5eb231d41262a6854520913cae2f58f2b0f0119d60248674a84f0ee4a13430f87a60c3c1a8419b83ba066c2c057258a1a160ab91c59b0b495c862cd8582ae3f45249a192fcaba70afcae9571d89264d12b8dc513250d5c6625082b90ae95c5e2f48f2b0c655c562ea82a8ae274f14b4746398b9e173408992a5056a18e2b88c2c12dfd5c3e2e785cd0902189c154570d892a1dc2b85c09f05e556e625095b8ae13044cb83c2b505515c161d68580ae0703149aa5701846a5bf2b7fc23705395bf622696ceadf71624a1756f98b125182b7bc3f308415bd60618e60ade712842ba56f186da421a8cfc493087e467ab77c49b08215bb630c82370c9d5bae11e82c104bd5ba62cd96e7845e1692b72c78f2dc71cb4888527d856649f2b70d28703b255dab6fc55b03895b760c086af28554cae245932aa11f129c847564989425922a10c2b32841044625081108f5b08943d6534d81c64d32ac8d5912b33186c0f781f12b3156463b887010dee446cac882f2a5ef136497b913aadb7123c3805345a86e08dc9a256d9808a443c06556d780c234e237fc6ff0db95b560629148abaf1264aeb56d3808a0cfa948d2910c095b4611b96cf817e4d72ad5c2b12b555806b00968ead9b05b424b84daad973a846c180e31df55b262568780ad8f4c1416981f906095b1616082ecad8717342e780b6977b30dc5de842d1831)) (q (ReplayFast.packedGroup 6 0x176414a8ca096cb088c8784b358bb208bc14a8b350bb650cc65a802916ca029c644801b0b8617240ef80e7019a328408e8153026e0a046688c6f0386023c0388cc10cd2096c8ca942a96cb2cd411785d9052a2d945ac4bab845e176414a8b6581c603b4644815119412d862ec944a96b3176414a8c7c95d72bacbc14b35802a08bc47a4aeb8bb22bac4d5842f139d2bae2ec842b086626c252ac42f174124962ec828d18b523d602c8abc8cdf19bc1f443bd86ca249457583bd11ea34346778cfd06f2018c63148f595d60ef447a8cf719d20dd41bc8cf12492317a47ac36511e90ef61de8aeb124a0d942ed833d19dd0ef62e285a1077a07f42c143bd943a2bac1b283bd236e317a1decaeb06ca46dc9018c7119da0ef459a838d124a0d94117815d14a90ef659a838d0b422bac1b283bd236e33e21dec5c30c7e023c03280490bb60f5c5ac867b0de60cf41f78cf119be13a467a87ad0c5a0ef25acc225236e337a59acaeb06ca176c19e8cf695d71764117829515d60e1466e4aeb845e287455ec5d9052a316a544c5d9051a337252ac5d914aa0a546444a558bb2039c14a8ca119b2335c27a845c943b0d94030492586ca24941be837f00c231a2492c3650bb60cf41b28cf70716018462f48f58bb60cf2276c5992e5d048606188fc818f1764063812121d60fba21ed5f103590ef64eb856b13290da616182c714c5080e101817102d221d2101c97b02ce2202090c0c70242183427483ee8243031cbb485cf0b9617d42fb83ef06c213b4274815f02c2056c26181210b0e0abc87483b7003a006499280cf028601741018def1be60174b2c8a55087a41e484e4121818e0fbc27490f302420beca07420391ea34e2090c0c707de080c2fb85f5217e056c0b0815f09d213b41b085a50afa0ef40a18121033a4a0c1b496d711eb249447a844511b1249621c843111ad0da66f98def1cce0cf449280ef018237b407283691da614a45ca49259ca6398c074841704b639ec6dd8e77077e2a42090c0c72ed20fbc0ad83bd09da080c0a185a50b1e073427484c302be17d41b085f70bba189c25385d9124a19dc88581ff143a34e49ca812114ab03c46904925a5060cf44928edf1d1203847ae4925924a03a40778e56943b189c33b910b1a724e54b2c965b2c0e228c452842d113d080e9928203002e077415a8080924b050c7ac8f5b1cde37e49e5471b858e595a271caa916160b045ac444b962a2ad41608b64877b031c1f784e921e6106c1de4341925a25f2090c1212e4e095c36886cb028a431c31788e3143a5d4420f41218242095c36886cb028a1cdcb348abd06822b22090c2570da21b2c0a290c70e6e18bc2258121069e0d04b2e91248243249452a812117dd0d061a0844b97ae24340908a40883f16340fa434187ee10e48a841218b1a5462063c5ab024218340aa85f70b9e43cc06384a72ed2138c1a0822f05ea057c0ad8e0d00c21c6c87d96f3019a020420f843d11ba112c69c471bacee0334040841f087a235cbd388d8887b37cc733843d05962a0c2188a80887b2b8c2188ae0883f2e6c5d38a8d2692238a1a0c5d909c618a424485ab0b46166409090f30c1a17340cb85f70bba173c06383610b1e089c253976902c2107c24f967702b6383421e834117762a3457788e3175e0b0407f8f391e8d10f659f8b33159a231459a80ff2381107e2ec84e30c52048430685f70bba172c2e780c70b46163c2d58227094e5da487d846f1c1a161c21e931d2506107a271c5a30b560484306815521e617dc2ee85cb0b9e1734063858f044e129cbb4862705f613fc0b090fb02b612142be92df055e10f420fc41f0dee1ec43178a8d167e5b14577443d8c2a1864577441f8e5a56fc544841f06822ee40c38b8c868318bc1a097a10f6d107e598843d083d0d0652c93c91599048606385a30b32163c2d58227094e10a4090923108aa138c2ba8b610c2a2bac31787b10f6e1bf41a08bab22a6352438d8b3915d20bcc15a816711bd1c6e30a82270e3635126a4d1bf166208dc9e04d4592e246fc4ae471b8bb24a4c15a871b1a87261c61ac49b10ed0d065c78ba1186a0d0269ac589170130d624c8b809757129c31787b1130e1cb41f9963d01b250dc24c8a7e96c35da44ca4aeb8bd25762544cb85030e2ec238dd5670ee21abe2c48a10883f2ccc5978b3929d62cc21a0cb81030f16243b8412180c6168c2d58155064a031c2cc858f094e115427183410986057c0b084292ed204840c3441b857203320c3cb9b175e2eec5d383f5091a505c2f6872b0e6e108c06c8a8d0bee0a1c121934515dd04862148227030e048430790bb0bba02e431787b10e5a505c70f840c8243089c21481870bb2182c91b81210c5e1ec43db872d0dfa505c5ce8b3507e60bccb1e80e10819061e5cb8b8f172217b41fb862f2c7a1edc06c86fd1502454c2fb828704862cc48df8ae08243179c2f58b9717562a24a0b9153050e090c39a8b3b2f422baa063cd3500c6168c2cc83610242350c6a7837106f21c6c063860b1b01031e2d1859906c20484bb4815f02c2350c6a7837906e2362438d8d3502b6354c1a08d6f0a8e096c5b0834b083e106c052806702aa357c1928429009e163c2538c3515922a9c110862f0f621b343968187081a031c35781be986b168c2cc8341050e091cb3c8fea96c3) (ReplayFast.packedGroup 6 0x6f42cb420b82be05540e7cdb701ce36ea0cad2651b99064e1ca8360806736ec0068d1c805300a41d88dc4805300a49d988b106a100a60148dd700023472014cdb7005207140e196df0a7e09646e580331a3a039c6dd8dc5029e05540a98db92622374c6e381cf243d00ce6ea8db7001a01640308dbb007200ec1b280e91b9219b46e892490616373c1e680328053005c02c8d1d032636ec0148b64832733e468e4029831636f401481931b8201a40ca8dbb029e054c6dc82af1b8e0a6410e820b0b4237546e7838b01320f3c33a420b9b8236f46e1820b03c224aa0e7c67d0d0a4614389868102fe062c0c98dbd1b82073c0ef81e12646370a340c1c52dbe14fc6e58dd507b20de437645979ba24c5407981511b7500066ea85971b76054498a80011b89165e0798dc51ba2000634080011b7e165c6db83b184e20ec2340c3db07a20f5c6e58dcf1b9a06f61ca92028003151411181bd1b6e05446dd809500020d941bc83851b9646dc6e441bd8446039c6dd815502a6374c6e3825b037a1ac437987ac8b2f039c6dd81531b8e05546e9862d07ba371406a93150b1e012c2cb809900aa373c6ea86430d021a0c3bb91830dda26541ca8dca8ddb10741ab459782a6371c11281551ba618b41ee814f1b72019c046867b0dda1bcc2cb853f03924cc412c925d1b811a0e0a98dc7044a05546e9862d07ba165c340cc6b0a7e335c0cb4573871e0d6a267c0990ce912fe2ad836286a3071402c85fd1b6e37540118039007619b46e2826d1b8e12fc6e48dd51b9e0df40068dbb013a012c03086810732372c1e6830b06a21c2c8c187050ae60ccc6e093b111e912fe0068dbb249219fa1d8c1c30036037a19ac3cb061a0ec2006c3351b9606e46ea800d1ba2337c6e790e123ee0164336801702a236dc20b81c52b2626e219ac15116ca36dc25f83350a7e06e43418dc71bae18b40068dd1082a1d343a784cf1b9e0e5c73c90e28e9b1d440dc84bf1bae0f743418dc70c5a08942ca44bf837222c4b6f43359bae36dc0068dd1082a0f740dc86831b8e18b411285970ef21d3426784bf1b9e132c1cb83ee837336fc6ea81b91bae47dc03080591b7a0d9401d866d242d06e66df8d0d1b8606e46ea800d1ba2337c6e790e11b920c2c1ba8547042a01648fb80231b7a19b40c08334801b375492480611b9e0e640068dca9a1b36fc6ea85a11b9e00340dcc1b91b951a0e6e2826d276506e60a98dc702a208840aa814f1b6e374c12d93111a921a0c8b88d0d030206e26a4d2471ba235161cc8d21a83a016a686d1f71b791a066dd867f81d23742004c04b04b60024386867f232a003c0df40098012002c3404cf981ce36da676d17300ad1c461e790ee8c8f085c38a457380d2087438645718636437a1b7c31926190d461a9853f0a8e36fc45881c4814b151c6ea40338ae60d4a006ccdf1ba243d46e491f71b7a00cc00681551ba60c2c1b783cd009e053c0a88db91b6e019c052841d06a21c2c3828647284e060c6e6857d1b81003666f8dd121ea3724185836f1bae00342a193091b861c448fb87730cda15c430091cb1b89337e1a483df0852336c1d1806099b700ec02c436f86e60dbc1b38d1d1ba243d46e44573aa9e15ca10fc21f2745335e2ea85cd18d614fc2a195f71b952d960aa8dd2800315145b28001001648f2006c54306e208641e6800d06a61c443a8924e801b003410c809f079a013c9a9924e99a34aecb7f4ca18b1616245144c6f888e11346044b21961211045904c639bf6399262dc2eb1ecd2cae4d982c312c12b26bae8b2b05822b225ddcac716ee0b045934baf93e629dc1658ad893e70b1c1618a6493e35d7416382c314cd27864f889e113e60b2c50749f1ad6a27c416089fe97573dd46ab80eb1d9529a6534969095af43145634a7594ea0b2c56b4b6181d603c40798e5496b30acca6e4b3596ae03144684abd817e030c4474a8989425a2a492d3191d5923d647a8ebb077e373a47ac3c30772373235bc0990d6e316a092c09b231501c61178071157a176c2ec822f124a0a340928b6121ea47dc92491f51776337c6688a8919ae14a41e1899e824b08bc2ec8925051a04946508151191223d463e9783082a055466d49258bb208bc14a8125194205440928ca10b8617240a9828091eb2cd4ba24125824a08bc492807111ea005c0e28aeb8b32168a492c92500e208bc57588f5072a5072575c5a1024a01c42e285c3045e157c0e2801711e924960b28b35045e2494ba28aea877b5b7c2ad801f06c50496038822f157a0ef40b2822f22fa0494575c6230bb20a540308b5919b2466c575412582ca188c312815f175649248fa90f516b2334466d84fb18de335c0a681250786134c4754bab8bb20a52492c071045e2af21dec5d9045e0a541de465d80320d721dec071166a170c2e4822f0506249464480e12e8a31f2038c5d9045e0a540388b35045e0ef4676813723b90ef60388b35045e493465080ed16b101c61de8baf005208bc0ef8cdf011e5d6c32e918d00e204740668bab16b12ebe6318baf166a08bc67c4cd18bb2334267cc5d9052a4404676cb5901c605446444cdf8bb20a546374cd1852a334a38bc7250e2e0ec2638c0470689034602280d098c708bc5ddc5d929752ebe1178bbb175d316e1dc973497772cd411785d9297603b48808b58975f)))) (q (q (q (ReplayFast.packedGroup 6 0x19e6316867894e3172c2e98a708a5b140c2b4842f0a593ce624a8331087e5dba787d68f236636e2769c4b125ed3aee2588eba88f317542e695a908f24422765c1c5264e598a75fd1a7280535261178d492d3114b629691109d7705b43ba4723a4f6477c1ef87229cf705c422093d89cf308f48994e6582c21a0a731c4a32245119e1fa934f08ce02e4b074e558932557a729c4a32f150a76160829d023e51aa70fc56b0a06162487f97588a5b52b42964dfb893651ba6fcd1b32d1d1a0615b86809bdb0314b774407880e4e626ebd6011af507de037849d219a07da6eac59f24a5374e15a84a1022657226e8c2b52de50936058824c9b9f115c1f684589b9b113c6e5c43b088e2e3a35ac0690d69372693191e09b8f03645a744659ebe3b840738d6a87770fdc1dd83c108ca44ac8884d3f9a7e19026e2c5e5235d370e30c823d0f09370630a87710f3a513c37b84d105dd36fe3c186210ece1b542974dbd8b1606843b186cd0a5f5e342974dbb8a0216bc9b0858281f3012c02480f89b73113494d4db7a2b64a6a6cdc49329493626249960c9adf10cca014d5788560d5a6a7c2c30c6535260d691d30361351685485869a4f039c0748d26848f0e142948662848b174c12382452bb9232605f80c3119134fe0aa83029a1b3434690899e863f0c7c1ad4d21a65a3434195898e9a3b01149134d0da85a4cb2090c0bf024133e624d945a99bf439c3034cd78a1a31aeb5285389817166ca1a43af85820b2c59f414787aa0eba01ec149007a051a0a5c043007e052a5fac7010b6a14b25d5c2b316cb0764a6e4b4f817e03d4aff935494e30c7c1af48dbae8605f47ba48b194be29c23d6c58d0b1229123d4cc2118991e8e2618a888f03186493a453ba52a14ea107c1d90566083a3bcc7630d9a4e2c297474faec63ca488393b08e9b1664b8d4721845e16aa38bc33128351c4e2da90d08e2355e42f185e10dfe307a387c16724311c2e24d870a8e1b126c46d470b81824a7a064c01d00320322382c0c3017e23da35bd41f0d6e111c2268bf48ddb111c60546bf89524ca235bd41f1852507c2208bfa8d633be474f80e31b011a16b6586851cb203c469f468581d60394698468385724ab2340c22f060119fe2fb8157050109ce1398baa8cfb08d4b674671893603149dc84108cdb163439046578b1a01bc24e940a8b2f07cc35f82508abb163cb9244d787ee58d21aac2b506a90fae0ed937924610f9e13084150f010f2e165823d0763036421d865686df10bc1ab435d80fe050a1abc3f30662126420443559c1a4a921a9c1d90b0d0d4630b95e2861f174c2e5827e8443033485d421da22e08c2105c2b90609073e0ac96be8373107475f419583160dba06dc433087e2d3a052c36524050266015837f0d6d00ce29f92648053155c2ae85d68023036c387830e801b18f42e58580801315341a94001800234740048365002234846e54001801200046e780111b960e241bf83b11ba100260008dcf001200446e583cb1b9a0c6c1e88dd70b320d8a004c0991b76029468e80091b8e05740ca8db6801300046e78033001a029468e8009013236ec0148dbf009a08840ca8db702be1c446e941958022372c6a2867e801300046e780330022372c0148dbf00d6019c0438dcd1b720c6c0ab815902b636dc6e38dd3001210541ad83991ba1029604c8dbb014a019c6dc815719f102960008dcf006600340148dbf039e43c204cc0011b9e00cc00680291b7e06e40a781531a3a36e46e38067044243c2019c099013a00ca006c53f0022372c0008dcf014a34740068dbb032a0e4c1cc8dc91ba2135c0088dcb24ca00046e78dcd11ea0c3438b83e6832b00441b08dca814b14fc0088dcb0002373c0148dbf009a0654052835d25ce0c4c6e6806b263219c20cac029039e36fa052c53f0b2e00446e583911b9200ac33a806b032900460008dcf005236fc02680111b6e05740ab815f02a2371c6dc8dd31b760884033809d014a34741b98710814b0294030418186ce48aa052c0011b9e00446db81571b72019c0148dbf009a05446dd809d02ba371c110815f1ba60d9438840118002373c1e680291b7e01340088dd1030236ec04e80a5083a374c0b0815b1b8e36e411080670e1a460c0738d1d00c20d941cf8dd524263722052c0a50002373c0c08dbb0416371c0b08dd309a60f3404e821d06ca0fac1ab421d830236ec07380611a39029601480a51b7d082e0008dcf030236ec1e6809d005236fc11080a5001106060008dcf079a00a46df81b9029e05540a98d1d1b72374c6e38099083a1e8a008c0011b9e0f340148dbf082e03a46dd81b9029e054c68e8db91b8e02643d14001800234740068dbb043a374400880e91b6d00460008d1d002237540148dbf02ba47dc6e38dbd00b208840c08019041606ea10ec00124923472008c0011a3a1ac438980611baa000468e80291b7e0d941d08397073a37446e58dc90a8e0d5420984170022374a105c53f0a8e438c6e5401182be36da000cdd50022025c6e180010b42375a008c20b005236fc10e8dcb0a8e0de400881cf8442073c6e3421d805236fc1058c6b043a373403583510b2e073c6e3866d1b6e0d6c00e92451b8919b6110825b0f5214fc1b041cf82a605740e743b1a4c237221a8c3950b2d082e1058dd307b2372c1ea8dcd043b) (ReplayFast.packedGroup 6 0x18a4a0185c319e21e5c31e83c122f52ed62cd84c12aba45bc2e68159279d23760b380bf27b9147624d849311b9146e2f183f3047a2ed428e851b0a4a17025dac5e307e649fc301878f0e5a370c28f91108e2f0024380927f0eca16bc2f2871714fd2e965c58bb51aae2e927a5c49906623ce42d785b126ce506a68cce5528b934062958525292d1c36246870c9753111c3854aed885e2a0a190c19b0642066214dd7690535167691795192e410a6e14d8b7f17062b7c2ce800917162e1c1fa8b8915da29fc5cec59b1a312bb62f08503047a34021e3c56913210a6e004829b17522e445d6858909321c04397836f17390a6e4c78589091e2bb400483c7173218843748f4b172e4e4cbb186dd1e52129c1d682bf039a43642df829a9e9700248d643c7931e0cc42cd8589091e00242d183df001a0eb41e3400d8b3600342c081610b9649e26eac59b2e46089c68c9777150d34662fd81011a27058431e4aed95d22bb45728ae106621624a8995609a0f10bc571459d8b3a441c6ea4d018c9e1e34a794cf3a11a42042308f4a998b0acc9584c9783b255dc1a940098c2a00244ca408381064dcc01f853c80135da400443b3856a4eea004c0090a1a166c96f92b2801351e4a298453001202e419e8cf32b1e028e5cc9637176d0026a3c954d2a22185c8d88627067a028c238846f08a6514cace8d0719e60c342cd9763245e34641b090bf07ae340466283b323de0022051d47928a646c4a8894bd2726553419e94790c32185c2cd863d001a114c2e592e708ea32046798d131a325c846808c9707ba42fc18580a3198a00248f98106a36346c4263954ca36355348d89510ab93509cb968020a8f35534a3c9593893e13042e885cb08fe15e4aae5479aa9a5444151c49f0982166c32197212aba0a8ca3c5579a27a5b3415f84a722dd55ce2869720a7c713049f1555f8b3e5c6aaaec4c10c79553e38b94ad06ad553630b898aaa3314541db455d839a1572a89cae3085e2b82a88c6190c3a16e4571953515c1452e8a584e0a1b3185c86c4b5983b20d4c2e98b58aa1b0ae4b3b55018b1251baa7cc19d1b6d45e615c9178a2f7129c8bd53f381864fcaa77c4972b9553ae2239510a9bb0fcc2e054d1893e18a29fbc2b527ed52ee15f9708a94b117c1db546b82ce51aaa49c5db21d9523611a9534a9130aec104546f8c2e5b6a956c23525593ce62c48f388a3b147499d4467891a119aa31c45920754ffe0ed82aca5634ac495b5099932627542b589d89a47348c6d696f12131348e9ff8d231b41516e0ae9454a89753bc12985b90b7e52328b8c58f2c093c5e30f94589e1b14440c585389e0f08dc36691970f0a0674280853894770b8493c4a2fac5e28ec2178a2e9bdb243c48284b512392d8e6f680c522e12d5eb288b63085a2d5a6f8c06500d637c223bc4770641004620e8010956b178c55a43d387a63c1c1ea8f0c87a70f641e98f16820b1a3c082543b85322b72a15c5d7284f0fec1fc8020a83f239447888e71e664a328f0c42f087e26da056c0ad23c1503e27f940b82aa13da9f1c64102a613e29e5c03f03614f2624a9572a773185430c8b2c9d7f113475f52818b124a020e8c185043607428edc51703ae160a7a2cf451af52fa65c48bc7065e2fa244ec09723b6495244dc89b113a230a9d9d55d1891432686290c9296d4ec60af8286a747221c2b48884a717185496e5353806e5dd2831c49d0932235a824d06320923f529a7c0011d2a078c74b534daa1a126c24c88f0a69305740a8830304614d0e0ab8142a67f05640a1532da9de094a994c95112ae4c8e21f894a9c3701a40328e1aa47b48f42d3937894a34c8c5f5858d14a14c8e2c58589144d4c862c593198b1224c298ac2bb11e20aec15988c1121623fc24c9344a62315ac2819758a61b17ec2608640a61323440b8891aa5ef179c256913aa5cb4d0c9fa52bb8b3654c2956c5e522b94a9653b858914d92bbe38d8aeea53f0b0c8d9528f8eae1bdc0b891432ba6136a938c50d0bad497607482ee9cb734cc0758e5aa3670bbc8d991a4a47b48f429b524f818602fc4805247839a3ca291ed295035214f290fc5a72bb9234e46180c51615226e44e889a8007048c001489da43e234c165889ca4574ee49fa5227817e5e1a90fc2c3058222ba90cc16d2d1d485e8639320a427059c83b51dd888e5aea8e9cbe711e63d9c5e551cb91063d9c4d64df99bf24a6a5ddc0c5177546d6a31869c9edb3a647b680e11ded469e13382e6a307179ca535173823e5a3a8b8d34304a9456e286853925be4dfa5ddc16d20ed2ebe5d78bbaa2a3237c5db8f671761137609783c509b910861fb84b50841451e1658632956b17942ef8ab4a2572acc2f88acaa24b30846214e558b123952787c1711e1d448e2f4954c9a470dc469142138122084a885c2b32c590f461e896228ef718543bd50ff89364a3a538c49724e10f362e28a7083030f340c050fb8402451a878c5132ed543be012975a986718ac6194c518c023142875c0652e99439e30a950096534f8c594410f856a043a871c6172925438624d94f8a1bf126c97250d180a24d32866c2b72d8d42a62c5943aa13b162ca444d6181ca3582628c5df18a141e615b96989b9b3734b274feb891a4cfa7c6c4c723613d9e24d95129eb715bca684f47871e0fba333c0910ccd)) (q (ReplayFast.packedGroup 6 0x452206bc0d7176e2e1406b8b991516061424c8b8a830b0024afc40d795be251c1ab80d70d5e257446a818520c6126c5bf4185847a0b2c2f28447030a1b643d883e7171d061673a858916fd035e56f89470bca035c1ab929b0f1e1e3437090c70dae0ebc1e582cb047a4c0c5bc912104be5d840e889f5030a147424b8b92830b06141ee85e500121e04ab38589043e140c6e184191701074694d878f0dc25d840e6878701fe03f411e878d0dae1794165825f26062de41ee84a7218e132c44581d1093e12041f88dbb1b850746004870d1722559c28d81d109761d4c35c488b8d9a5c0c5ca43cb86ae035c4a38adf075e4a6c3c786cd2e062b821d7d29b0f1e237c45982cb16f2163cb7388d70012222c61a956681af0d5c06b83cb113e09941d788c511aa59440048a1116fe162483188e294230024217849b1a6a238a46aca551729231600488d711be231446a8c350b12238e3b890dd0f62089c8d094b6913f035c132874a8797035c5768a8081af0d5c1e582650bca0ebc44f929b0f1a1b5c471823d04c25934a62816701ae235a471cacd298e22ca44fc8e328d62cfa1e5c265151a2a1c52c889f1502177c24d8a7f0f010d5e1ab83cb13c7263421f898687970d5c4f18adf07964a6c3c690c7131a451c4c449f59762451c5d043cb87960d5c4f18adf0bca2ba45738a8313ea0afc50849f5a3be27d2541cae715c205948cf84b115c5278e1ab83cb04ca00245468a8715025a24542929b09261e3c59882bf2ace278c8ef81650bbe2a14540919f09622a0a598c2651b8e2a321abc3cb128e2b7c4ae82cb131e0d5c2148e53094e261c4c2858909321e721abc98725361e3c396898906ae261256fc265132928469348ae28e9710ec5d343cb9baa09941d78b8d15be28441e58b3724d22cca1e5c3cb172649a45c743cb823a035c21f898c81af08f42f290c5260643246fc91210f1e0f740708f0f0796035c37091a90e965aca508cadf1baa2e345cd8bb9166259442f286070f1e1cb45084bb9894637349818df9094e059427cc4fb1b9e13e25cdc5e51c762e5256fcdd515d22b845cd858915bd2e6e68385e5001249d424c8ade971b09945dc8b9b1cca16245c64e65974e00249b28b8c9c77111c9f94dd5950e375453fc58914fd37565408a8300124d9453f4dc7950a49a45414d5781b25c5a66fc0d9096a3caa5d4d7490ac52e960bd820a95df07346dd4a6b818a457238dce651ca51c36386871b11ad1abe35788d68e37126c2488b90875f1c6c535871b075e2b3238dcaef05821c6c5464b87a4f245bc2e7815b05512e162c48b8a967b17ec51d4b3b8b36040239fc73f08d52ce615f92228b3b0afc9cf432186421672597c169086a371a093c729024e4e7250cc4c50c81285e0d0892e93eb2964a9c89f48537055cba3401181420042132c29b04ca0b5c50b85f324f1285e14d826505ae1b74a7a95ab05ae0a442fd8243260a4e1499893b091b313149c24717a3be43b4390470b87e61c2a32ad3b50caa35ba357c8e1085e2362132c9872ed20992296c59b250e07642e985cb220a056c31e426584ca514c14d95bf0a5a28641f98a170e2e0ad41598b8b11aa1abc6ab4a19970216241988ba4942f56fca29829b00120fcc38b8b8b170a50bca0186af0f1e1e342cd81d92abe1cb4943959b1712459428095448e2f56fca29800929d114b613295bf28a60a6c0048bb717622e845c383f3142e50bc15a858d14320764acd9721150e14048ac426584ca0a6c59c852d0bb25adc4628b33093600245d4953684cb1c5c14d852d165e26145d485f3066228ec062849b0be60024132842925b11c5e14d852d0e2e21da597c29b0a5a1c5c9fd871711be059c5d08b8709364d2ca9a8735046608d43518a872f3e04a4170949114311c5e251953a8a5b0a6c38b8b39167a2cbc462849b0a592cbe59e8cdf223e14b65978ba906622ccc29686ff1675355e00487710e021e3c88d872f2a652ea63578bb5143707642ce471797520a6c66f87171436355c5d680c307ea00245c580a32ead355e38b955899bf128c7c64ba994362ea42c48b8b11aa37ec5c04ba9986a00243d087010d421ccc3c88ba9014623840608167081e04a41f883f501fa4f3c5d64ba9986a00242238cdf24ea0cc42d88ba911a9286e5db8a1b2ab12e8e26094bc9707515ca1b4a1b89322e1a38bc48d09322e0a14dd76905350f06399977885370a6c1e08b9517322dfc2c48009176a2e3cadf942f17250f066ab8c3507820cf414d8c0b1baa514c22990812dd21abc04087171716028c50d88e100de38ea38bc0090e2e1c042b4872f0dfe2e8a840c009176e2e1c5d88ba12dd228642c696a69bab130416e916e9aaf0a6c1e08bb38572128431485c305ba49e2508ca11165d0f064ae83c12102454461a94531baa2e942c48b8b170a3d9c46a4ba580121c0499d872f0b6249d45d246af8b161aba5d1cb891766355c5d1516594fe2a146ab8a82a11b166c8b7863d0b9a05642405081976a0a6a50bcbb717424fec8b24a15866214b2508c36f16650f0614d84a1067a25745da95bf28a6114c1e08dd519e218a415d8a110b160024380933b25b21d940d084029423002450d8a11142e5bec50a4dd5a8a656fc00480a30662585c5c082371a0250ba1e0c59b176e2e1c59c8bb1174237542c68a190576) (ReplayFast.packedGroup 6 0x268222dc45b0a6e011ca438ecb050d116e2e9845a89ff0afc17a91a116f113b66c18ea101da3dd226bc67700c614f213fc1c504fd116e9938286867f0a540be82031ee90b962548c4a85074f5c0a9868084f33b2c141427789625b32065c56d1399017eb32899480231804025807726fa4fa45cf845b04ee011c28585fd04b20c2419f8317221e017c18980cb276e4fbc985858f04d209e446d9045209e360c7508efb24b20de40084277a6fa4fa402385fd067e0c5c18993b7261609dc13486812be106662fd82e5143105de21f8bf882031624b86404b82022cf4025819909da15c426b88d9094605dc4e983c707da13fc27d89ad0852129c4dc925907e6150c39e48d992fa15c41e3888302ce2b9c46c44ed809615c41e384d703322a1c0bb84a30ad20fb427f89af0852238c2764a878ad225fc30093a302ce236421d84ec91b3177c8e488c5844e483a26bc101167a012c46289cb0ae2040412188d92c4e0ad44dc92691ade135c15f93f7138523660258571118a272c0cc897d1106125c0b689cb11b23afc4dc48c5809615c430a88c515c5040602581990202163c5438adf078e0fb457485df12d225f4161863115c21eda574c56912d625fc1618b79088e26ba570c6fd15012a1e080804b150e2b7e2cd8570950f2a1c4e581010b1e12ec4dc4a878bbe18540cc81010b1e012c2b4896b12fe0b0c31890c7150e23143cf410180960f1ca8d85a3009604041728571057e066456f85692c3e2a1c4628dc112fd2b7e4e592691371040602583df033204042b886ed15be272c4cf8db9092a1e5c3ad84e102e225f256fc5692c3e25ac787897e91b323642d489ca91b3587c25884ec835f007c00c81ae918b15a42c489a083330664a8a810b009623140cc88d90ae2177c30a9515078e546c2c783ed0e4203f412182b1022e38340bc84fd15be155c214899f137247043d69274918b23142c7804b0332090c1588e0d270a2b82541c5a113f7053c18248c58b460664a8a810b009650d4541819907be15c42ef96e72a2a045c56f89cb089a5324ae541fd893a2f120ccc19900962ba446c858f078e0fb43908571118a4e1c73184a703f923162b885df15be267c46289fb15cf111c4d649fb893a177c30a929b24ea1e3c2c686cd14625b544fd4adf8ad22b7c4d7844715cd15c62b889d695d30664025951b078d2b9e30085692746268424e94668333012c0cc858f0b362b82571c5692c3e13b4b5389a095c32b84b0f8571097613b2570c9d7137212ec4e54adf8ad2162c49e4acda76630e20ccc2d903312a1e2b4961f092a2682541d5710ad24f244d045718ad2276a276c569137506662b896e7021a2a0c2e885c5033104360ba82b90942043427645718ae216920ccc5cb0a2a06641db8584950716042c1874f876e007c0ee457180962b34b73943505f60bfc2b89321150e0204066939b00022a0c2ef8ae115be055c3a74ae18b86172c31485810e9e11d42524adf850e17542e485d30332160a2b8c04b2a1e1bb42b8944f0c3216b42dc96cf118515c6a8786ed289e15c2376c6ed0ad231ba566c5a500965b9c543827d061e5a0c0ab815f269216042c186272eaa0772543c1c52662145c2c1474f8096180406684570d6e37cc9d188c4878f3d6c1e38f5b131d066e0cd858489db4e0475b404b89da012ca8a85fd022e1d3a276c04b0bfa3ca42cc84ed2dce434a541c92314a601bc5f6467985724eaa2d4c4b1137115c64d989d101864a622afc493093226722abcf33132e12741f8c48f11ed0e5e15b8d4886b31664b7343458c02116a18cc5fd01ba0a0213dc92d04ad09ceb7187b08383269c21989aa8097012c2538adf150617f430081c10d6e115c13d85d304f209a413b81550632592c1348f7504f23bec1ac948704e6038401b8ea086331b7418c855f0b1e168492c968113050c661cb827284f7180402585fd02c22a1a0fec42924b107062fe84ec809715c49c98acd15be180422b86b7150617f429f829519b2181c3c687990e6e1bf4794859909da16a482f81c10baa090c13c827703323bec81781fd009608947168065205e416c82a83cf0b52417cb4682270cf2260c04e82f2838333642fe81c1077a0e8ca738319068907062fe8cd90aae175c1f881c10abe0d241ac8ae104f6054c77d8f7501c23a8405593532cf20eaa2abc5572c9515c69c98acd15be180422b86b70bfa0a54303878d0e6e144c2cc976309da1d3c2af857115c6175413b8a892d1a236a571c5fd0abe0d2466c85d707e22b8413d815304e52b869c98acd0bfa0a04b4680d5084a26fa56fc59915bd2b362ef8acc95bf546c5414acd8bc626fa546c15b09092a2e77c80e71b012a1e14a815f0501083610493cb04192a0e3008dcd08b22a0a542c07104612a0e19e8601052a343481d4a8185da29fe11385aa94b3177c24584ad2b95295624c95589423126caac49f58876113461548e387e6030c2f194030f1e1cb42068529290907de2c681f691bf127c9f148c591f638ec45f48b389361234488489fa32e4c1c8df488b896a0fdc217848d22be500a3c3c157050d1e0617093f68e1b10cc4dc46b98c2a459a28ed42f1371146e0538df2897712c42199258883305b41e5c4b11d7d0ebe934890686af0accb70425fa96e54acb22421f846a56820e8c2272c89061624683f52c32))) (q (q (ReplayFast.packedGroup 6 0x2ea4794408f899e19d40478e2a9aeb35d42a28547209535d67e585431fad35b66d18d6d0a8635d225dc93f127224d425d89409b2b4224841838b1b29368e2a28da29a4740c477e825b1fa523e647c8d229b83252c06c89a69b73126c24689128d171a2c07d4d9d89424b1a46fc5fb11bd2bce57984a915ed223e447849d143d361e6c38b549b1f2f442178bc49b0f10bc5af4d838bf655726a4c5e3086649fa6a1d6b922e6452269ac499152d1cf6b23873c94c729745318a651856296a683d5531549325e556944c98b718145fac78f0f221d8c5fa4a6b846a29aa520ca37085e29021f8c61f07e131460ce94fe989730e4248891691ab113c46a4c35865e10321aec157235605441ae410981be02c40844b9f973e059ca668b6e8677127c19d4c2b887e3d2a151d59305450f1e1e39098982f178c89544218bd21082389c5ad0e2513062e784c097fb0acc64b4bb980ce37c25dbc13b01990f9e2f483e6800f013c003467f851219fa5d8c04d2db92e9e30a933c85e3125c17843bb891e0eea336c49d0cd91c4e30d87128cfb179433e46478136191a5d0c49d2f3d088e1119444973f23340b88916862f0c5c21f950897370cacaeb9417183913062ea84c1279d1d2e3a5843708862ff25cac48b092e24425c9c2cb1cf12e469fa92d324023faa471cbed093a248a46cc8e3093a2362556d323155a2a8a1f8cf3307e212742488bc087e3187479983f1283d2e3e21d8aae971b178c2f28aae959b53245664b8588ae236a564d1972a4e2992556c42f155927c64f88ac8966344d45e2848f180107f659881fc970325a42b4896a96ff589cb144b63888e304a5acc447182d07f60fe88fa96a725f42b4897e967f305c21f8c4a86030a44180405f80be125c24e8a94966f2cdc480849911e52cde24d849d17952ccea85849b0932231a598c49b093223b219dc17906752bb6163926880bf228424a88a88097017c24d804a95d32d2424e88cc95c708d4062833126592b8624e957495bf126c0629550950f0cac5f44a198f3e431ca2482c709a247aa260c4c102b219024f1c3751b0d23e6793907b1b1e0df46ce48e39222123c47648d989222f6a3d7c2c713291dd606680008e7b2a842478a8e8e2f16dc20443c1adaa03141e086d28cb3179411a80c3088e4d7226ac17523bd133626684d50ee900165ce80048abf00fc021814c8a373fec62d8fee8a23479c9424371892a196489143198946445a13cd42708fd017e4cb849d10f5012e24c88788023007c00e801900210016025800500be0dc491e801d06320d8c00a920f07da1c8412285db0c02016414a83a52846033406e928304f21cf4b6143198096001402f837107da1c8491e82450bb618049f491f701ba0a5418c8153284608821b8c00500be483c1b882308a1f0fb457543718096001402f83ed02f24a0c9c19169076e127c19d433fa47613ea19dc4c309f5032e1bc83711a6d017e0258077000a0cec065805f2b7a143c2ef833f0b5623640ce82050a360c94963849f0a21146e918804a867f001419d8601009601dc065805f2b7a146c2d385db250606a433b9231221e5b64b508b5922b6524ca06833f0abd144619f85108abf0a54276433f867e372a28dc04b0bb60adc141844709fe1c5a065c04b26fa142c06583130b324fba19dc04b0676012c28680ca8a1f350c2b68345af4a221219fc56d086e26ea19dc01f003206ac287422b887e573a048c1570a3500469bc92950a6d001646c833f023a0d14300804b0022091412c81c124620cec22b88e3052a157c0ef85a7288659ac0e2931d239e3f448078e2d042a0244333822b000a1ebc363455fa4620c9428692632706157c88095b921d1238e91885db057218a425082d921d205d48ef938291b70d8cb25455f98a2070422d86070f1e1cb4366819d239a160c2c788db0abe5a1246dc1c108b6236cb9484bb1355236e4d3855fa972102222dc45b092612544cb445b8abe26aa19fc8d923ae116c19f4655845e0adc26bc15d02a20c1222dc1570c02115c0e080cd02a237cc43e88810caa21ea19fc3450c02115c19f88d900960044066824508b608bc15b923d264e0b641828287029e5b0a22dc3450c02115c19f88d9033a012c0088c510382543c8b4845b0b9614dc192833b239a160c2c784d7134e26ac25d89b2867f0704300833e91b34a0c025445b85b2116a0e0d1e103811cf60fc90b1022a43a226bc6070f1e1b34a5c84d68d03186458545118a22135a2fecbff136514462df83f507e62d8c48144d7a2c610221a2c04b00224df42fe93e923ee142c12285db0c020d1426b829526165dcc22b8195015602cc34244d7a6fa0cec9f4824505b205d48ef82850356498c8808f0d26865e021a2c04b27d247dc30080cd068a0a540be84570d6e13b21a2c04b00220d649be833b27d2473479440db81b62d742178b52862f538447c427f82ce233a13bc58d25b1032e29b92290a710046008804b00ee017c13f80cb0bbe181c18b879712e21d6c43b898904ee2632065c9e30892032a18bc5df0ada032c34089bb110a12c4a77427f868a012c26b860100ee176c18b945304fe03342888d3904ea09ac938451185fe5a1a13fc2830a22571caf785112b8e012c00885390ba6172c13f45118096004429b85d30b96144413fc2d904fd1a062b680cb07c6) (ReplayFast.packedGroup 6 0x11645f6800513b7304c24c89c598262d8c88b471b82f6466a22cc10d000a4a0c38d410da506043426789c512b2116428789bf0daa27443cc8d6e938b27144ed932108b60704a2749c593b63c3463789c52c4e513a4edc50f099d2716ac194d9157d1de67868615234a1e3c38d958d126224cc24c87708e37267c4d684991fd51c5e92381f48d070cc429a410da506043434185710dda185494d878f08b63c343b84683821a56ec94186831a0e433c5bf87172b0610fc4d9958d12651c5e29a92ff167e46943c7958d0ef21014519430185720c02341c10d2b764a0c301878f0d9a393422d8feb08b32504a9489d687e34284491433b97523662086c10d2b764a0c300833b05220fc40bd84a30d0611641e383ed08cf058427d44598d060afc38d8429094605ec15c92830c061e3c38b8459094e0fb49c344598e821cb49fc89b308ce31046de8a4887e31804941810d0522271419d804b07da11642b885a30b1e276c21483f1289e149457349db82f2503c27e862702c22f8222cd283021a012c4ed845897c305e418149db8c020a44941912b28c22d8c5ac9611019a3e8497f8e810ed6101436a890126ae2aa222ccf0d08b2276c4eb44599e1a517a19dc60125060a4419d8458938b0f1c38bcd0d207d0fc64e28570821b0c9494183f1021a1c5c2b886ed13891c5e0e08c48821b4a0c19283f1021a56ec5f0950f1f1a1c5ca27857087e34a0c8fd833d064a18047ba9679210e0fc468c8bf4a10f492c9284d1987da0c942b8921b2c9610a44e2c9c525352fd65fa8d192112421c3c791a513b542265188ca10b161624b948a209a3334646c78b6314621634b948a3c97eb56ec3018bf50f1e421c68c4f75a5060cf419dc3ed06752dfe5bf9088938b1e3c3968f750ad22714a0b89ae9a3307f468c512b888e28c249ec1a112794226a3089d69a0f28c4302843f0f1e560c6f886cd2a4e341a843c7630a6a5184b084d19a8c22b1c62089232112304a624d55b2b76180c3c787630d9a1cb45fa8c4927ce4b3c553952914653126843931697eb180c3c7872d1462505c6e5858b1a311c5e38b860297c356ec37690cf2a1e2fd4518912b087e37c45f04bf597ea10fca3089b297eb560c29a946118911c5e3c7871728c22fd4609512b8b1228c42c68a4b1ece22526cec2bb1b3909e6b508278a24b0afc11394128f0f090c3c382a897c7163cb824bd397a610cc5f151218a1a43a42c347178e5a1c5a020c0410a79447e1f996eca22f030c84c510582be09f269fc2db0bf634fa52dca6d14b652bc54e50c989424ff2859c0c3160142860629099a7125284301508987ea4222535c5e514d5422606296192e05421e2db8409180d0106bcb8041041d420e24e83c8a10324cc2c68996a0f716b4a1c47178e2e1dc2831c49d2a3d417699895daa0b70fcc43e5045965625d2807c8f30b1a22627fdc5890b1627924f6c9ed0b1a2a5a786d3211e193fae2ef8615234a46bc3c78f0d2ace4c62787c43522c128565e4806f1469276e4ed89b3134a28544df4beb844e2faa786c93b0b1a267a573cae71b96496425a8f0d1479116622c8dcd1e1d3f662cc951c9f1b328451897291e1a4c8451e493f910e268c037893e9eeb26b4a0b89c29c9b39344a94f5b92fa25cc4bd8c2b12e93ce64b089671e72257a7aacbe529fa2f227a5c883110221ec61588789e8b07341d690b09e5728d451f842b149939364a58951129239344aa4f27839a39b2786c58b0b1a2f420e3cf0d038d34665118d191459312e48d88ff0856242a5cacb9518953c3e1e3905c981b30341988be49dfb13149c94efba2624db277bd565081d39e62e68e78814729bc0514ecd95b22c7c0b688be9d9728d45e4806f11fd3ade9df90a08e9f0034190874f0b965c82623cc4718213aae2c195190b092bce5798af49c3f038c0004d3b893a387a650cca11a7539e60ac8161090139962c5888c9cc716bca6d4e4d8ad230aa190c59b064129d6300856f14e938b611e82c1224137e60b3812894eb546c06b48b18b1218821b4c8b106d229d26f8c5890b1628926eac1712295371e6e393089a772fb42c68a529a5334a469d4c438c2a185c6214dcb8f5a2f6a6dcc5890b162802385c4310e1503a66dc80f301d235026dccd5901d63b32607d799054d2dd62c688ec816f045405b4a8794de303c2b68a8696472c8c16582c7159d2c8e52d82c314d92b0ea13848094bf044c25083f9076a12122a1c5450a863f62201c78325b24cec3b3840291632c8c5ba82c11585112e22588b10596297c5694c0f8ada15bc6074c078c2a185c6034beba342459a518ca310b12162c50f4a6f9b962fac6084a31946216345e24a5d9b72301424888fe89c7138c53782c3058e2972461c8c315fa01bc4ff4beb86560cbc5f54dcb865a0cbc5e44dc782d2059c5b94db198c6226a6d4cbd715220b1c5a14da7a3863102610d5bb0c0d1ea661087a9224a12a461b4da39e8a3bda6cccc0906562f826c9c32d065e287a5d4c32d065e2f0a492cef9205a096c7e7477f88c2369a1c3c77f23c60dee1bd8ba9071a0e041c38d928007408c7aa900720ea3b140018e4c871323d44928eaa86f72ea41c4838306f636b21c4cd990712421a1a1c01d0685365699f83049a4f37846938e04975336545d4837d06fe36c25d4cda9070a42ca267c5992ec6)) (q (ReplayFast.packedGroup 6 0x187c2c688f3138a136422c8a71171a18041e081d1053a2e945b1429d8c02181c3c786cd0dc22e94593829d29a507461e08b8d13e6074446a83ed2a362a042c7973283a3181c5bc87990b1e169437e81d088b3271494180bb0c3e29941f884590e52130484c4459971a18143cc86fd0f1e1b841e0845905825c44177811f25590fc66098b6307e129964e28a6514e30acc3a74a65a50602ec5c686050f321bf43c686d70f1e1b844e2861f13e60bbc9fc82ed02ca05ac25383c108b253fcb7586272376482473643c18782299226cd2830176187c26c49c581764a0c44a8a311bf628f2479c10d250602ec4668b5f1e724a9246fc2431fd5231e5528f67157d1d3ea10872900e25342394d0992f2e174c00c8d068b3f4a0c05d81fd0b3e2fd462481991389167e94180bb03fa1d3a26cd55911f5101e198840e84571bdc37c907b0ee1049e30f85e30866194c8a795ca8177049c57780bb080e474c2fd8a3b024e543c57780bb000a421c20381272a1e2bbc05d8005021a13648e985fb0b3618f4253822b16822f0c0b68ebf177d08ae11590a089b3162ca878005118e23ac47988b511ca10fc2fd82370b3649e430494970c7a0afc3c78797033e129ca0986e10eb6136490e9222880f049ca878aef017600140869283234a51843cc858b0dfa40fc8d287990dfa1e3c37086cd17d6314c6a18af11ece2bda093caef017600140868b9716665dc44478bf514e22cdc203849109362f04578930d11be0afc2148126880f187c00288b511ca3ccc6c188df0b3e10a447784070e512fd6121909894e346943cc86fd0f1e1b843668a710936350c5784a71a34a1e3486385df0c3a22d44728237237229c4200864e972f2bbc05d8005250636645fa8243213242245cb97711da6031450f5099841e49f4bcd9420a1132cf46504bf5800a2fd4843c5af210e3b4c0628af10c3246bc2f18bbea10f22d447286191da61014a264bf583322fd26cccaef01760014086928328c246943cc86fd1b3240fe12189731e1a3fae93e9155284114ae06282570a564ae27c6c2270ca536665778d9898a72d04a598ace97d746943cc86fd0f1e1b3446388b5237e5a3ca57919701364622577c04b0b1202ec00285af066202ec0028ed315db02fc43d4a71a95e0b0c5774a6b839a59fa05dc10d017625cc4a48a6b0ad215bc4d089850dfe143c4cc89a515da2672535c0bb14d51e76a7f895e8177162405d85690ade0ca4538879d0dfe27347b389ae8f3b04342c480bb0ad215bc1948a7125061f9c025824f0bca08d43ce96fd13a10ca644286ff065129c6941810d0b1202ec2b787e70ad219460258601174a194412747e796a625c428789770dfe25ecb53861513051e76873816d0fce1fa43ce46518ca2185432646518ae2143c4ca464d8bca1dc437b82c717d65912194c88510ee2224287861511025a9c43e424f92b2251c4aa850f0c2a2544b53894c8177012c2c4864d1a96067c0d19771021a180414685af1da60cc4194824f10f6252c2f28dc50c0a185c30c8c530f1a1b5cb9f80bb12c226ac4d48933093e4a4a326c10d128a043443a8ae312e902ee2f286050f321bf43c786cd0d3602eca3f9273227a004c32682c50d921a4c083865114e13dd62198ab09e972a5453688a102da0f2c5484c5b91420314547479d8c2a439c16390dd02d65e743ce821907ba4e822d7cc5b0b5e16b499a4ae3893a162457141b7836e46025cbd77111192dd61968b96912b2dd444a474fa2561d3c84c8a309e7310ec33e488f911e126424d888c9da74fc42d685b922b92e0e0618b829433185450c4e63891a58ca39fc4910e7d393630f959884ff0ba413f4b5786ca2d5a71dc5e91da5364e08e87049753364c9cc474f957a162c9cd4197832e0a1a086c10d05bb5c8c2cd822f05ba18fc8b785cf0b86056c26391090e9d2e962cd86ff2a360f1a5c0c1d9221650f2535c879132e29ac4a449db80de073485444ff846a08dc4a143c191562a941e08aae88b322fc5828b0f085e4282086d283021a11644ed8be109fe11645d49283021a2f844ed950f25062e942b480052dce163c2cc8b8097534a0c086845917c2276c5d484ff800a1804141822f2dce0c042cc86ed09fd2ea694189db2396272a4edc459021a4a0c300896f8ef25b9c2cc83c688b311644ed896f16ff26944d98c2b13a125be086860112de05ec11791df05b22dfa4b7c45917522cdc4b7888913660f044df4bf5966e16244798afd17960f045eb49db88b24a0c4ed8bec89ab46843cd41878932061a22cc10d17ea1164726822f234a1e3486386011c761354aad96f9132e10fc573899a89ab4f5435b845719b20a4416c84d49c7704345fa84591c9a2ea42ef89ab1c763ce2726cba9250634662ef89691c7626b2683c3b706a52fd65fa810d2506180414182912f12312468c91a50f1e1b342ef89971e725b547a54bf5821a2fd46838d998bbe265c71d895e9a0f341c68cc58900965182683c10d17ea4a0c624c1fd273646e445f94eb16092fd63008bf52f120a425fac17927ad2f861ac8570975304345d2c22f28412e065c089a112aa1624bbf4b7f852245e2573d7652a5a296222cc22f08b20b645d24779845e483a22cc17b0c025a52086c10d08b21de40029771128129263898e63235d1de6086800525061de222cd283021a) (ReplayFast.packedGroup 6 0x48cc06f42299a722d841148d6101de34f2114cb61045234b2540c431086a26aa074c0e91ef529de8f2941494eb3a546bb80e31dd929c67bf83791ab503c6b3d8e5b01e203946a04343802a0d0a532d3a7076d19fe33f897c94b7254406c89b6949716341b84a3d9cfa357c0718ece8c2317dc30842db85b644149c24a3b9f960f647e949ff800a1e6a4f9ce9f1d360d9c74e49c5923623fc49391991215087e256821e913312b48a093f49123224c44884b5113125be30b84a90ee2584a48cd227019a4d3a484c325246123ce2f185e1184d23ae30a86171845239e30a86171881238e88e812e91b34714a3e92d0918f28d40628896917f0684b0548a18c2a18644ff4895a5fa44fc78747e7856e34fa33fc975065e25c22dac24305a619fca8a442d885a16d23d1c33d11f11a0630a86808ec318548bf427384e6448a394c24324f916d61f985ed0b81100e20185b50b6e4d9c299465197e20cc460c464d8a322fa41988b748c7b090c170927c8b3f163c9294501893621f226cc1d705b9116626783c68833166493243f18ade5dc216ec4a1022257220d8c1b10c02146416e896f07610b760d8805f0a320ec416e96e70b1e16640ba91df057e1bb45bc8be08797007ca3d429d853a043a0d8c51903620c06b7483968363146402f83b1045e18040868301057e0f2c0d8858f0f362dfa0d8c2b9045e476c0d880790086054c6ca43cba8660ae4251817b2846157c2e39257003e075c6a287a3076d0ec628c8397835a0432194d06b0a9a3f72151d77b2e9243c214ec1db2a79097ebb28be326f5017e28c805e843f12c448141fda5fe485c3b041d182a64f5a02fc0bb033a074410f81fd04be15a402f95270d96536411a85e5053a1bfc15196fd168e2f9c16383e7179d0a8e475843311cd0a7605d819d17a6536202fc05f15323d2c37f8a9c84bf02ec0ce978f04bd087e0e8821f0ad202ec15189a0843f087c14e42a38b325b9c0d6421f8bca087c05d429d83fa074412fca9511423d9c54741fd83a202ec0fe829d033a2524a9386cb0d9a431c37b81ad129215bc2b48601174a097c2cc874d14e9097e5a58b8917de0fb412f429d83fa074405d856f0ad206b4b7387790b322e220fec1d1053a02ec0ce978f017606746a58ffb03fa2a647948efd0e9a073452d41fd817606740fe429d81760a747949763035a43ec15b8397003205e41db91df093e534426181592a2d0a760e880bb033a5e3c05d819d153207f6a79878f18b6159a0e8c0bb033a07440fe829d093a017c18b94d8853b0a7405d8589033a16cc37f89f50b664e2c556429d8176067414e858922ea2b842d98d4b05460ca4a9386cd0dee2cfcb91822705e605b4b0f43299eea2b02151c9190866242214ec58922ea2b8430a938b15825a9c55841fd817606740e885891a9615bc8ba865083a307442b7858903fa1f9a127c59b2a3507f616e81fd03a215bc2b4849d0b1202ec0ce81ad049e4e2c5f0428fad420d4a0fec1d10ade162405d819d22ea0ca20e8c0bb024f0674bc940bb81764a0c0fe81d1024e4a0c05d800511da2f146c790a083a3049c94180bb11da2a5c79c8bd0824f4a0c08680bb03a255c41478005024e0a74a30822b0546178c30287970eb646bc30c83b1079637ec28043cb8bf628ec45f43b1a50602ec0e881272ae20a3c002946107e10a8e94180bb024e04340e89571051e0a7400289070456309489e82bf28c22cec618429d800a2d7c5b784331a92517c30c8b77167a2b62147c29d2506043405d81d12ae2049c30082a3051e05f45cf8ca285474a34b538c08853b4a0c05d8b8d03a230944839701155d074605d928303fa4a0c05d81d1024e0a7400280bf1da50a760029461120e248c2f191af0c2e18644888ba3117d074614e928301760744151849d024e3ce45c68601158e2ed455c8617174a46ba151d2830176049c6188aaf046a2ed460e8617224e2fda0e8c29d093a4a0c05d81d1024e513c30a864d171d0a7694180bb03a222ac483829d11b20a8c5da88e2854708d416383b0853b02ec94188ab046a241c5c68127053a248c20c88bf05460f2c49142a381764a0c6e286170546244220cc2350c320b043b8946523d61b640708260853b1854a2782c707ce1e7a0e8c29d000a043494180bb119a2ba40e843cb8c022e9214ed283021a02ec5af88cd1e7229da0e8cb551b0e4282093c1d10b1a02ec086928308b2049c14e83cb0486001405d92832112508493e8c6f22490f2e505852d16ed0a76941810d01760014121829d234a1e6437e8feb0c3e02ec94188951496106451e429d96be282c5b7927d086612c49804127a50602ec0e88459021a187c00284d9053a049c1e585e31bf618143cb87990eb61bf4280c3f118de55e460443cb81764a0c6128f6717ed049e0028917120e248c2fd859b24f218f415f84a7024d0a768d2878d218e140414e8ecd163e0f2c5874501922e241c6a788be89b323345af8b6f15b2178c11b96fc89830eb40e6858688b30744002859e87cf431c36b83e6878310ccabc429d8f1e1e6436686e10dfa350a0e8d283017623cc5c6858d138a074463786070f1e1e343cb8799218e1d6c37e829d2e7a231c5fb8c092b0a55e4609429d98de2e3430d89171156241c47d9585046a0fcc49187850b3614b428088bf1e4e160a0e8d2830176))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7de39686cd1bfe126c29541ab856206420cbc19d250506562ed82b927765aa20c8c24320ba1e1a0c7c2bf0e5103c61e58d0681d30014ac640b78a265d8c901948a811f0afc7c6820c800752ac1db80030b5652ac2ed808f02b611f423a80f1016e4df4285804714f645ac2cc96ad1e52158ca7b83ea816f03c4103819d011e11d423e80b70836056c11380030bb64c9c074872127aa4e5491b843d1b92168ca8781570b1e15e413e85370bae0c948fb85ff21e610a40c781f70441063ea87924f035600020c6c9fd0b1a2bea074c0f1011e11d4074417f851617dc14a41638c2a493c63f40f1800614e42bc85a2815b172c2e981972d81023e28685390a1a14dca5580b70006106c2ed817f008e189c2d1820501e215f424080d125be0fec04781910461023e2d1858f040a189c04785cd040e06741928231043a48dc91d80ad0c1e318c0c68163115222f4165891c82c7543c751816311a6403c87c418d862e312a0b1c18d0596229413988a2811f17542e68195040e43ac118821d246e48ec056860f02c6399c06a89c5062e0d94047839f205d05fea5580b70006176c29b862908e62bac96f818f032205fc00194ab008e02dc109408f9af640c47f88fc71c4e40b410d8025079e023a109d1f70e42081c1b285db0a32236c22b8601042635ec7138663206508866e48da28427182cacf419195d6454c5c2417f82fe063c96f85db0c52000ca558aeb08e64eec05b950f01e2163c29b8047064a106c0c841ab8426230c30c89a504ee25020c8c721264e56dc103819d044e06ac9318dc9032217fc46d91f701be10a430581f7249e0004a2c8213920228dc0378bca83ef07dc000822104261ac41e2824d115201bc4f5424d8c2a0dc4b058a9e8443348c11a82cb04aa1b4c3998411160612c457f41f78c2a2af40fb82cb017e22d445e8a4b117107de30a82130b1a08841b881f7114908860618aa284272a4454a8273151d063ea5592df0bb64eec05b80f10a6e011cadb8207083608c490f818f01ba054405391f7051636c4b3e418f82fa058a0c6c8b9116e09cc45e417f8006168a078c47708de4a0c001841b0bb6168c0aa92c70af2081429b857d1e524c9c0af80f127aa48dc13e843d0bae17fc87990f5044103c6237928301d34b1c102823081a356d415740b78006168c2bc853721d216ac29c84c30bb65344102849f067e08c2001c50d2462000c1f68308800748c4941804721d203a423d817f01e2063c001972b05ba1df42e6824501ba02da001c0f1246243a423d928301d205fc0c785cd07360e741ef841b00360634b92858f1512543c06882130006053c1144003a50648c423d801b21d203a40bf80f1031e17340c68a8901a25c942d0858f034e17dc1cd841b0d6e12ec001934f000a489a109c5f704ea055c0a88c630499063e9189283008e176c2868245073618342eb942b07f611f40c5818d034e1a94b9285a102a2440435b8143000637cc0028919112d03c6918831501e2084c9189283008e14340c7464babd61202126c88711122204ad3887c831f0934ada818e849b176caf585d6831f063c126421388f648c41cd80f10c1a0e74109462fa63a1692109d28304260a4434242138a1a176c055910082ff011c92591d7034e0b7208acfdb1b1641a483990750c964052078c47b0a1a48c41cd839d071e4a0c023819d21d203a420d85190b9a45aca088115003605fc0c681a72e4a01fc2d08a8901a203c40a78157045103c62e68a8909025c3c31384e302c617fc300836502fa0ba40788213150218bc4a682cb12c5084e078800314e229d42bb82170ede1d748c286c703a608b41098299012e347a317c9bf136610ac4e844e381aa05441828a771cce21d4444918f10e104561c794110b9a0e6c1ce8365008e43a4b9582dd24be0454240970f0c5e05442ff860109c61684b5544e3814e189c1828acd09c6112c44d843101212b365668f7d1ab2198c6fe462f8efa5b0a23dd2310a1a0c2215ed1df052903a691890e908f64a0c023819d28620c942868477094e106c2ed851902aa057c26183ef073a0e6c58785a50b1e16642be92c7264a0af4317860d0b9e0abc5948b27057203a422584e308560da2594c60106ca3e4c6938b2702860ae405c8b290cc6362a594c4e306d2124ca2c4b27819a08a2317c5ff03225cac0558228857b4b1c2ed82452ad6175c2ee85f7164e0af41058dc904510af6ab5819d057a050c05c8b291f263dec0028ff72ce218bc979965496532cdc7fb8b2104ae43e436590c716522fc42c68a56964f176c12285d70bee477c35b8b26966f0014a3489f4964f3e4c7bd8005163f26044b682c313b92c3e9189283008e14342ed85a10c52160c0ffc1ff24da06aa20dd16f2462131c874414d88360a52054c14d029202a4ba248cf9d06038476b427f919e09fc0b48b70959b2b349788ea6959b03bc0798d3295632ac45668c3094e3408c6bc86631c490776538836b070a35720d9c59b03660774b9085cb15ef344c93c41dd898e42348b784a105c64c6c05d41b3801a166c1db8eab003e006419181dd03660b8c05d82b5170d2bbe95b85d306a529ae2de8a6b1b751ede3db8d4e95d310ac258849307e6448cb1e87b10f6a1cb43ad95e526952b860d0922c84bf1e3c3c68741218e097a560c74b17792ac65668da69533) (ReplayFast.packedGroup 6 0x13b627688d12c0a22b2276d259289e13f4448858d1b510af694182bd2bd9138e30685cf0bee5b64114972302ba0aa4271411b8a1a14dc887811b06a64e0a02ec4670b5607fc277850d241e43cc29b84a309e60174b6c8dcd09d910de21b88a483ff143494185db0c520c240ff858688f7278c6c6430988ce143429b920f0611119e286850b08f614dc1f6800321d2054c24f846688f711ec285452bad464a0a1edc0ff07b5142e941850d0b0e07e49c144fda4b2513cb9484b52665136616a93bc89a718bcb9244c3ad5a4d7a25dcd75209111de49481a112a51196b0889d688230abc65a4405893642821fdcb7d189a05b449343e989424a4c2e482e32e1104268d595eb02110f469b794368787489c3ba4035806a02a20b9c1732e165aba0d4c50d06a6069c0d48119076a008212fc3f504bd0cde2fa9642866b0e6c9184333858627fa17ec4a107f5092e16393c68303055c0af864a82734bfc3b586d504a216e46df4123894602ea049d6e51add01eebaf903280eb1e9432386c280e72a342644037802a092c95b807a805f01cc7af8037005e3f3c92484651fa201cc7af80e5097500be01791f500e63d7c0a88ee100ea35ac07180cd1d1d01d601780731ebe04f409f8cc10c5100be0398f5f005e00de01b8ee11ad6038c7478cc102720332017c02f19b63f2201bc07302a23d7a017c02f06ca0dfc0308d6a805f384c01780731ebe10441e18093006e077c3378074806f01cc7af84110786024c1f48725231a48840398f5f04620bf4660814f1e6e048c7478bb70c5100be0178d6b1f82384c01b83c30cd21c64393878b07a2078c7eb8fbf0afa0cd47e6403788ee35aa017ce1300b200e401b8f971d1e3f542948061078600bc0c083331f961c1c1cc8337080a3f42199c0731ebe19a49108123029e3cda0c0c3c3005e01cc7af830b06661c0c0aa87091fa6060420e84bb82a23b8223ec68701f510461e781551fa501ce0398d6b08223b840708465a2fa3a3a208c15700e635ac2088e8f01de3f4487a8fc91e6e3a3c08f815f1fa601841b283a107323f3c51d809d09a611f48fa8e12882301cc8be8d6a80e701440b2841101da3a3c23284bb019a057408e8f371fa6029c04a96791f9200ac06f96831512530c9268e1300e60edc7e644bb80a205940ab846488fb0f0cb12922088ef197c877443d88be43a2208c15f08c9101e641862887f7044c66243eb800a4fe203cc2bb0422082403c84d887b75b5436591292326499c7a29276878b090c95b43ab81fa4eba1d4d12124610e8e66b9572873f186431086e921f2067486e9223044e0734a44439d80e2508a1c9c1cd033a59ba1c4c497017e4d5c0b488e2870f02fc0b4958686f71634380433f8bb60c6218bc43511b10c4e0618f1727190c3e3d7894685a70c5c189830f05a6180427b84a309fa05e406682951d410b4e187860105a6373218bc4f705a6128c18780bb0cee0c5c0238386862f0b4c27b84a3061e02ec33b837a862713dc25182d3018602fc46b430f861e0c4c0ce82d309ee127c2518489067e1464051838911e22f7418b8bc887130b4c19f851901460c4c0ce84f709461224913858925c60e2420385bb29f614ca1c4cb992a864c442cc8c14867f0c4c0ce82d309ee127c2518489067e489c189819d05a613dc251848909fa05941c984f705a60e74189819d0946122427e816507122e2c47080cd04ae1b4c350812f00da0f0c47a8e9f23aa000a1c4c4f7093e0b4c1ce839f06260e2439a844527e90e7e6028bdd06562eb21cec31309ee127c2518489073a301448980c507121cd477b439d86260b4c27b84a309fa489c0ce84a3091205941c487352d7a0e4e47f8b9904ae1b4c350812f142a06a433b838687130674a03433f8146248461f8c11062f0fd40629482862713f427b84a305a64a0c18780a3093e05944d88887138e03140c283f526ee25b4036820f127d0c3e27e85ab0c1a43cc2fb91f885a713dc24f84a305a60c3c1d19107019a02ec1d5921100b200643c992270712268a187c4f709fa128c066964b06260e4c3c9817902a20a5434242d389ee127c31384fd241e0b4c02390e923ee0ea41898c71029e054cadb830da63a42c2169d1f7075506ae25894cf2245051eb18911080e70c341df81470cca01ca085c36506c1032622f84c8807748c4a144033af120c540d6810d260a545415882d3007615f44fd8243061e042cbc48315035a076c2da82e9055e032401980cd244e3a32064ccb71f3e18a423a815705fe3d5c1db80c9119d00ce14b8259035600ca187c2b11c1906ae11283dd23d218b4b4f4033844a0a5c12c8cbd0c5211d416786f10de600cc1ed91071f6900ce1128593006606aa085c10b2a2906ae11285950b2618b429f8fb5038a15347cc403baa2a042c98281db2ec60714169803b0b9606ac187403b8b020ac4bb19789062a06b4a8a82d30b6a055c0a7815b060a168418b91f522fa016400c803b06c6043415792271d160e2472b8e85083a2f5218bd515029e055c18a97890b6a06b4066810d244e0abc72b8e6f01ce34ba18ad78927060b4c00142afaafe275213ec471099109de94490fe84e7188486191ae84ab52c48a4424d83ee4c3a020d4430081088611a82c72c0508760b896728437450c9e286328427124c0618441293e4a3a103d7131a9d)) (q (ReplayFast.packedGroup 6 0xb60ef811d1dfe3bd410b802d1dbe47dc6a391d90f563782016c217023a00b48ec8de08bdf06b47308e8903df036423b41c7a1e6269c8a6894d0bb207bc4dc9205038e17bc43e80cd0d5e01744db46af81864d543698689088205a473f8b4f01f60bdc86845ef81860c649ea89b7136a110435741ef9332269c1988499018645344a682350bb248144dd85ef0a064e5c4df861503de26d49ea8ae310f91df69ac93e68eeb037c3b7c01500f91d768a4935513bd1cee05f80c311451c9ea6193910a724e92392cc7127211c668fa91f704211c2e2c78582821703641a7843902163c2c8d58eb48e1350cc8804707821a01740d64703a292259a35fc4a91229118e21a848b09521afc39d846312dd1c060b28e9101c203b47728d7102ae490a189c32f06251bc6310920d0daa5e3236ec0c328951b6e8cb89668d8f00143024685a236065a204c9090811183e02e969289fb030c57642e1831e0bba13dd5430d09064622d827b135a26ac4d9861509624f44214819102e2136c3ab8101132d09ee2fb860d04f6454c4bd845b0b2a54d4ac19345286e067411989670e6a1bf47f5427b8852116c0c8817129e250da0c8c5f708b610a48a9860f12ea25f4a1b872d21aa116c4ba94370e6a1b549a2895b018617dc4c182e10dba0644159827a83bb077427e46c3965e255226ec4970e6a1ccc39686a30f421d5c26e420782e2081a357d2e526a91a162c58ae08cef1634831401180220f2a216c0b1085919be30c8f068c8b0d9454343718c2a0dc2187d1dd1ea909a6134905c843731bc62341a7892e07ac0f6959681af02fc24b9588808f17a41f982c31a9e1e9c5d387b10a3e5b8a004c00912ba26244c3934509322612004c0d7056a011c2518009258e0992004c9851312086c4a385f101b208d40048995130e030c24c83f3286e10c49e083d10e561a1c36c87390972193c07a80f72266098c2128095059a152c32240478436251c4c4898d008e2654ae08986808f26340d3821b128e26240239455094e3fa44c341a79312086c4a380d9046a0afc89997170db6265437c82d7034d086e4c480470b6a25c433782bf05c22654187821b131919be02385b512e2090c06b93f72e0e262c07e8989061e4ba44c6430f81ae0ad4b3b804683df0fd49b196bc834f450c4b840d7930e262443b80c109360c3c4b88167034e2654004936d0e161cd437e86a32d1e0bcc9ba82ef1bf204bc4ae8947057e03f40f780d6861f21dc023898709362624a469345128e16d44ae41a7aed2011a06bd3af125d011e0d3819d2506263c50b89851326069c0ce9283131e162413289950176011c4b880d70cda1e343cc8791218e1bf4187895d27c246fca3784a7044e01e44c5430f9326069c0ce928304ca265402380d70cda1e6437e88df12e1035e4c981a7033a4a0c13289950bbe011c4b8830f01ae1d34a1083c71f190a3e1618a6a834f264c4c28009034e5e3c4a39793131e0a3c139858d125e15744ae919723a21b2c4ca864ba326106a2aec24317550a3e4c98985034e5e4c4c7849500ba26320d3c993000a251ca9394d90d961b3436b86f708b2264c002804712e2069c15f830f000600320d3c993128e1794023897124ba5742023c993021a0674337898f008e25748cb86cb218e464c0d38005128e179420d899505965d842ae8630834f465c36a879923a25e3c3028995128e1784bb68990808f011c4ca866f131e176c4c9810d033a261400483150c96251c9ca892f0912163496e40478cde263c4c9810d033a261400492310a1a0c94023867710ee130449781a702320a3a33bc66f131e18ac03b466f932604340ce851903620994002899523a200cc4ae46658b4e1992336c005234919a611782b303b219a4124820c8cd30b5493e44d389a64a0a332c50d06a60464b954663adce1c8414182b72d2648f4918839b0cc6477c541815102ea0a4406696c30c19198eb49923d246226ac390839b064a0a0c15b82bf05aa05744b3966d02b20a44941860d033a5b0c8cb80b9019a1b2c0c296f30dae2adc8998c1a8cbf0a243f3464b856e0b5c5c046478e9a130a319d23d002a169c30685d925061434918942b073644840fc85aa8983195c260866c8c5f5a6caf6441b8b3655cc95981cd1672106a309c589289506a60d480408bff067405d45d5818626aa2cac9ab08b62e0a0cbc1972a4d0a36146802e83733acc0dc8e5e8ac7515c206450ba44e017c9cd44fd9f0e3e041b68d6289e757a488c44ed82021e3a272c49928e252b498840b78b3202da271d52f02fe184a26cc033036111ee51a88c72895119e062944a886f10dc1ea83dd212910de84983d7214510b613580de882712649a593d3065626221bbc23508590c261958cf8857b3e24175906c83ff13a42d5411b85a6168a02ec50d0a56017208ac49d06f50176233920f0a1a176c94185370b56017418c817909b2045431383052db219dc0ae84ef0451045694185db0c520c249bf405d88ce16942d5858f0a1a14dc1929283033a5c8c907935f06c207fc31384890946127c27784f309ca497c874805d264e19dc08d8bb909c65b64114815d057a0d4c15482330486104c73381150d5e11ec1c6837720d5104e2768ac1186610dc6958def06ee2624209966904a110de3578b57058e10dc45644ed9be613b445794d9124d) (ReplayFast.packedGroup 6 0x116c11587710a4a44444cb422b8c2a186457e86ff15f105ce2b4845b0b1205cc11582c5135635bc3c787710c321a0437f8b068457269c0b9858908b60cc411589630c42570c3748aad087e43049238c268457185430c8b150dfe2c420b9c05f087205cc162822b126a185c17e88eb2abe307a115c2c50662162422d822b2b8610fc3a68c26858b178c1b7842f22c508ae22d8439145e5ce449a41738b12116c02f8439135605cca178bf90e9a28aa0b9c6150c2e05cc17e8c072abe300a0b9c1b3146d01e622d805f087201e42c485af149208ac198819d1356118c30b85ad0c0a1e5c3ad81731da602e416e89e70ff21fecb178a2b145a4f0c0b285111d7e138417982c5095e0f948b642dd8b5a0b720b9c5890b5e0cc40b9446388b6371464b41738c32258203cc07902e64774304878f0e5a116c28c8a8f1522298c8888e75046e34020b9d1dd0c121e3c3c686d70f2e1d6c3cc86fd00f205cc02f82bb0dc21b34a93819d0f3905ce21c8a2513ca287c4fb85e51cda05cc3c496ea80f301e421c852d12610b760ec82b52842089c32982bf2cc101e68ee86090f321bf43c690c70f1e1cb422d805f08720b7403c82fd08c62f9c54e8bcb17ae2f7c11a91111a02438a231c45b23ba18243c787990dfa10e43c690c705ba01e4a30805f05fa0aec30487990dfa1e3c23194972f1e08cc5478a9111162a4a231c615156a06c40ce852128423fac11382330ca659143c28da907e62a3a03cc05f05762ad437086cd0362118c591879b27f24a44176858f094e059404d822723b601e457991d1231652ba231ca9d15fa3144a9342dd945228944f295851441097e07e83ad15dd06de15d82fd168a12b412f85d31cc505ce37082c12dd643040b981b705d901e615d84a100f2157c16e42adab6a0ab221cc43908b6162c23189f52c41118e30a845b0b1603a4ac08aad289d10e60ef81b2884f23c45a6816d17c9109675b8a3c884705b44e5401f803e145c0eb83bf876e161a1d9d2271ce50d564c0888713ba273c30a9506860f43f411b896c85ef05d410542d5a38e0c1a114cc7d0c51088e09f9338838f2acc60b8c36830300b4148410b81be195493141099bc6105c72040919bda12c435f404385aa0aa201ad5eb085a175a016c02d038e453406684fd006a2a040218871110221ec06c8fe92b823984253945b1111010e01a845b038e43cc540802d09fa03348a6804312962544a1b93452a6a05a439a8943046639fc35182b105ee569406b404388b62cbca4689aa806b453487981c7005a00d402184fd019a012ca1b93450e561b5c048887110e6036411a91330562398415f84248123071c8a6802d006a010c02594370e6a1b5435184fd019a4d5412b8949033a0244084800100de41e4494410980da47d40978165045102468a680df02a21dd4048404389fa033443d8dc112962d3c730816501be1dbc0484035805a13f406681c7229a10e4218800910f637044a5963b26aa17c411a89af0da21b2c0a286d704c644cc15f803513660b2c4b0805d0c1a0ac44d685cf0ef20a9c49989db132d00d64a58dc1176a51544d483f70e6e17c4253815f084e31dc2a59544805b071c016843900122a04251871a805b071c8a685d90216088c4b08043006a4f5401640439296452436593970dae2e4c4d94035a29a071c15c810b06aa010c90281c90172150407681091b3a12840c080352d2d0426085822312c218648a6894b046a48144d781c71b820efc15c89a907ee108c791815d0212057c54c84a328aa17f46d743559b823b44af5810902be2a242518f91135212a44d54223a40a45342ec81c9044602e41d9802d08c60d542a0c7011ec5118e2ec83b3021626a48a6894b046a071c6e08463057e0b5c66f89b288c70ae48798f23084b055c21682a8805b43cc08589a9229a071c6e09205077e1764174816505ee0bfc0a8817b005a26ac840846286ab4534085894b046a48144d781c71b820efc30693970b9a173c4d9861508460fdc1aa89a88447453490281c90216252c11a89af038e37041df85d9272e26cc30a8223084a108c1fb93d51351109677291ab1d21108e2a38541240d088e79191ab1d89042e0e3810b093250dc8a68043044608d439784ff0b72510c1bd8928877f17b42f8895484471264a9a410ba40a071c8a689491342265c11a85f101b20fcc06193c102161a1c36c873901ea03dc1318423084a4e5c04a84a7044626947298ae91339010e15c90f3038e453402183bf02ba055c2168109055212244af9345132d0efe2f780430f160efc06796f5132d0efe021920513421e2c2f786af038e453400c8997018639840859745274a4e4400440438f561e2c8a6835d0bde05d40218d21067a3c12021c019229a0d74902860d0b960efc02197450e4d0efe11491f519b6378433c8f05077e0edc78a47ab8f1645341ae8175019e0164114478ba29a0d7490285ef002a00748fd8f051a1a01649c8435d81be19541ae46af8bde05d48a6878b23be17bc8a6878b1292254c2ec86af284625423c5c1ad08ee3b7c06f835d802a0d722f7c5ef286603540ba91f7220208a22f7c1c702ea45343c5974b0bdd1e2e0ba81c701b245344a9894914b61abc8ef85ef81b2035423b8d691eba45f407085ee8d5f12542c4914d038e0afc90289550bda18342f9954112b1))) (q (q (ReplayFast.packedGroup 6 0x4b2416186e10dee450c3f441098dc24aba078c1350ae9036e95d85f324f2036c07881090c7601a40338f3f0b06019c03485130a2e1fbc9328f3b0a9a071479a41098afa5d9a078c15b0789036e01c859b033500e616e835702122ee41e282dd02122ee4032806b00720564719403980d6042403282dd0072392c06d80f106ae0fa4723403985ba0194035810901e22ee40ac8e3301b6055c6ef83571c8e0cfc20e84151c7a39149308e39037e00e49be8ab0837f2ee4032806b05760d842ba83990266387c692403980ca01ac0348e1d0016021c29f855b1c2a392412d8529037e382c8bb931d0cb6388c92a8d25007248e2084c35701e2036c16e810921d60b5c1e2c15928a90b5e875806500d2056470c806900ca43ac0ab8dd91c42441c70d841d067d04261ab80f101b60b74032857d2a6204242fb85f505ce1fbc93290bf08260b5c0ab83c488270d5ca9880f101b60b7403380651bea37dc1f48dea821315f408443c5887610ba084c3572a6203c406d82dd0bb201948838a650826055c0ac842f067e10ec0848463078a20c2231d44707121d548ab443b867e01941f48e43083a3792217c0651c6e38c46ed841d10a62164256885088270d5ca9880f101b60b7403380651bea37dc1f48deb234e37a21f4c62d067e219c254886086af036c16e806700ca01a40ad81611772379c2be912f099103c61f482dd039e0b7406d8413041e510c1ab857901e1104e16e806500d601a40ec8e1c87d3036c16e820f003e510c92d43c590ce0b0c4b3433f905a2164161881e85bb036c19f82dd08b6019c03483e9078a20f49408820878b019c0358617078a499a1f4c06700d220e4940881c878b1d243748747255e562c40d42dd867e019c03582dd1046217495786e70e8e0d1e933884a85bb0b7421d9572867f0b741f48a1a85bb0b7415d806700d65bcc209842f28860cfc41f8829107a11a425687470f6a51241e28808867f0d1c2c4886310664adc121833e868f118c22d806700d601941a3885b1356499c19892d4868f01ac032847910920cc41e4871f068d11e6033806b00ca11a425687450e8e1c7c3da83c9066220aca2492b70486202a231c06710c6217442584ad06a110bea1f845b00ce01ac4308845109e499c894879f0b12510c435441385765bcc033806b0826209c430884f24ce1d2437492ae88270aecb79943f08b6104c1c48755085e20f43cf858910ba59ac21dc201250510be033806b08d21d24374842f255e205a217c06700d611a43a486e9095a01a49648e7b1039104e033806b00d220c442d8967135644b4964438980ce01a48c98389105e218496488208713464c894806700d601a4234846b253a209a19fc0671026212cb15885c85bb04d497040d7ae96035a16bce171ca21534720411b88a2466c1f68155023508ae98887ee81af59dc15a87e101864af43fb805d00ca01a4061909d257a208a000c0010fe2543400087f104560b5c016845108520b7415b80d7067d0b7603380650f760b743fe40d78bb25344033806501864a8420987cb01ae1cd219fc06700ca1f1441d82dd9df643fa115c7f100ce019411542d780ce019416b950d04571f1c05f92bd103a16d4405822b10710b5e016842905ae019403480c3257a427416e87350daa5304a8687bf0b6a1ef216ec02d0852030c22884130f8a0cfc42042d789360b5c34e911b0e5e0314a2842d780ce019487f40d78d4643fa000c7e90002035c42f82d71099035e06b82d700d6211c8a984f310150b5e035806724ce1d0c39795d481af21444248493286e4d1439a88210daa16d4a60880e8003035c00082d6835712843e340018bb24f540168429019a116c03281ab09fa00020d5c0812dce1c842c783df0fe61fa40d587e285b7125c24a87c485af0b5c3e882db0087044c25082b9272a172402142db85b621a40358065104a4abc372871f1086213422d92ca85b70b5c86487d085af035c436861500ce019416b82db21be213216dc8010b1a210a16bc0d710da185442682b180ce019487f90df0d32464c9578825108616240d4886881af019c03287e901ae0ac441292af0dce1a845d987d121fe2132158c2b105ae11e442b82db0fa2044cb248639055615f431f42db80ce019442680c529aa43fa06bc5f300ce01ac16e81df2e321ee41c480d7019a0b6c2da95a92a461cec238846f1cd50b6e0348805017e0a2416d90d31d25035eb8c87b900ce035a1c4c7b906df01941c442dd8bb24f5416e87bb0cbe1ef43e3836f0f7e530489b92ae86df17ccad484a71fd21f2206bd4d701ad0b7624b806700ca02fc096869d0e5e446c016842926aa094c2df840b1016197c3fd425f907e08ae24e944081b71284970409382e24b4a03cc1b100f2036c22d822b2b5a10e4ad7878f05ba024c50082c51405024e3a0805f03620dbc5a08a6d07e6024c12f8acf1b86148c28f90f884bf0bf412f8b4486df1d0402f81b10b120b1473a8ad105fa097c5a842dd845601e40d88b47058a26aa12fd26f04be42f2115c1b100f256b402f8439140a2d745a18589092a0b745ad82fd15a6186411542dd8c2e01e40d88b5d168612542c495ad0457113493a417388760364716407980f205cc8ee8999087224c42b4845b04560b74a01878f0e5a444429285290b650b763a68bc68457500c3c7872d0ad2) (ReplayFast.packedGroup 6 0x126c060812d0d3a1cbc9b6882c807300e405b87d48073036c0b380db00ce019401c812b09361f8201cc69d223600e43eb935701b500e601c819d250600e40d087ec807302dc00080d71fb202dc0d6806b00ca01a43f780391c12382c9988e070afa38442a28e0e807302dc01c808081af03c406b85f701b6019c113805d0b5618343f483df085202fc97640f181b6019c032806903e6165c36085b90d42195c87f883881b700e43dc40b7816e00e406d80f10f9612343e340f18922126c42440db80ce01ac08d869d0d32446c894919301e2036c05b80390f96212495780c510424d5431e880e823702dc01c806700ca04c408d87cb21fe2122098c0390002019c03281450f81046e01c806700ca04d43e380c3254210c43e440f1a4ce11ac1fb884681b7036c01c87d3000220dc05b886100ce01ac032885907ee06fa06dc0db023602dc078885b0922000441880670262259c161961510a504c606d811b016e019c42d806b026211b4429413181b6046c07880b710b61244a1f87470f4252a44318589107d046e02e80f1016e50fc08d885d016e20f40d58848823703c405b943f026207d408d88550922019c032819b116107d6248800100ce01ac032846d0e8a1c7c0fa8833259620aa0fac06700d60fdc03281bf82ce1cfa098c001105212440338065037e019c035846d1075046e000882c81e304c43a3811b01e104c605b803902621f2a078c0390f7a00043e080b70dce1ed407894b703b2163c755411b816e00e43e581310e8e046a098c06700d611b43e4411b8dce157407840db816e00e4000806700d6036c3e087d30f9611a409887490f7a1bf437480f104864a2c93e40db800202dc033806b00ca036c430883702da1cfc1fb885881b702dc033806b287e000406d92730d3244a423486a10df6125c1c4816d10920314aab82e1101d036e24b80b70002019c035882f08d21d243a386e90f424abc40b81d9105216241d48832816f0004033806503ea084c05b882b21fe03148da40b783ea046c06b80b70426036c2ec806700d649cc0b6869d0d42446c37d970305de0afca2a881d252611c423781551e61046e05b8bb5042607d4033806504bd02de10981f5016e0dbc08d8866842702dc1098001106e07d408d886724e61a74427872f018a4bf442c411b81b602dc41382b30236035a109c0db01ae17645da822112ce20441598213252508860fa80db0002088440b881d24e6031434e872f25fa207a110c1f501ae176400082b32526084c403880b24e6031434e872f25fa2032109d59d08e252f20fac00100721f0405b87d3176a1f3406b85f304261f1a06dc03901b64af406187c681b702fc95e40b7800200e405b87c100ce019441580db102e09dc95741ab80d601942c483312a921c7c84140db816e0004414882b00721f0430a806700ca06a4419858921bd02de05b861501ae019c03480db092e49cc34c86a3218e464c96481ab116207d4110882283eb02dc06d81a903e9088630a85d925261d343f785e70442174c12192870b1e1884a5b8589102508860ec82208357176440d81d925261d343f785e70356174c110d2b724fa11d415f93610b0906ae94383530b1e11cca5b956f1011036e11080390f8a06a43e78589016e0b6c06b85d900d6019494981ab06620f2438e80db0f91088601c80b70f7e03c43e486e90f6d07d6033806924e61a6435191930ebe4b24787881e816f035c2ec80390002019c03280b70f8220c424f9293102e4abc37386a1028b43fc41540b78c2a035c01c80b7056606a408d883f10c616243e6849d00d601943c1871f07920cc44d5411b893e15d205bc61501ae00e40a287bf12ce127c02e811b1046206405b881b1a761fba0a2c06700d20b0c96486e30eca035c01c88dd0f9a017424f811b0f9e02dc3e1822b0f8903c601c800100ce01a43df92c90f81036e21590d481af000441a80390fa2019c06b886524e61a6489480f101b6217a078c0390fa2000441a80d710ca49cc078886910861a648c992af104a1a7c38f814500721f44035806500d206a428688010b1a07d4a4c867681e300e43e88001106a035c432927310861a7c38f806b00ca1624078908281af213406b885f176a21b430a805d10d200e43e8806700ca437c158858b1001035e000883500721f4403380650922035c0dfc74903371a8c09ac167025503c6198884c81af019c03580d681b7471442b403980721fc206bd267109900e600080d72ed21fa401c87db026a036c3f2943f00ce01ac24580f10262200c422884f0b1a435a098c2c700ce01ac23491a32d9103c6033881510221fd44058809095a16341a840e38186088206dc13501b617642fb8243037e066c07193a705ad038e0df80db01c60a943ed8039056a01ac03280f11c660b7470181310ae90b76035806505d608c471140f181b6038c15a80f0826740ac7b882eb2015038e09980db0486019c035970705ba39ac5dc8f4304de47d476480e31aa10b760cd85d901b6090c2fb93a7026a06fc16bc57f07fa55ba0cdc0db056a005400e82df053904ce01c80db05ae17dc15a85d903362ee40998574833702e492680ab0a1a066a16bc0db037e090c2fb81350bb24e9c2bf956f01560ff20dfc0db056a537a0cdc06500d21f5484e87ec826b374406dc7db01b6019c03487d90fe6)) (q (ReplayFast.packedGroup 6 0x40040ab86ab1e9d00a61ec83cf0052022c821908f02ba055c8338f4f01ae0964138857d1fc61aac80040d7a356054475980ed1f09022e014836507aa0f3c04283910116413481c831b24ca00ac25f853f005e015c32d91770d4e15f47fa408b879e0f542cc80d680530f541ec83cf07ba343c82c909b01ae10b406d80292e6246ac0a88ec301da3e3a041c3d507b20f3c1ee82e90106022c6878f2120b242d484d80d7085a036c01485132e6204c206dc5cd0ba257ac13885608117020c04583dd01b60ba40ef8109014e48d472791011f7a07ac11890248213036c1ee8ec701da05447ca40db85d20f641ee81df02a2036c1ca815d057a0422095c0ed1d71036e1ea83d907ba129c06d9053086e342408dce712489036e1ec83dd03be480c08d8e4324960a1406d411b87ba0f6490182e902a23e240768eb9014e44040ef8fb703d60426118901e81b741f47db90a50a7a4cba045c08307ba3c941ec83dd1e220f540de8f1a81070f541ec81df094e036c084808301163bd478a857d1dda078c0f08de1050a3b7a045c08b1dde06f4778408b83be022c1e9803b8076377c9258f01072a3c64082c385001100ee1ca81df03d6078c76e8ee92ea600ec2cc865c811706f4044c0890afa3b9a044c1df03c607846ee82851db5020e08480db07aa0f64041808b023604140449008820b15f4082411b82a205740994105820a06f4714410582a2077c03f815d003202dc0958f6e816f0e541ad408b83be413c2be8f9b050a3e9a041c10901b60f540828083204205740a895b320dd020e1ec83d5007e021404581df016e408c096924b00fe0a140ae9017002e15f47ce8fad070a3fbc8ff81830cb6046c0418fc4825b02dc2be81e7228a3a5c07681511ed5046e359917703a60b048f840b787b20f5401f811b063615f4174812d03c204d405b8e3505d6054470240b784de02da09ac1df050a05747d681512b6104b60ae81510a35046e1ec83d5007e0c6c2be81e3200e441c2b9806d03ce078c7fe92550cb61a3408d9145269d046e22f866b02ae3cf201fd091203a00fc71f81e30afa400a01fc1df00fe00fc2be8fb303c2400a082c10901b60f541ec8151020a046c0ae8579203241941758f8282370e542aa83cc820b05441ea811b020a0e541b09203085a1564654831e820b0ba40a883d91ed205440ae83d91ef20f547c181df02ae04c4797825904e215f47b08f6503c60414700811d0101046e17483d5025a046c09882710ac904ae175812b20c9046e174815d072a02242ac835b05d6046c9018ce3248104b60c9815d07aa0f64096901905d64192096c2e902ba0f640958157025a04c608d860b052504b61ec8f41202609641388fc30afa3fb40b3810585321bac8f884b7020a1aa2095c2eb03be04ac718807f007e15f47d481e11ff104ae0f1857d1ff1042606d83d507b20f3c08485990256499406b904c8257406c0ae906705d605447c2411ba42a00d2084cef31e3a3c4c7848f1f24ca14fc2ad8ee301e245dc32d925524c23c0a06dc2e901b503c6353857d1dd5036e0ef823081af49941b18d05003a490406f40b78f260a4a044c39524060d6c8058ccb003a4912043d37106f5020e138931280d735cc6d0854d1b6901a68308547208d019e286822f0e420a0c91e96e70bb6440c15b92830a56019c993829105b203748ef82f700061a945418155090e020a033cf2906b24732005c2950015019632586ca80870ad40898a5f0a1a14ac63582ac80730e4cb35400b819a05f46e383b280030004021878f00161b1c2f1866d10b20004021878f00161b1c2f0806680171f5c02187b10f1e000401c82e90c0217943028065058e52dc2c7800b0a7e15140349725217e0a32005c0430f1e00e400090c50dee1b640058089010e164c3bb91950376497412e40698002010c3c794f30fd9019600080430f1e01a43f794f30fda019494192310cca00040d987f280d31bfc3f940678dfe1fba032c0650fb200e403480670dbe089cb9187f280cf2054957806900ce51dc0ce86e90c3200049418813101201e44588bb50e790196032806700d200e400085df237a163c02186f72a0646fa032c80500861e3c00090c5088e2072021c7df0086000452a86e10d9a1aec4259283033a01943fd9527255e202c2ae881c80cb0194034841e80871c7403587e080731f6c0218039000206c43f64039800200e405b404380ba010c00080670fca1fa493787e2808700e40008043016f19b43f98c0b0fb5010e3ed800103621fb42ed93d5000201743f487b91ece1f8201cc7db0f1e00e406b86e10d36010c06d80b70dc21c7403592af103501ae03580650b124b3206dc4d90001010e033806501b6212c87f80430f9d035e3c787410002019c03580d7006606c41a3885c81b74abc41140d78e821b84033806b01b64abc06b40db8dc202de957881c81070174252403980720c5404181a90f1e176c9ca8489250606743a086cd00ce01aca93880f297211aa041c50d032a176c9ca806700ca01a40419383064602dc1df84751bcd02de9c1928303b6498cb9592308073176c3c787410d36019c0358065016e036c02e89671816209c234882127aa00e206dc1090f1d00e601c881c81af499c41040b78dc24abc3668197100900e687f87be800300e4000882b000200e406d806700ca) (ReplayFast.packedGroup 6 0x18e4600403f8bf606d403c81b308b600fc05a81ab07e617eca718aaf184a2d7c7b394d9120e18e4084403f88b606cc0da85fb00f206f42ee81bf2e7a181c3c786cd0e5a02d401f81d30c72042456441d381764b14455403f97b62e6c01f4109833a02ec2fd85cb2e4207342ee86070f1e17cc2e193bb0576042473689ed1ce906fe2fd81ab2c3a17ec0d585c30d9a1cb420580c5016a2da446684a10c72436c1a08ac8837b1774a5f41bb8b96173c93e8637250d06d60da8085036a14b41d141b5836a17cc4ea41b5836a08d42f985f913b2140c0d9845b0bba26f44d883f3037625b430c85c10662268a0ddc5f3136226f411a81b308b6268c2f985f913b2140c2ee862b06621394a6e8adf110e185c31c8064836b17cc2fd8956836717cc35b41af835e1c920d5c30100ce0e8c180419ba22a18220cbc75909b50506a19810c821705f463640b5874614b40424003832e454c001810b2505000e0cb80b52506498c880814123ee4e0c001815305ea42ea0ccc45b2a4901ae6b6806a832f050405a8230812302446f6821f121905060a0802d2021060e17380032bd905062d583352d6202d628685a70bb614dc29581190282189c0c18199032e09e4a1380b508fe50ac73c8002832f065c29c4199830614e40a085370c4e046429585a71586065e874937e8307031c29c8141040a16ac29b806720ad050629585a700ba05040c185f70c1a11542ed82452855060e08c80670a724dac17380030306019c29b8119032e590c1cd8e2e832f14e402e92df07de060e18685aa8283050402e84a50ae90506a21853900ba019c29b8141051643ccaf0839b0b564c74b35414180ba05020c0c5ed223d05de2c79182829b179ca5381cd0e15026604c8d7a80cf05348a980670c1d05363078721050648c41cd8180828b4d144ba4141aa7e09142fb86328233143408c81d92162487c96f4075800a01d209ac543065104ce15a829c8263144cbb18599240a522c0de8aea825b0ad40898dd30942052a095c11b0f1e00143b894610c2e2722055c2d10dde02aa08dc11b000a1b1c2f191a5137d046e0cc86c70bc2178c002860902361bfc0bb88f28237001430491a513e904264b68969087224aa03ac2730b5a16e48c84001800201d2003c001000d03c60008bb081b7000433a40d780024ea2067c0010cf50236000808c816f000433940b380021c52055c0012339004e0008012814f0004324408b800206d2044c0010b21020e22295f280ff11141894065939200fcbb489c6807f00fc03f826500ca2b9203fc07f01062c64042c59b09a5020e127807f0106067494189c2810701fc8cb86cb2326020c20d8c388107465c36a87990d96464c03f8d6f08363072032d283033a01948cb407f80fe2bd437f8b1b29da0cc4580407f80fe2e7403c407f80fe1c44302878f0d9a465c0ce80bb07da4cdc1ce957a80ff00141278078807f286c0d9403b8c0a1e3c366919711762c0406282570e221b1201ac0c3293d00a60418029007600d42d083d9094e0f5401f8089037a022c03f826b04e202ac0ae815702a2029c182808528aa0a52053c1df094e1904042954b041602040a683d91bde21f425c888880ff0f6425383d5011206f4045857d0af202ac06f81df002a02c4059807f014e175a055c5cd0c1609d4149815701be0074796862709ad029e6398cc703c63322045c57d2012077c7f98e2903c20a147d1408981124104ba98395206e041482840898112022c0538eb102a203b47c1408b8112406467d815d20ca022c0ab842d02a2037c7a68f8304b209c413a8fe101da1aac7588fff220215ec7d885d703d643dc71e814109050296afa80cc8117022400c81511f0603b40678eb081130e5405b801d2f2a491201fc3d5007e40840ef80891c8a07ac7dc81511f1603b48a28ebc811305447c580ed246a3af201fc3d907aa106401f4035806a1692042c983097225da01ac3dd07b200a401d84a707aa022404281df0116427c11890a520960bfc17d82f51f12503400183ef073641f40959235006a390c7db810d048d022e1ee83d9005200ec25383d50112020c0ef81bd20be06f418d83dd07b202143c9808b21724a0c05292371fb22d4c4c040a5a20e3ef424f84a11e8e020405d908b048e393a045c1bd220e022c250815121963e540768ec6811748dc1184089a15e414c21b8d09072a046a042cd17037a340a01dc02907aa0f641ee803b1e363c940de8f10807700a41ea80851e2a077c25383d307aa168401d8ef0810b00a41ec8085011216847774085a4ca00a4042853f0ab602ac01380d71dca029402b865b22ee1a9c04540d7837a00a2055c1df037a398491a8de10b423bd40f1808b8afa3bb201ad20b220100a604183d507b20f3c1ee808500523c747898f211e120c6c01a8e5f24ca022c0158f0307225b4a045cf1f191e14fc2ac85550ab602ac77180f122ee196c02b83852cf23c0a01ac3cf07ba3c841ec8f0907aa3c4c042802724ca14fc2ad8ee3240603c41b28cec805300a41ec83cf212e0f54853831b07ba42d482a926502ba12fc2ac855520e23f9c6858157006a3d4412c86ab0afa4012014c3d5079e00a4045920306c20d6c856904d1a0a15642aa92410069022e1ec83cf07ba410c84d908f011615e467e80350c160a42045c27104de419c7f182590afa)))) (q (q (q (ReplayFast.packedGroup 6 0x3aec616400786624832000c18b000247dc039800100e200ac01380910172015c00385d9244e1adc00085d923ea494414a409180ae000403885db0c4a176465d82af23ea0842013c00122fa01c431280270422015c2ed85d903b501ce030800080af001c00080710bb618942ec8719072e0a52014c03f1481009e8fa8000800f00040388007004e00a4015c3a10b5500a62ec86b719b1009e66e80070bb200240138cd506ea00a2013c0070bb200240138cd3070200a62298cd8804f00042ed91ec800f176c2ec814107da002466e833d19a6166432240018b8600a493c85c90052050400080270b86057c14380068053058400040278b8a00a401386ff217e5c82013c0290282001e00383ed0002009c03885c90c4a1764706815502c2057c182802b19c2322c02b8dcf19c9015e22d85db0bb2105cbc1821b061e01e42c49341164100ae2ed85d914d201e45d7402980e216940148599266100a600081610b1e129c03885db0b9218942ec80dd054e0824014800502aa056c15782d5193632546598cb1196e0baca1d4029997e176c2ec82af007e00a2013c0710056000400385c30b9217642d5920f072a009c0b08c6718aa31740528c59050e096c994402b800e009c0a08395071e01cc01580eb191900ae0138141000e0e541c7807300e200ac0758c86805700ac000800702c20d9404b80570cc2009c0a08007072a0e3c0398091014b01c41de85a481231b24000809119861e940aa8c9c812317242e182870d92025c10a822d05d203ac90a8c8880e701c40008cf1199a345492a866102c21b2467287a502aa32aa014d46908c9009e0af8000800f03540038c67000201c40ff9408800f050401f8001004e001c31185c7240613a403940278012000425385db0bb20cf40489401004e0dfc1b68a6f19fa13a422d819b0675009e00485db067a500400085d902ea13a4229400183c600040e980078bb60cf400480a9014900060a085d91b9e050406d80f300520d940e9804900e2176c6888ccd19ca33fc04b821707b202cc32d83a723f6015c0038001004e1074655967902a231d20c5c0710b4903ce0e9815d02a603cc06ac18b028100a60e98141005203540a980db01e732440738caa81b70fb42ec86b681ab05041f685d901aa1adc67240d582820e3c1f685d901aa1adc67840d583a600a406a8d1501d6324a06ac141005203541f680710bb6176406d8c87199a105410d830f06622fec002807881b7074c015814101aa170c32085c700e216941f683650c46176c04b8217113a036c0ef83d50b3206bc9328cb908fe14a455840d587da176435b8d10805301c40a0838f03a605740148ccf19ea346c67392550cc21b243d28151195900a60a081d301e6170c320802902a23292014c14103a601c407980d506ca079c01581f3199a025c10b973b0052036a0f9c1f302a232ba0f9c1d300e205042d283ed06ca07cc0a88c9e83e700ac04b821724aa036c33087730b32176c2ec96750dda12cc606857683cf0e3c0a88ca681e70e3c0f380f319e1079e03880f3199a345492a815d0cc25d3c67241e3828217646e741d3828217640c58dcf18cd062e2ec86b707da37320bacce919de0dcc62f414180e216aa06ec0710bb618940c5820d035902a61c6838319ed029667883851a29024604893eb18c102461b5837918bd01c6038803f0bb2188c31285c7150a02940548291000a32bc06e80cd080e05040ab815f1932120468d811f09f2024206ec5d90522001465786230c4a0374afa81570283079c64940dd950a176c0a040a98c46176c3128cdd060600140ac81d3028257d2052c5c30b920292038c5c30b922a1403880a585fe0be40a881750502074a038c5d90c46176c3128071035a078c15780a518ae47d48be80a9244e31ea052cc9b0bb20a44311862501da07cc63d815701ba02920fac331080507ce2ed80ed01ce31d43848c8483cf188c31280e701c231a48be840683c7176c2ec81ad0821074e31185db0c4a176406681d283b70abc63d41d38a1608a2060c0c1112906fe44f9505294d06f62c588be837712b41fa8ba6836b188436a87710db24d5416392c101c247aa0d9c4990db9069624d846680ef02d403b40cb9a52032c9f64109805a176411782b727c9028e12493fe807f00fc2cd8af68027142428381a5002500fe0518109088e06cc051803f0bf617742e181b50376508c02f80bb033a4d6c56441b58366028c01f8bb50bf606f40df81b529b227b20dfc5fb007e2ed405181bd29b23fec0da41bd8366028c084803f176a55645988499091a068451141b58b66536439e40a3807e017401f824f0be600fc5da96390bf2172c2cd858124ca17ecb9090bf037a558c4ec810904ca028c19e834f1fbe33ac889907d0a921cacaa281b509ca2a6a0dec5f3137906d65628377185d06ce02e803e821300fc02e85f3136200fc5da85fb0bba170c0da86070f1e1e443668109154a30045e29527036651ba084c5fb0bba06d4303878f007e17e42e1805f0212128c86d8265146215bc6de8ba9146506d62fd803f0b8606d402f84a321b6042450983f104c906d608488d483670674518812321b602ea084c24f007f06cc0da81ab007e1774303878f0d9a17ec4ba8079016a2a94a93819d17ee1d044d585cb0176166cb908581039a0eb473690bd160a) (ReplayFast.packedGroup 6 0x1e6437e878d218e1e543b6878f0dc21b3400282590bbe00ec08e8089253e46fc19993e10136089c10c83dd009e0734b0d94888113000401d89c7000a02145b4897528462d9c6158b44809f0b0cb3f829f0b7a090411f81030d2a1a4c3a88089011a164c02785528123271c08d878f00764a0c0ce94430e5a1b348cb94b900ba116c4e38967160248c421f92ea810b271c04284d90362046c3c7800503562724086819d0ace47448594085810a4a0c033969c810b000401d80852cbe0e5c4e34085938e0e5c04286691631021661c89c703562724600810d087e53e202bc0012d6d015616386cb0d9a431c37b92d72891014e3cc86fd0f1e1b84b4791bf024a59fa01dc08500ae014c042805700aa00ea042c03b00be001404280bb024e23a2042c03b00be012608d878f0d9a02fc2ff8256807701240048057010a00ec271408580ae021402e8c3e810b2f7452e804900ca00ec5b68913017e059c83b8b1d292a2aec30a88b10b121a8c387808502520afc1d58a46810b2974aaa8bdc80e70004949405580ba0212024c049138e000402a8d9300ae1c44227803f1392185494d96d1290a1e3c0ce812300e615bc0fb8dbd16024a4c5164073889e015433e8072810b2844600407380ae0244002840500ba300202ac04900ae244c388844f0c0e1e3c396870511ee4d742df840d065e014e02e8910809321fc00180cd017e01241b289a913861114197833d1d5d012601d804910fe059c4bc4049936a10a4039804900a601543828057099600ec4bc887f012e155c4d48297286e54d401a938907e61cac39a85bd047208ec37b87390d4637e408386910d2e1a4c053875306960c9c18896f707aa12f404682c905dd01ce000803b019a1c14039860b08520d9407d86870d9a094c1198a1d1a5a47f418f80ca80e70d9473991fd00e634c487a805b283a27ca039c36500a24c7c8db940480af015c03980a52ed2015a039c0572ed202144e48073121e229c11a82c71aae240a039c9c901522adc55580bf086a01ca054c9c9292a0212052c003032226d2042c03b12f1015e01d805716ce2db401d88cb1ece25d202bc0571876243c4d58dfb1835015e4e38057010a02a401f89c9014a046c3c690c70182244421c88930e524bbc48140c182361e6437e87970eb6125c0b6913d057e1ca49618c1d087228e2054c0a502361e6437e87970eb622ec58b816d161a10cc1e094751391021602b808511763d9c5804085816a27242ef861508b602ec0ce808511d223dc6cd843f0b1a5364449855d114d021605a89c90c2a3d9c042811929ca4ccca834085825615749994057846e02a40ce91970d9a1bdc02b91970d9a1bdc36a87990d96431c14b811b014a02144e48db72d1e13449f04057922605b490c86cf13920afc160805724f102a605d89c680af17ec55d403b8182033c02b80a9138e046c3c8890f0356272430a803b148604545ec40cf807602a44e380570356272402e893701d2270a01dc0570076545405489c70176053c866403b8152271c05d819d035627242ef8057000a00ea060c0c100ae02a44e3811b0f1e06ac4e48615019e12c40338c1d02022f32067c0c100ae02a44e3811b0f2e1d6c0d589c9000a0faca3482bf0b1e477c93d816507be113426f40c180ae02a44e38033018218bc05d40c1926e132c02b80a9138e046c3cb875b0f1e1b840d589c9000a03a45ca8b19122230740958237237247442199475023e07a415040b3806a1d5a054d15300ad025e2ab89b513524d144b24057812e015c0548913157630fc6028ae317b902a604b81ab00be239c55c8911180222cc11a80c529463d9c8938443187200243bc802a814b017c4e14097812e015c4e340978002017403380bb094a4e543174091914e5cf45504057805a015c004842901222aac4818bf3046a000c56f832f183902464d4802d00ae0024214894f0006030c1f994c1291a1b4c4598733186901ce25885e90c2a125c0b48b2f1e1e4be43ab82bf0d361b34ac4812f04a6452407e81f1046629849d689e880af00b4228836500ca015c43f4071800218a202bc9b5138203044d4404d9cca23b2015cdcb0f5a162c5114027807e096402f80bb004e0674006952722362d244668b772f1e185408a8a0b0e9a2d4a013c25900be02ec0ce800d2a4e1b2c56c8027007e2dda013c23d059636dc1f38b5e801b00fc00680270176067429f85712f1d0036013800d017600ac794859903f21692015c0bb033a096402f80270056248c5f6800d14a63284026956d0d79013603787168057096401382a3001b096402f891f189e00342cd8af72e460eb42e582272e4230b40e686df164a0b8c32184c7098a30f4622816d2655009e015804d00e2089c2d2825900be0b1c015804d00ae009c9558071044e18042cc83c7241e3112013c2c70bca1bd4af3802680e31794b22824b0b1e009e12c82c700ae017c3008071078e546c013407184b2133c37c8791218a096402f951b18dd015e02f891f099e143c1d78916809b00ac16385e50c0a1e6c9fc878d0f321b5c37e82ed04320f7416393750136164c3798751019e035c026825c80570b1c12c802b00e2089c02b84d480e3096401582c70bca194c02bc53f0c020f1ca8d858f0ada002416385e5118a4f1a015c05f110602ec0ce842326ea39a437b4027988a)) (q (ReplayFast.packedGroup 6 0x67408d878f0d9a1d8c026852f0b165cda026c12708b614640938079087204a404f80ab0b12046c3cb875b007e01345148f0f144102ae09381290b1210e4512409f825216240938439144a04a4095800f024e01e408d87990dfa1e5c3ad8689000a096414b8db9089a4a5c9cf95c502e2024c04f8217032e03e425580aa8257049c03c800527ee37c42ce8db88253049c03c811b0f1e001421c94610ee2292430b819d001e02ec3c093f7149e1674507412780ae017c08d878f000a36f402f800501760674389811b0f1e1464b29888f024e39544468dfb1441049e518944c824b16243414123a506060c021c0432d51047e30a84c0820f502c8cd41039452126451b40fb807e003c08d879128de04ac2468996815b174405640f786560022079c451005903a607495912b2d03a630f8e4d291e1a74350911b0df6095c0d382f281bb0ae4038408389ce020c27882d324f5036e0628cd081af35342308d9081ab23e400440cf83f601c2065c1a104f503069fb800e8003000486d40ad800202b205fc00127a902de000965e8153000419040a780025342052c0012775026e0008318812f0004a11409580020c7a048c0011a39023e00091d88117000495140898002440a041c00121d901feb2089ac8077013c004803b0c020cf403f8443065e020a03fc0010012013c2b7807900be01fca11808a80ff0024027856f011e46943c686d70f1e1b3403f82c70111023e027803f00fe00242b7805f0e9618243c787990f221b8437e808f15522f2cbb897930b1251bc51b819d001e0aec17e94ff1615023e3668e5529822a72045c03f155256344f34089a5824d5407091b2810b46fc0f0967e81070a4ca31407f809e00242b7803b0106113cad6807e81070004027805f284601e203fc6031b721e3c3b186cd2bf60cb4496853480cb000495a404f80760024227807f007e013c3cc86fd0f1a1b5c3c786cd00ca25d455292c126ea03849aa4065807e013c3c786cd00ca00d203fc03f158e19646094065a98234d2027d29b15ad00ee1cb81b10012019402780bb033a01fc2248abf00765e3a03fc0bb033a06ac0d8807f29b22b1a03fc0bb033a06c494d878f0d9a01fc8709527154901fe05d819d29b222aa027c1b1009e06ac4eb404f80ca06c4300829129964a6c3c690c70c02002419e845d2076013c19d40658002597c00082b7036206ac004862929a2048c007819d00ca177c03f88fb2b9a23b203fc001056e18a4091819d03621804004807f154a1164bc7407f88864382032c92318262fb42218308809f000415c822f15ce4eec007403b8c020024002856d099e273402e83c6803f29dc6eb400f935200ec4cd800909320cac007803b0012020c11a894e801f003c8a9801f12f100ee027800f00761144879803b001e11440168055ac7e0a2a01dc00f00fe00b4214805500760d940328615010a2adc5558aa109622ba49da80c3037a163c39692f513d21d5c15f8722810b01fc01d836500ca26d42f5823508b6003c01684290c2a021425c8bff01b250dc06183f327821cac34386d90c9e03d407b913304c614142818095059a022a042c5eb08b6003c0168429010a26ac06c83d0810b57044d4407f80aa0d94032801f16b62d9c53984b11fd225d202ac36500ca007c03f808500aa12c45b34085803e0214007407f803e003c03f8085a2a62d6a03fc36500ca007c02a8b6712ea10d42f4825909262ba49da83d101864d1439692f50eae089426d9741059e05bc37780d680ab454c007403b86ca019400f800f16d2307401684511872300422d95c1268a2ae42da8b18805718540da401f805600ec042801f0c2a06f44d4403b805602240078131001e00ec25180850342162c047805508a2002403f95fd1805015600f80850b16068401d84a3001e185402a80910daa18844d4807f001258fc39e4091801e095c06193d11541023e000803b0ed61b548cb8257256a42ca02ac0552a510226042801f0c2a162c0d089ab01860662042c02b010a007c30a808917e636242c48bcc8113021400f821d135102164e08937001e5d2c01d404f8006003a015c00f0006270a007c00f003f00fc4e4400f803e003c0ef96a91385003e000801f138e0214007803b009e508c0158b69157230e4163808e805700ac027803b28862592015c04f00560222047d269183902260428978809f007cb548a448057003c4a7801f0076270c11b966b0d0a0734371967e803f00044e3800f007601e4a1189370002007c00789c70a32021401d8079284600ac2ef97710342551c2b781bf0012143c5b5401f8002271c042800f007601e425196b714c22b54a9c952908520152007c9c702361e6437e878d218e1e543b6878f0dc2001412c85df010a00ec08e801f011e022450387ff13f24a7c8df833327c2086404d83dd009e02dc35a868f001e062408196b28113271c08d801f011e5aa40748088811f000401d801f138e046c3c786152d6e116cb54802b0ee102263c786cd010a2da458c9197046e014a00fc0010122271c002811b010a00ec0449423003e2da456a897516ce30ac0db401f811202444e3811b0f1e185404b801f15ea061c580401f803e00ec15d89c7000a177c0ec808f0e51025e000803b0576508c4e38005180230e458c801f087e076439491250419022604889c70236) (ReplayFast.packedGroup 6 0xa44111406d809241e415b807102f2477c041806d0912019c002811f00f204a42c4838682f307ec0e84049856e08bc024817905060c140fdc2d905210126033819d000a047c03c80530b1201220fcc5e725ee19bc3d840ff82da03a206dc0ff01b5001600289d483eb0014795400b800a002a0f9c0051d95071e00281c683e300141aa41e9800a109a0f3c005060d078e00283c283c3001423d41db800a231a0e9c00507f50636002818c838300144ec41b7800a0aba0dac005163d06c60028650835f001460641ab800a558a0d4c0051885069e00287a8833700149dc4199800a4d320cbc00514a106460029226831f001498a418b800a2cd20c4c0052ca9061e002956883070014abe4175800a2fea0b9c005162505be0028c2882d3001456e415b800a2dca0a5c005179105260028a9a82830014513412f800a2f52096c005169904ae0028be4825300144434127800a23c2092c0051235048e0028896823f00144e7411b800a277208ac005146904460028a4c821b0014506410b800a295a083c00516f9040e0028bf08203001459640fb800a30da07cc005189902fe0028aca8177001460c40b7800a2bea05ac00513f902ae0028b08815300144f740a5800a234204fc00511810276002896c811b00144934079800a268a03ac005147d01be002898080bf00144854053800a26c2027c00511fd012624a844103e900a62b58008804f0444007400da976003a002c0050052009c0068195009d00360138053130600a44a08005250606742868049001a132c0218537230e222419289a502da1304037810a80a702d40024029800a04640244027800a012401381a9000a009ca548048804f012414b800d00a610fc94d878f0f1a1e5c3968741218e1d6c013800f095a505c5c88d9f14b25d9496986ad0d260f5c1dc8225013a1f740464027801a014c21f929b0f22124c0029283004e1854024802910de0dec43c4053800a0124021802710f500a6250811300bd009e013800d1ece4202013c0052506067400684970c2a513c918850d087e0c9449984c1132d00160068029133e125401f89d70c2a0014786851c800b00143348048800b00a401f89d70bbe014c441800d133e1254024897d004e05b44a9800528c24a440c78f0c80a700a4029803f13ad014e0298049056a0034014899f092a4a6c3cb875b00ea003c25081130b521ab426d8079057e05944be82ab0292473c086407980ea003c029929b0f1a431c02480290d5a512415f93f712a501d6029929b0f2e1d6c3c690c70f1e1d0439680490052267c3f58297001a12b452c97650d5a0f841f28225011a1a4c5c889ac80a70034014870c80930124014803f1a32275a027c03f001a22247b389b28093003426581c12506067400684cb08b60124304878f0d9a1cb48cb896104a216fc2044049a506067401f800509fe134c2cc95bb27bd0036029804f00ba2204024800c80a7013c0148883001a046c3c786cd0176067412b80c51359013e0068029009e01d403c897d0052046c3c786cd012e015c4b49197046e014c05489d680f301d402780b7072d01d602e804e80bf0ad40a5910c809f013c49c80291396003408d878f0d9a4a0c4ce819d0b1a1b6c12b8075017204b4aad404f8052272c006811b0f1e1b34941819d28861b6a006c05f001a00a402786631395013e02e80290ef2013a02fc00d00be1c1c00681ab0052272c49c89511102274430a8685022a267202fc00d032a0e5a006c00d00be01744bd405f80be003405a805d250604644e88951033a45c4269405f801a143402f80b500ba4a0c29b89d1127222040ce899d064a047a02fc00d016a048a006c02912fa272c4a9800d00ae25a40b989b8805300a404f8079012e017a04fc09f02361e3c052819d0d9a02fc8cb80ab15e102fe0029792813f027c0528029012e001408d878f0ec60674092871300521b340fb91970aba22d204fc09f08b6556204fc09f000a046c3c780a5033a1c4c01489751356040408d878f0d9a1e64002803f1796465c1288af104661ca40ec82bf05e2520447282fd001d029601480bb012e029401f811b0f22003ca8080ab134a046c3c8950112be027c08d878f0d9a001428c9197046e014c7ad40ab8aba00a2052c02901760aec052409f821a00a415b811b0f1e1b340ce809f0156162405f80a701f502fe08d878f0d9a0674002809f01561c4c08089aa815713648cb8af0813f00a415b807109125562026c0bf001d00a61d88028807711fc0074029813e00fc01d843902560134450802912ce04044fb4029807610e402688a1015600a408d80f9025500ee014811b000a04ac02680a91b7a228401d892b01f31b3428c8237232e014c07c40a9976a17ec05440f99942040c3b8403b81f22802014c12b0d9a013428c8601007601e41f6850f09460a4c01f82e7024e27843ae80b9020e1e343cc90c70dfa00a4817812909f6059417780f92bf504a60af84eb1ed900a62148029257e13da083c3ed025210a4083412b809a14643c787b1023600ec03c83ed0a1e128c01f95bb025210a427b94f3094e2d644f8913a8253046c61041278d9a36f40d09529000a15a48cb8a6681f325dc16289748157013403c84391412046c45084ed1401027e02f811b0f1e1b343b180050176067404f85890a5d027e02f80050176))) (q (q (ReplayFast.packedGroup 6 0x18643cf91931cea1bdc11b803f21f2002c05d80850229002e22d803321f218643d087330f3e464c73a86f7046e00fc0059111085607d404280f8801703ec0428074800f000422d80470066001c01e80390dba02aa003c0010015001601980470002116c36e803f000e066c000806f006602ec055818900be013a000c05300ba00140378047007e00cc00086d10d961b543b390c723260234036861500f2489401080b6811b01740028619244a18840cc8097025205040d0828f0a65000600080c32291000602e8005008e00fc019806d00f200f40108001016a017400280c32a4101e630a8199008e00cc0d286f1013e068400381e080db04040d280210119011e023805280bf00fc05d82c300660e7c04b845a808f0c949188005066201e201cc2b5258e0082019c039032e0174023858d022200fc08581150c36017c09181db00da01d4a3692fd096202a426e8033023d01b601c80470b1a00fc0cb805f03b601740888115016a5c7c03a405f82161434021819518d614e405a810d1e525c940ce81770381011e01c81970a1a00fc0818141008e010c0ca8539031a04b40ce8118808f00e40cb805d025605040a5815501d2011c019812f28da0522023c039032e0174095814b02aa045c0c64039807e01240038039008e02dc2c4800500ba02e40ac4047808e04740ef803f0c36029402f9283000a16240a58103058605540fb806d20ee095437b819f02d646048df405f814a011c01f861b033a017c00285890296040c036c2c3046e09440fb966f0d961ec40e68f291b7601b40e0405f833a0294023811d007e0124003861f00ba48c4192823704a21b4c36687330dee017c06d80bb243226aa06dc0c503d10296023811d009204b44ba8589000a062c02e815b2e3e25da023c0490072011c05c80a4808f00fc30f80db250600142c4814b0206049c04b812b025e12c402340db807e067406d8127011a1624002850d0c8e59bc0a681c081b700e405cc1a7000100e60248007007202dc2c4800524620c9401f8101016e1624002805d12ce12b4055861f067205cc1dd95de807300fc01c81030176162400283db24624a0c0c7808d064a067401e966b030a073410080b9296a51da01cc039000e052c0c48589000a01743239283135607040ce913925ed00e69a880db0b1200141ed805d0072049206dc12d02560b0c04b80db024d05660ac809e808f08dc0234159800e05cc08081690156259c0b68158823359bc0f2889e80bf05bc0b9805f02ea03ec5dd8976822f5c7c097407d937612d4172407180e235f40ff903480e308240fd8d7e800f001c08c821b056607645fe82ab00e2085c08b40718566083c03881af00fa0064a52415582960314093409da04e081481440839ea642dc23090aa80ef36942308daa807b00fc01e80830b120014286809d0086128c0d38077098614e429b81c1087a42c4af681d7263a07142d597a3052a00bc0648068810704b40818083008602dc16181a702960fd4251812b03f207049f4819d037e17a4097403d834e027401f8043036a046c24487a71866185c244879f218e1e9c2d8803c813b00fc04e403982b616242c68005022200e4941409d8946060c0d3403d8912436401e8634810700140418021013a1224010803f21f206dc0da839f00dd010e10d80430043008402940cb8186032a051cf591aca039c76c4021800a086c28c81970042185c24680a302820cc40db86f08147162c0108617091a0684b04403d875a167a010c113034e06a415a80a302aa00f4087802102c2009a0aac1a7056a05540a981b1ae2a003a0d4c1a90362071a10dc2b503b2001cb3041e987e6103a0e9c3632436007400c853a80c73a940e98e9b21ca3a740f480631a61074e0e983611d39086604d84fc842f0f2ca5242139b661dfc6aa42119c5640340f58fa481c33be40708f72841b0664a92420b896208d406c97848307060c07c84a901f500261a6800884130d9c004420586da00220ffc373001107ee1bf800883e30e2c00441e986f200220eec37d0011074e1b5800883a31114004400f8902003a0e3c485001d06ee243800e822f045c00741b1876a003a0d7c475001d06ae237800e8227044c00741a987f2003a0d3c4a1001d019e03386688213042402440478856011a0c3c7a3001106062668a1882c703340b14179891a22620acc0c527b503a60958127033204b40f480e90c2a04a601f8102823f048c0b6810c820f0b1c4a640bf8bee4924306406d830204ba020c1dd0011001e0038041000a14b403680838b1201e2036c06d0c2a046a036c06d00920afc0f882fd03b23ca40e080070082001428182b300da0afc60781ab08b608cc1218083017e071ca0c40078a5a001a053c3e30011001e0ec806d057e0464024819d014e3ca40e082b3000a140c00385890256040c0a585e7020e0bf400781bb04662d92083c12d03d2093409340a78c2a16e40d481070d9e0bf40e940079e5207040028503033a116c00381b12419001e79481c1000a140c0ce845b0092029c096800712e9029e79481c10bce140c0ce845b0f3e4834a6d86210d72431c0d7858f25ee4a1c00785d305fa0bc49d14083801e069c0c381c7174d013e4d589752a0e013a036c15915de0acc053805700ba0edc1e5874e809308bc03682f705b20adc038804920f2) (ReplayFast.packedGroup 6 0x4410140d780225d0a069c0112cb5032ea9780008177004459940b788a2000205ac5f7000102ae2fa8000815300444a240a580222dc2051c01112f902860088974813f00444b9409b80222d2a04cc01110e9024600882e6811f00440be408d802229e2045c01112f50226008897e80ff004453e407980222dea02cc01112b501460088ada80070004028804f298601641d280032749016600080590bee54bc027807f08b6005c0668429069200fc0018067007601e4a1b872b0e6a1cb439b86d50eae1084aca81a70b2a1c0c0399582810f00440a24083ac7e0002027c04f004901560988000809f00440008083002e18ac01d83f30006013c22d828b02fe1834214840b0e6a1cb436a87572b2a1c0c02a824300e60acc2d18087054e0aa43c381d504fa055cb6f81b8810f0044000804f0106116c00b817f0c1a10a401d83f308161cb43ab95950e6a1b5438182df051501560d695831d0d013e0008011009e015400b4083809e005c03cc011000225dc4d3828b02fe58fc306845b136e10a40599296809f3b0402780070679013e756810500c234da01dc047002e016c0088001007626acb1f80170bee14644ba862b010a025c02b9641035a41144b08fab2cce099c137816500c2013c0488424807700444ba84cb08b601e4041803b0ec200ac54f403b802201e404184cb08b625d401d82c71c765e44023403b8002000c01d8aa4810701e4008897512960604003808313590216024887a810716244cb4081885201ea03cc01100f2132c22d8975252e1d7c37e8a7f2b8901fe9e8800080f718340004079800210a49e84077802225da03ac68b09c10166008828b002d013615a81130361009601f8066802f000400b8d8101a6009200bc017009a03848be8e9e809b004402691f5002e3dcc8be81571d3e050c2ea817111910136000807508a2018200bc0170047034c0004017800200448fa917d02a201848fb805919b63a7c77c8fa5002e008c81c80e501424154228839902fa410c0e181cf061600bc816892501e10096008800100a201dc7b9804d02fa047403c8e2b004a000c9b481c9005e01ec008800104624b840a8813b0d6101ee715900d042a199c0ef81ad042101e6008817d027e04dc09e829b0d6101de02880ed151646ac74f404d800201d42288003009901d600090550c2201d474f91ab1df203ac8be8d8080eb03bc0728f7302a23be2037d0f30001019e4d9805f800e275c4d283310b1206ca02dc011051501260009769009226ca025c011066e0002024c049002252544ba40498096252a01dc589151d00668db920306b6006418e805b009200ea025c001002225d401f89b30c2a000c02584fd242625842ae89ad14625904a9240478002000c4d6402d80220afc4ba8b2b0e52252a008c001005a10a401f800300be019c4cf8997134a030c0238011133a06f4498872100ee0222008c0010022000c02f8067133e0a24079810902f60d74030833d1a1a06b449881a10145019e000805f00220a244cb8949009652344cc405f800201d424c80110186000c01682890852017c07981091a1a5544a2c823508ed017e0008075093200440618003051200b4214806f00ce13fcaa8833100bd01be00080750186011c24c8003005a10a40374077834e0f7c0bc407580ea122406e804a80eb00040088003135a0a242c4803f136618544a5823500ea01fc043893280eb00040088289129600fc4d985eb2dce019c2c7977d12c1014e4a8948d136d011e000861d0b7216dca4d802c8023011c27e800100ea011c066803300a601e40798077005e0a0c752807b0a8e3a741b1801d0022037c74081d303de396203dc8850d86273203cc047019a00cc03140778066072203ac9a700ea011c2804075800200fc0018283008e058c000802d085213f4037cf0d293901b60368eb303f63aa2036c1ff040a3ab202fc9cb135a25a4b8e89b8809b0cf46869038808f0004023804d00be05ecaf0405f8002000c19e93d7035a34347d0404d8002000c023803f0572067402f846500de0c0c026816100da12b4045958280df0004023802d02f61152036c33d1a1a40f202fd3d7011e41e2023c001057203cc8a9845b06ba0a0c02f800105064da40018047137624d44d389b90662032a023c0010506000c02384771706252a023c1ad008e036403f8ed480bf00fc02f8bd7153a011c5e5405f80021854001806d00be2f3c5e88a21037a2efa036c615152a2a5c4f281bd151d017e023899680bb12d4256890480a7454c0004049a406053c024404f9f76359c0828fae80930124027805300ba041403b8d5280bb41fc2308f4880a707c40ee80d6809f013c0f881dd1b2d013e6d58105210901261098cf303f6020a023c0010be2036411a802d0852030c9e086870db203d493582608087044cb83403d818600d423e403992ea25dc215897a80674da400040218a7e01ec932839103260e648159027013240b2005d2050001001e001800180a6030c01f80070002010c0cd845b001500060668000801700cc0f340018002012404080010092001c22d80330322078c22b86b7190252740f940078002012401f803300ba08640db80070042046c30a820c800f001c04d8000800f01740008049036e086401f819b00660832002c23b01e100060378001000e0014023803308b6)) (q (ReplayFast.packedGroup 6 0x284000800b06620022005c07700aa116c0508001014a01e42158146800b0284000850f0136020c24c8077291a0232001c00501460284a16800d01a6003c05d80130022002c074800309de01cc010400f8142003c24c809e801f015c00f400d814207441ef833d001a003a009c0a101b603a4a2c400f801e0044055804b04860184011401180020222007c0210141003604f805700aa028424c800100a208dc00840058002001404580a70013015404d40058002001402a80a4800b028c01f80a1285a116c02a80a1000201e401389ba80030034002853f0012009400380a30002254c05a80810186004c44180410936059c1598243001e00d434386f701ea4f3417740138186001c05180b9091a48ac01a89690eae015c04989ca8003001c3f580a30002077ca5b96050f621b34b819355110600c405e80b900260fd4026400d800a003400380151275003601280050bce00040048007014624ec00689530072568cb0281ed00361ae2006c007016a020400686310f6200d400dc499133d003605a80810186001c05182bf058625a4060848d1e1a00ca004c047000b001405080090002179c3158085132e162400696410172123c35c802b005900362c48085014200042f39605294e252c4b080b504860034014807b134e0dc400d400d8b12000409c81fd091e0032004c005007e26ca002c02f003a030c04080050c3e116c0418029285a4f9c3b48733008616fc2064005805e020401f8067000a0cc42c492db27a50016017803f00ce011400280cb013e267410e8998800b030c00085e70a0600a4a1681d127a61cc439587670eda431c298854f0aa2068c0049551000a18c2026c0010ef61eca021d42d081a0134aa84041814625a490988828073028c1638952806f090c0214033a93a16dc2dc9346802303dc0e895f28003007429f858f000200dc9988039015a160a000c011018e163c29f83610b4a168c00e8001016a01ec7f2862d026a00cc0a980e508aa14fc1b0806b000e025c686833d09fa033472e80e7008100462c785a5044e168c1ef801d016a01ec21480110a7e016c041845b009e476c0e2805305da375437b80351355016e93285810a2a0d8a02cc171088202cc9ec4011808a163c0548007016a028c2d1807b0a060f7c2148011005201dc050954f013d004604180a101860042029c58f0b4a14fc31582bf0c5a3f940af80c9015a16042c181ab019d013e2c78100809b187c20083ff0efa094a022c2590039003e134800e807309c4007403784da003a019c26f001d00be05a801c804f10ac0274023812a0352010c09900b203c4338401f80b2021c03b401d80b6003a00dc0b713550056007801b007e005427e81df019a03e400380cb035a021402f81d10c2a007c24d8167003a00840f681eb255100860038e891cde018407d84eb09e200640c3401f91065094a16905b0ac5007624d816705e600d437b401b802a13f4066808f000e077c0d6845b01b231e4737942501fe560a00bc039001d005600a80a101b2022c04c8077276a1cd43518ba1013d005600784fd0142077c02d80990936020c0e8800701b603c4a2c400f804601bc00f801701be05448d5815f016e00cc01f800f002a01f4013812101e639ca00ac00f00de007c00b80df003a00540a8815d02be02dc019803f20623ddc06e813301e5003e037801f002e037c00d8033039600bc007801d06c600540ae815f016e00fc0108069006e04cc01384a901d900de01f806f003e02dc00b81572bd6057c0ae80df002a0074007801b0066072c0108363097600bc034803702a246ac02680d71ce500de25884b501da06ec2be80d0801f01bc00f80170066037c00e83630036072c00a815102ba46ac0af95eb02ae02dc01f89bb004200bc0758069015e04cc01b862718c6003c02e890c803f005c06f80b1006605748d58a9902ae0d8401f806300ce007c07097070089007e0038343003d010eb83804301fa0c5a027d2a72221005e019801708b6013c029807500ee02847f4806f085202342f694370e5607248638737005e5bdc2a6912300e101d600b804f00a601bc22d842902e2136c3ab872d00ea2534a1b894a80eb01bc214817109b61d5486394490049013e00b804f00a726ac22d8052809f013c0124071807e01fa027c4b100ee253407189a6802f00cc00b84fd00de02dc0308017019a013c74c81532175013e0378017019a02dc01f8063009b493c022c73b058e03a200bc06f016e018400b401f813a35ea00bc01f008a005a00fc04f00de00fc27a8057003d0116027806f016e00fc02280ef1af607c48194045809e01bc05b804d247e530c087804500e200cc1af404d809e01bc01f8067094642ec6d184eb1b0a01d425a804c80eb041c03b404f807e015c048403b809223f2001c003009e0154a61835f271e001c0c34003802e000c01cc0f90195000e01f8067000600e4632803b0022116c03a89b72a6e16546d68527000e272a03ac06708b600ec220800300e9004622d808b002251cc03b407582e201d201cd17d009d00460088038800302fc000401f8022007a080c0112a3903ee00891fc81f300440bf40f3802209fa078c0110cfd03be0088a7681db00441b440eb8022112a074c01111910396008823081c300448f240c7818e000206ec01113e1036e008834081b3) (ReplayFast.packedGroup 3 0x550002001400b802508b626ec00489cd000e12c402c800280132a0422d80a1007626ac0b8820704164bec5838aa7057e00da002c00700aa00044d7803f001250b4002800103a2030c00581a70172019400682372292554436886d30c3e1d9c399840d0b7624f4299400d800225aa005c0c303a200140018001091a48ac01a896b00ce1d5c02b80931399002600089d2800b001419e8003019a0024024942d0092031424d816703a239dc01e8eaf011e03ec27884eb003201b2004c0050002015401d83450c9a23bc0908612800b000402a89d28007000c0518005007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29343 : (runProg 6 (evenMask 217) (s29343,get4 s29343 0) p29343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h64 h76 h79 h84 h90 h102 h106 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29343 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4247,Z7668,(R u1 Z4 1)⟩,⟨Z1108,(R Z5236 u102 102),Z1108,Z1108⟩,⟨Z2143,(R Z5762 u106 106),Z2143,Z2143⟩,⟨Z3071,Z6939,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4914 u20 20) u84 84),(R Z7806 u116 116),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1390,(R Z5444 u106 106),Z1390,Z1390⟩,⟨(R Z2344 u125 125),Z6155,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,(R Z7085 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z620 u15 15),(R Z5020 u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1654 u128 128),(R Z5543 u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2507,Z6639,Z2507,Z2507⟩,⟨Z3621,Z7266,Z3621,Z3621⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5125 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,(R (R Z5654 u102 102) u107 107),Z1832,Z1832⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6843 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3830,(R Z7466 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4391,Z7719,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1146 7),(R (R Z5259 u102 102) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z5794 u107 107),Z2210,Z2210⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6979,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4955 u102 102),(R Z7830 u116 116),(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R Z5465 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2384 126),(R Z6310 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,(R Z7133 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z654,Z5045,Z654,Z654⟩,⟨(R u65 Z1703 65),Z5570,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2567,Z6716,Z2567,Z2567⟩,⟨Z3677,Z7286,Z3677,Z3677⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1862,(R Z5674 u107 107),Z1862,Z1862⟩,⟨(R u120 Z2914 120),(R Z6867 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3874,(R Z7523 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4531 u102 102),(R Z7748 u28 28),(R u65 Z68 65)⟩,⟨(R u57 Z1254 57),(R Z5284 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u12 Z2255 12),Z5827,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7019,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),Z4977,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1554,Z5489,Z1554,Z1554⟩,⟨Z2430,(R Z6410 u28 28),Z2430,Z2430⟩,⟨Z3533,(R Z7165 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z696,(R (R Z5072 u20 20) u84 84),Z696,Z696⟩,⟨(R Z1761 u102 102),(R (R Z5598 u102 102) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2617,Z6755,Z2617,Z2617⟩,⟨Z3735,Z7346,Z3735,Z3735⟩⟩,⟨⟨Z958,(R (R Z5165 u20 20) u84 84),Z958,Z958⟩,⟨Z1936,(R (R Z5709 u102 102) u106 106),Z1936,Z1936⟩,⟨(R (R u57 Z2948 57) u58 58),Z6889,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z4071,(R Z7578 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z4647,(R (R Z7766 u28 28) u116 116),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1364 u28 28),Z5423,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z6002,Z2310,Z2310⟩,⟨Z3357,Z7049,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z547 12),Z5000,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1592,(R Z5522 u106 106),Z1592,Z1592⟩,⟨(R Z2480 u64 64),Z6574,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3591,(R Z7217 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5620 u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R Z2661 u116 116),Z6789,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3775,Z7416,Z3775,Z3775⟩⟩,⟨⟨Z1077,Z5209,Z1077,Z1077⟩,⟨Z2032,(R Z5732 u102 102),Z2032,Z2032⟩,⟨(R u57 Z3020 57),Z6913,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4151 u20 20) u84 84) u106 106),Z7612,(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4327 u102 102),(R Z7690 u28 28),(R u1 Z12 1)⟩,⟨(R Z1124 u118 118),Z5240,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2157 u58 58),(R Z5768 u106 106),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6947,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4920 u20 20) u84 84),(R Z7813 u116 116),(R u7 Z310 7)⟩,⟨Z1427,Z5449,Z1427,Z1427⟩,⟨Z2348,(R Z6194 u28 28),Z2348,Z2348⟩,⟨Z3437,Z7091,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z626 79),(R Z5024 u107 107),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1659,(R Z5549 u106 106),Z1659,Z1659⟩,⟨(R u57 Z2522 57),Z6670,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3642,Z7273,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1836,(R Z5658 u102 102),Z1836,Z1836⟩,⟨(R u62 Z2789 62),Z6851,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3840,Z7473,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4427 u102 102),(R Z7734 u28 28),(R u1 Z38 1)⟩,⟨(R Z1203 u20 20),(R Z5267 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2242,(R Z5800 u107 107),Z2242,Z2242⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6994 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4959,Z7834,(R u65 Z418 65)⟩,⟨(R Z1496 u125 125),(R Z5472 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2402,Z6326,Z2402,Z2402⟩,⟨Z3500,Z7145,Z3500,Z3500⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5058 u20 20) u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1718,Z5579,Z1718,Z1718⟩,⟨Z2576,Z6731,Z2576,Z2576⟩,⟨Z3696,(R Z7297 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z909,(R (R (R Z5149 u20 20) u84 84) u106 106),Z909,Z909⟩,⟨(R Z1869 u116 116),Z5681,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6874,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨Z3878,Z7532,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4559 u106 106),(R (R Z7752 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1279 121),Z5291,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z5842,Z2259,Z2259⟩,⟨Z3321,(R Z7025 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4981 u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1562,Z5502,Z1562,Z1562⟩,⟨(R (R Z2448 u103 103) u107 107),Z6506,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3550,Z7182,Z3550,Z3550⟩⟩,⟨⟨Z702,(R (R (R Z5091 u20 20) u84 84) u102 102),Z702,Z702⟩,⟨Z1765,(R Z5602 u102 102),Z1765,Z1765⟩,⟨Z2626,(R Z6762 u116 116),Z2626,Z2626⟩,⟨Z3741,Z7372,Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5171 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1949,(R (R Z5715 u102 102) u106 106),Z1949,Z1949⟩,⟨(R u121 Z2953 121),Z6893,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4087 u107 107),(R Z7589 u28 28),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4687,Z7778,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,Z5429,Z1369,Z1369⟩,⟨Z2319,(R Z6022 u116 116),Z2319,Z2319⟩,⟨Z3375,Z7061,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z553 12),(R Z5004 u102 102),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1606,Z5526,Z1606,Z1606⟩,⟨Z2485,Z6602,Z2485,Z2485⟩,⟨Z3596,Z7232,Z3596,Z3596⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5109 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1820,Z5626,Z1820,Z1820⟩,⟨Z2668,Z6802,Z2668,Z2668⟩,⟨Z3782,Z7437,Z3782,Z3782⟩⟩,⟨⟨Z1083,Z5214,Z1083,Z1083⟩,⟨(R Z2053 u56 56),(R Z5738 u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3030 57),(R Z6922 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4163 u20 20) u84 84),(R Z7630 u116 116),(R (R Z4163 u20 20) u84 84),(R (R Z4163 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4343,(R (R Z7695 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R Z1128 u118 118),(R Z5247 u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2162 u58 58),(R Z5777 u106 106),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3120 u128 128),Z6958,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4928 u107 107),Z7819,(R u7 Z337 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5455 u102 102) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2358 62),Z6218,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,Z7103,Z3445,Z3445⟩⟩,⟨⟨Z632,Z5030,Z632,Z632⟩,⟨Z1680,(R Z5554 u107 107),Z1680,Z1680⟩,⟨(R u121 Z2542 121),Z6690,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,Z7277,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5133 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,(R Z5664 u106 106),Z1846,Z1846⟩,⟨Z2842,Z6857,Z2842,Z2842⟩,⟨Z3860,Z7483,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4443,(R Z7738 u28 28),(R u1 Z43 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5271 u106 106),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u12 Z2246 12),(R Z5806 u107 107),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3233 u64 64),Z7002,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4966,Z7839,(R u65 Z427 65)⟩,⟨(R u126 Z1530 126),(R Z5476 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2407,Z6354,Z2407,Z2407⟩,⟨Z3506,Z7152,Z3506,Z3506⟩⟩,⟨⟨Z682,(R (R (R Z5062 u20 20) u84 84) u102 102),Z682,Z682⟩,⟨Z1729,(R Z5588 u106 106),Z1729,Z1729⟩,⟨(R Z2584 u58 58),(R Z6738 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3712,Z7301,Z3712,Z3712⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5155 u20 20) u84 84) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),Z5687,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2940 57),(R Z6879 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3882,Z7546,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z141,(R Z4591 u107 107),(R (R Z7757 u28 28) u116 116),Z141⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5301,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2285,Z5868,Z2285,Z2285⟩,⟨Z3326,Z7035,Z3326,Z3326⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4989,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1579 u15 15),(R Z5511 u106 106),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2461,(R Z6534 u28 28),Z2461,Z2461⟩,⟨Z3568,Z7198,Z3568,Z3568⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5095 u20 20) u84 84),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1787,(R Z5609 u106 106),Z1787,Z1787⟩,⟨Z2635,Z6773,Z2635,Z2635⟩,⟨Z3756,Z7388,Z3756,Z3756⟩⟩,⟨⟨(R Z1046 u53 53),(R (R Z5177 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),(R (R Z5719 u102 102) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z6897,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4115,(R Z7593 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4906 u20 20) u84 84),Z7787,Z268⟩,⟨Z1375,(R Z5434 u107 107),Z1375,Z1375⟩,⟨Z2325,Z6070,Z2325,Z2325⟩,⟨Z3382,Z7069,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z561 12),(R Z5010 u102 102),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5532 u102 102) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2493,Z6614,Z2493,Z2493⟩,⟨Z3612,Z7242,Z3612,Z3612⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5115 u20 20) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1824,Z5633,Z1824,Z1824⟩,⟨(R Z2687 u56 56),Z6814,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3795,(R Z7447 u28 28),Z3795,Z3795⟩⟩,⟨⟨Z1095,Z5221,Z1095,Z1095⟩,⟨Z2083,(R Z5752 u102 102),Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z6926,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4183 u20 20) u84 84),(R Z7643 u28 28),(R (R Z4183 u20 20) u84 84),(R (R Z4183 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4375,Z7712,(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),Z5252,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2202,(R Z5788 u106 106),Z2202,Z2202⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6973,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4936,(R Z7825 u116 116),(R u7 Z341 7)⟩,⟨Z1461,(R Z5459 u102 102),Z1461,Z1461⟩,⟨(R u62 Z2365 62),(R Z6286 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3451,(R Z7128 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z644,Z5037,Z644,Z644⟩,⟨(R u65 Z1695 65),Z5560,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6699,Z2560,Z2560⟩,⟨Z3665,(R Z7281 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1853,(R Z5670 u106 106),Z1853,Z1853⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6861 u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3864,Z7498,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4515 u102 102) u106 106),(R Z7743 u28 28),(R u65 Z64 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5277 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u12 Z2251 12),Z5817,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3256,Z7010,Z3256,Z3256⟩⟩,⟨⟨Z440,(R Z4970 u107 107),(R Z7851 u116 116),Z440⟩,⟨(R u126 Z1542 126),Z5482,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2418,Z6378,Z2418,Z2418⟩,⟨Z3525,Z7157,Z3525,Z3525⟩⟩,⟨⟨Z690,(R (R Z5066 u20 20) u84 84),Z690,Z690⟩,⟨Z1741,Z5592,Z1741,Z1741⟩,⟨(R (R Z2608 u116 116) u118 118),Z6744,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3718,Z7323,Z3718,Z3718⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z5697,Z1925,Z1925⟩,⟨(R u57 Z2944 57),Z6885,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z4051 u20 20) u84 84),Z7553,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4619 u107 107),(R Z7762 u28 28),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5978,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3341,(R Z7043 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z503 12),(R Z4993 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u79 Z1585 79),Z5515,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2475 u64 64),(R Z6554 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3574,Z7207,Z3574,Z3574⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5101 u20 20) u84 84),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1794,(R Z5616 u106 106),Z1794,Z1794⟩,⟨Z2656,Z6784,Z2656,Z2656⟩,⟨Z3760,Z7403,Z3760,Z3760⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z5185 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1995 7),(R Z5725 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6905,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4135 u20 20) u84 84),Z7598,(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z290,(R (R (R Z4910 u20 20) u84 84) u102 102),Z7799,Z290⟩,⟨Z1381,Z5438,Z1381,Z1381⟩,⟨Z2334,Z6111,Z2334,Z2334⟩,⟨Z3388,Z7075,Z3388,Z3388⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5014 u106 106),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1640,(R Z5537 u102 102),Z1640,Z1640⟩,⟨(R Z2503 u128 128),Z6626,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3616,(R Z7252 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5119 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1828,Z5645,Z1828,Z1828⟩,⟨(R u117 Z2757 117),Z6835,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3822,Z7454,Z3822,Z3822⟩⟩,⟨⟨Z1103,Z5227,Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R (R Z5756 u106 106) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z6932,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4213 u106 106),Z7653,(R Z4213 u106 106),(R Z4213 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4251,Z7669,(R u1 Z5 1)⟩,⟨Z1110,(R Z5237 u106 106),Z1110,Z1110⟩,⟨Z2145,(R Z5763 u106 106),Z2145,Z2145⟩,⟨(R (R Z3092 u58 58) u64 64),Z6940,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4915 u20 20) u84 84),Z7808,(R (R Z298 u69 69) u102 102)⟩,⟨Z1391,(R Z5445 u107 107),Z1391,Z1391⟩,⟨(R Z2345 u125 125),(R Z6162 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,Z7086,Z3428,Z3428⟩⟩,⟨⟨(R Z621 u15 15),(R Z5021 u107 107),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1655 u128 128),(R Z5544 u106 106),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2509 57),Z6650,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,Z7267,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5126 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z5655 u102 102),Z1833,Z1833⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6844 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3833,Z7468,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z35,Z4399,(R Z7728 u116 116),Z35⟩,⟨(R u7 Z1148 7),(R Z5260 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,(R Z5795 u107 107),Z2212,Z2212⟩,⟨(R u126 Z3205 126),Z6986,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4956 u106 106),Z7831,(R u1 Z392 1)⟩,⟨Z1475,(R Z5466 u106 106),Z1475,Z1475⟩,⟨(R u126 Z2390 126),(R Z6311 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,(R Z7134 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z657,Z5046,Z657,Z657⟩,⟨(R u65 Z1704 65),Z5571,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z6724,Z2570,Z2570⟩,⟨Z3689,(R Z7288 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u26 Z884 26),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1865 u116 116),(R Z5675 u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6868,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,⟨Z3875,(R Z7524 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4547 u102 102),(R Z7749 u28 28),(R u65 Z69 65)⟩,⟨(R u121 Z1274 121),Z5285,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2256,Z5837,Z2256,Z2256⟩,⟨(R (R Z3261 u125 125) u128 128),Z7021,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4978,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1557,Z5493,Z1557,Z1557⟩,⟨(R u79 Z2431 79),Z6414,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3545,Z7166,Z3545,Z3545⟩⟩,⟨⟨Z699,(R (R Z5088 u20 20) u84 84),Z699,Z699⟩,⟨(R Z1762 u106 106),(R (R Z5599 u102 102) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2619,Z6757,Z2619,Z2619⟩,⟨Z3737,(R Z7356 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5166 u20 20) u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1937,(R (R Z5710 u102 102) u106 106),Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z6890,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4075,Z7581,Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4651,(R (R Z7768 u28 28) u116 116),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1365 u28 28),Z5424,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z6010,Z2313,Z2313⟩,⟨Z3359,Z7055,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z548 12),Z5001,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u79 Z1595 79),(R Z5523 u107 107),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2481,Z6578,Z2481,Z2481⟩,⟨Z3593,Z7222,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5623 u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R Z2662 u116 116),(R Z6791 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3776,Z7419,Z3776,Z3776⟩⟩,⟨⟨Z1079,Z5210,Z1079,Z1079⟩,⟨Z2041,(R Z5733 u102 102),Z2041,Z2041⟩,⟨(R u57 Z3021 57),Z6914,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R (R Z4155 u20 20) u84 84) u107 107),Z7613,(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4331 u106 106),(R Z7691 u28 28),(R u1 Z13 1)⟩,⟨(R Z1125 u118 118),Z5241,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2159 u58 58),(R Z5769 u106 106),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3107,Z6953,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z316 7),Z4925,Z7814,(R u7 Z316 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5452,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z6198,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3439,Z7092,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z628 79),(R Z5027 u107 107),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u1 Z1663 1),(R Z5550 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6674,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z7274,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5130 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,(R Z5661 u102 102),Z1837,Z1837⟩,⟨(R u62 Z2790 62),Z6852,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,Z7475,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4431 u106 106),(R Z7735 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5268 u106 106) u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2243,(R Z5801 u107 107),Z2243,Z2243⟩,⟨Z3211,(R Z6996 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),Z4960,(R Z7835 u116 116),(R u65 Z421 65)⟩,⟨(R Z1497 u125 125),(R Z5473 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2403,Z6334,Z2403,Z2403⟩,⟨Z3501,Z7146,Z3501,Z3501⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5059 u20 20) u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1723,Z5580,Z1723,Z1723⟩,⟨Z2579,Z6732,Z2579,Z2579⟩,⟨Z3707,Z7298,Z3707,Z3707⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1870 u116 116),Z5682,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6875,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,⟨Z3879,Z7534,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4567 u106 106),(R Z7753 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1280 121),Z5292,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2260 12),Z5846,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3322,Z7026,Z3322,Z3322⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4983,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1566,Z5508,Z1566,Z1566⟩,⟨Z2454,Z6510,Z2454,Z2454⟩,⟨Z3563,(R Z7192 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z703,(R (R (R Z5092 u20 20) u84 84) u106 106),Z703,Z703⟩,⟨Z1767,(R Z5603 u102 102),Z1767,Z1767⟩,⟨Z2629,Z6764,Z2629,Z2629⟩,⟨Z3752,(R Z7375 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5172 u20 20) u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1981 7),(R (R Z5716 u102 102) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4091,(R Z7590 u28 28),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4691,(R Z7780 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1370,Z5431,Z1370,Z1370⟩,⟨Z2320,Z6030,Z2320,Z2320⟩,⟨Z3376,Z7062,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z555 12),(R Z5005 u102 102),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1614,Z5527,Z1614,Z1614⟩,⟨Z2487,Z6603,Z2487,Z2487⟩,⟨Z3609,Z7233,Z3609,Z3609⟩⟩,⟨⟨Z772,(R (R Z5110 u20 20) u84 84),Z772,Z772⟩,⟨Z1821,Z5627,Z1821,Z1821⟩,⟨Z2669,(R Z6808 u28 28),Z2669,Z2669⟩,⟨Z3783,Z7440,Z3783,Z3783⟩⟩,⟨⟨Z1088,Z5215,Z1088,Z1088⟩,⟨(R Z2055 u56 56),(R Z5741 u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3031 57),Z6923,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4165 u20 20) u84 84),Z7631,(R (R Z4165 u20 20) u84 84),(R (R Z4165 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4347,Z7698,(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),(R Z5248 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,(R Z5778 u106 106),Z2194,Z2194⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6961 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4929,Z7820,(R u7 Z338 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5456 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2360 62),(R Z6226 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z7108 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z635,Z5034,Z635,Z635⟩,⟨(R u65 Z1689 65),(R Z5557 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6691,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3651,Z7278,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5136 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z5665 u106 106),Z1848,Z1848⟩,⟨(R (R Z2848 u53 53) u56 56),Z6858,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3861,(R Z7484 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4447,(R (R Z7739 u28 28) u116 116),(R u1 Z45 1)⟩,⟨Z1235,(R Z5272 u106 106),Z1235,Z1235⟩,⟨Z2248,(R Z5809 u107 107),Z2248,Z2248⟩,⟨(R Z3234 u64 64),Z7003,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4967,(R Z7844 u116 116),(R u65 Z428 65)⟩,⟨(R u126 Z1535 126),(R Z5479 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2409,Z6358,Z2409,Z2409⟩,⟨Z3517,Z7153,Z3517,Z3517⟩⟩,⟨⟨Z685,(R (R (R Z5063 u20 20) u84 84) u106 106),Z685,Z685⟩,⟨Z1735,(R Z5589 u107 107),Z1735,Z1735⟩,⟨(R Z2585 u58 58),Z6739,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3713,Z7303,Z3713,Z3713⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1897 u53 53),Z5688,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2941 57),(R Z6881 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3883,Z7548,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4595 u107 107),(R Z7758 u28 28),(R u12 Z156 12)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5302,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5915 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3333,Z7037,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4990,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1580,(R Z5512 u107 107),Z1580,Z1580⟩,⟨Z2463,(R Z6538 u28 28),Z2463,Z2463⟩,⟨Z3569,(R Z7200 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5096 u20 20) u84 84),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1788,(R Z5610 u106 106),Z1788,Z1788⟩,⟨Z2637,Z6774,Z2637,Z2637⟩,⟨Z3757,(R Z7390 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R Z1049 u53 53),(R (R Z5178 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1990 7),(R (R Z5720 u102 102) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6898,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4119,(R Z7594 u28 28),Z4119,Z4119⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4907 u20 20) u84 84),Z7791,Z269⟩,⟨Z1376,Z5435,Z1376,Z1376⟩,⟨Z2326,Z6074,Z2326,Z2326⟩,⟨Z3384,(R Z7072 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z564 12),(R Z5011 u102 102),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5533 u102 102) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z6615,Z2495,Z2495⟩,⟨Z3613,Z7243,Z3613,Z3613⟩⟩,⟨⟨Z778,(R (R (R Z5116 u20 20) u84 84) u102 102),Z778,Z778⟩,⟨Z1825,Z5636,Z1825,Z1825⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6816 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3799,(R Z7448 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R Z1097 u30 30),Z5222,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2086 57),(R (R Z5753 u106 106) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),Z6928,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4187 u20 20) u84 84),(R Z7645 u28 28),(R (R Z4187 u20 20) u84 84),(R (R Z4187 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4379 u102 102),Z7713,(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),Z5256,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,(R Z5789 u107 107),Z2204,Z2204⟩,⟨(R u62 Z3181 62),Z6975,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4952,Z7826,(R u7 Z342 7)⟩,⟨(R Z1469 u30 30),(R Z5462 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2367 62),Z6294,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3452,(R Z7129 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z650 u69 69),Z5040,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1698 65),Z5561,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2561,(R Z6702 u116 116),Z2561,Z2561⟩,⟨Z3666,Z7282,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5140 u20 20) u84 84) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1855,(R Z5671 u106 106),Z1855,Z1855⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6863,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3866,Z7508,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4519 u102 102) u107 107),(R Z7744 u28 28),(R u65 Z65 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5278 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u12 Z2252 12),Z5821,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3257,Z7012,Z3257,Z3257⟩⟩,⟨⟨(R u26 Z446 26),Z4971,(R Z7852 u116 116),(R u26 Z446 26)⟩,⟨(R u126 Z1546 126),Z5486,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2423 u15 15),Z6386,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3528,Z7158,Z3528,Z3528⟩⟩,⟨⟨Z691,(R (R Z5067 u20 20) u84 84),Z691,Z691⟩,⟨Z1754,Z5593,Z1754,Z1754⟩,⟨(R Z2611 u118 118),(R Z6746 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3719,Z7336,Z3719,Z3719⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1927,Z5701,Z1927,Z1927⟩,⟨(R u57 Z2945 57),Z6886,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4055,(R Z7559 u116 116),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z4623,(R Z7763 u28 28),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1358,(R Z5420 u102 102),Z1358,Z1358⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5990 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3351,Z7044,Z3351,Z3351⟩⟩,⟨⟨(R Z519 u15 15),Z4994,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1586,Z5516,Z1586,Z1586⟩,⟨(R Z2477 u64 64),(R Z6558 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3575,Z7208,Z3575,Z3575⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5102 u20 20) u84 84),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z5617 u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2658,Z6785,Z2658,Z2658⟩,⟨Z3762,Z7404,Z3762,Z3762⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z5186 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1996 7),(R Z5726 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6908,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4139 u20 20) u84 84),Z7601,(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z7801 u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨Z1384,Z5441,Z1384,Z1384⟩,⟨Z2336,Z6114,Z2336,Z2336⟩,⟨Z3390,Z7076,Z3390,Z3390⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5015 u106 106),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1643,(R Z5540 u102 102),Z1643,Z1643⟩,⟨(R Z2504 u128 128),Z6630,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3618,(R Z7253 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z800,(R (R Z5120 u20 20) u84 84),Z800,Z800⟩,⟨Z1829,Z5646,Z1829,Z1829⟩,⟨(R u117 Z2758 117),(R Z6839 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3823,Z7457,Z3823,Z3823⟩⟩,⟨⟨Z1104,Z5229,Z1104,Z1104⟩,⟨(R u121 Z2128 121),(R (R Z5759 u106 106) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3057 121),(R Z6936 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4215 u106 106),Z7656,(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4315,Z7678,(R u1 Z6 1)⟩,⟨Z1113,(R Z5238 u107 107),Z1113,Z1113⟩,⟨Z2151,(R Z5766 u106 106),Z2151,Z2151⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6942,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4916 u20 20) u84 84),Z7809,(R u7 Z306 7)⟩,⟨Z1392,Z5447,Z1392,Z1392⟩,⟨(R Z2346 u125 125),Z6178,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,Z7088,Z3430,Z3430⟩⟩,⟨⟨(R Z623 u15 15),(R Z5022 u107 107),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1656 u128 128),(R Z5545 u106 106),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2516 57),Z6654,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3633,Z7268,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5656 u102 102),Z1834,Z1834⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6845 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3835,Z7469,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4415,Z7729,(R u1 Z36 1)⟩,⟨(R u7 Z1149 7),(R Z5261 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,(R Z5796 u107 107),Z2213,Z2213⟩,⟨(R u126 Z3206 126),Z6988,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4957 u107 107),(R Z7832 u116 116),(R u1 Z398 1)⟩,⟨Z1487,(R Z5467 u106 106),Z1487,Z1487⟩,⟨(R (R Z2396 u102 102) u106 106),Z6314,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3495,(R (R Z7135 u28 28) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z663,Z5050,Z663,Z663⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨Z2572,Z6725,Z2572,Z2572⟩,⟨Z3690,Z7289,Z3690,Z3690⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5147 u20 20) u84 84) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1867 u116 116),(R Z5678 u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6869,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,⟨Z3876,(R Z7526 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4551 u102 102),(R Z7750 u28 28),(R u65 Z70 65)⟩,⟨(R u121 Z1276 121),Z5286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2257 12),Z5838,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3318,Z7023,Z3318,Z3318⟩⟩,⟨⟨(R u26 Z459 26),Z4979,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1558,Z5497,Z1558,Z1558⟩,⟨(R u79 Z2437 79),Z6435,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3546,(R Z7168 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z700,(R (R Z5089 u20 20) u84 84),Z700,Z700⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5600 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2620,Z6759,Z2620,Z2620⟩,⟨Z3738,Z7363,Z3738,Z3738⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5167 u20 20) u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1940,(R (R Z5711 u102 102) u106 106),Z1940,Z1940⟩,⟨(R u121 Z2951 121),(R Z6891 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4079 u102 102),Z7584,(R Z4079 u102 102),(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4667,Z7776,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1366 u28 28),Z5425,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2316,Z6011,Z2316,Z2316⟩,⟨Z3372,(R Z7058 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5002 u102 102) u106 106),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u79 Z1598 79),Z5524,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2482,Z6586,Z2482,Z2482⟩,⟨Z3594,Z7223,Z3594,Z3594⟩⟩,⟨⟨Z758,(R (R Z5107 u20 20) u84 84),Z758,Z758⟩,⟨Z1818,(R Z5624 u107 107),Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z6798,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3778,Z7427,Z3778,Z3778⟩⟩,⟨⟨Z1080,(R Z5211 u102 102),Z1080,Z1080⟩,⟨Z2045,(R Z5736 u102 102),Z2045,Z2045⟩,⟨(R u57 Z3022 57),Z6916,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4159 u20 20) u84 84),Z7615,(R (R Z4159 u20 20) u84 84),(R (R Z4159 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4335 u107 107),(R Z7692 u28 28),(R u1 Z14 1)⟩,⟨(R Z1126 u118 118),Z5245,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2160 u58 58),(R Z5772 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6955,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4926 u102 102),(R Z7815 u116 116),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5453,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),Z6202,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,Z7094,Z3441,Z3441⟩⟩,⟨⟨(R u79 Z629 79),(R Z5028 u107 107),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u1 Z1666 1),(R Z5551 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6682 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3645,Z7275,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5131 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,(R Z5662 u102 102),Z1838,Z1838⟩,⟨(R u62 Z2792 62),(R Z6854 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3858,(R Z7481 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4435 u107 107),(R Z7736 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5269 u106 106),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2244,(R Z5802 u107 107),Z2244,Z2244⟩,⟨Z3231,(R Z6997 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),Z4964,Z7836,(R u65 Z422 65)⟩,⟨(R Z1498 u125 125),(R Z5474 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2404,Z6338,Z2404,Z2404⟩,⟨Z3503,Z7147,Z3503,Z3503⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5060 u20 20) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1724,Z5586,Z1724,Z1724⟩,⟨(R Z2581 u58 58),Z6733,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3708,Z7299,Z3708,Z3708⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,Z5685,Z1871,Z1871⟩,⟨(R u57 Z2938 57),(R Z6876 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3880,Z7535,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4583 u106 106),(R Z7754 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1282 u90 90),Z5296,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u12 Z2261 12),Z5852,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3323,(R Z7032 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4985,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1571,Z5509,Z1571,Z1571⟩,⟨Z2455,Z6518,Z2455,Z2455⟩,⟨Z3564,Z7193,Z3564,Z3564⟩⟩,⟨⟨Z704,(R (R (R Z5093 u20 20) u84 84) u107 107),Z704,Z704⟩,⟨Z1768,(R Z5606 u102 102),Z1768,Z1768⟩,⟨Z2632,Z6771,Z2632,Z2632⟩,⟨Z3754,Z7377,Z3754,Z3754⟩⟩,⟨⟨Z1023,(R (R Z5173 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R (R Z5717 u102 102) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4095,(R Z7591 u28 28),Z4095,Z4095⟩⟩⟩,⟨⟨⟨Z247,Z4731,Z7781,Z247⟩,⟨Z1372,(R Z5432 u102 102),Z1372,Z1372⟩,⟨Z2321,Z6043,Z2321,Z2321⟩,⟨Z3378,Z7064,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z557 12),(R Z5006 u102 102),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5530,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6606,Z2489,Z2489⟩,⟨Z3610,Z7234,Z3610,Z3610⟩⟩,⟨⟨Z774,(R (R Z5113 u20 20) u84 84),Z774,Z774⟩,⟨Z1822,Z5630,Z1822,Z1822⟩,⟨Z2674,Z6811,Z2674,Z2674⟩,⟨Z3789,(R Z7444 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z1089,Z5216,Z1089,Z1089⟩,⟨(R u120 Z2073 120),(R Z5742 u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3032 57),Z6924,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4167 u20 20) u84 84),Z7636,(R (R Z4167 u20 20) u84 84),(R (R Z4167 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4367,Z7701,(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),(R Z5249 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,(R Z5781 u106 106),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6965,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4931,Z7822,(R u7 Z339 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5457 u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2362 62),Z6238,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,Z7114,Z3447,Z3447⟩⟩,⟨⟨(R u79 Z638 79),Z5035,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1692 65),(R Z5558 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6694 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3661,Z7279,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5137 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1849,(R Z5666 u106 106),Z1849,Z1849⟩,⟨(R (R Z2849 u53 53) u56 56),Z6859,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z3862,Z7485,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4463,(R Z7741 u28 28),(R u65 Z62 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5275 u106 106),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u12 Z2249 12),(R Z5810 u107 107),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3235 u64 64),Z7005,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4968 u102 102),Z7845,(R u65 Z430 65)⟩,⟨(R u126 Z1536 126),(R Z5480 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2413,(R Z6362 u28 28),Z2413,Z2413⟩,⟨Z3519,Z7154,Z3519,Z3519⟩⟩,⟨⟨Z687,(R (R (R Z5064 u20 20) u84 84) u107 107),Z687,Z687⟩,⟨Z1736,Z5590,Z1736,Z1736⟩,⟨(R Z2586 u58 58),Z6741,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3715,Z7320,Z3715,Z3715⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),Z5691,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2942 57),(R Z6883 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3885,Z7549,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4599 u107 107),(R Z7759 u28 28),(R u12 Z159 12)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5306,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5962,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3337,Z7038,Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z4991 u102 102),Z493,Z493⟩,⟨(R u79 Z1582 79),Z5513,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2467,(R Z6542 u28 28),Z2467,Z2467⟩,⟨Z3570,(R Z7205 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5097 u20 20) u84 84),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1789,(R Z5611 u106 106),Z1789,Z1789⟩,⟨Z2651,(R Z6777 u116 116),Z2651,Z2651⟩,⟨Z3758,(R Z7393 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z1054,(R (R Z5181 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u7 Z1992 7),(R (R Z5723 u102 102) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6899 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4123 u20 20) u84 84),(R (R Z7595 u28 28) u116 116),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4908 u20 20) u84 84),(R Z7792 u116 116),Z270⟩,⟨Z1377,Z5436,Z1377,Z1377⟩,⟨Z2330,Z6102,Z2330,Z2330⟩,⟨Z3385,Z7073,Z3385,Z3385⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5012 u106 106) u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1637,(R Z5534 u102 102),Z1637,Z1637⟩,⟨Z2498,Z6618,Z2498,Z2498⟩,⟨Z3614,Z7244,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1826,Z5637,Z1826,Z1826⟩,⟨(R Z2690 u20 20),Z6817,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3800,(R Z7449 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R Z1101 u30 30),Z5223,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),(R (R Z5754 u106 106) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6929,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4195,(R Z7647 u28 28),Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4383 u106 106),Z7714,(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),Z5257,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,(R Z5790 u107 107),Z2207,Z2207⟩,⟨(R u62 Z3182 62),Z6976,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4953,(R Z7828 u116 116),(R u7 Z343 7)⟩,⟨(R Z1470 u30 30),(R Z5463 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2368 62),Z6298,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3454,(R Z7130 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z652,Z5041,Z652,Z652⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2563,Z6713,Z2563,Z2563⟩,⟨Z3672,Z7283,Z3672,Z3672⟩⟩,⟨⟨Z864,(R (R (R Z5141 u20 20) u84 84) u102 102),Z864,Z864⟩,⟨Z1857,(R Z5672 u107 107),Z1857,Z1857⟩,⟨(R u120 Z2856 120),Z6864,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3868,Z7518,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4523 u102 102),(R Z7745 u28 28),(R u65 Z66 65)⟩,⟨(R u57 Z1248 57),(R Z5279 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,Z5823,Z2253,Z2253⟩,⟨(R (R Z3258 u125 125) u128 128),Z7016,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z450 26),Z4972,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1547 u90 90),Z5487,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2425 u15 15),Z6390,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3530,Z7159,Z3530,Z3530⟩⟩,⟨⟨Z692,(R (R Z5068 u20 20) u84 84),Z692,Z692⟩,⟨(R (R Z1759 u102 102) u106 106),Z5596,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6749,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3722,Z7339,Z3722,Z3722⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,Z5707,Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z6887,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4063,Z7563,Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4627,(R (R Z7764 u28 28) u116 116),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1362 u28 28),(R Z5421 u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5994,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3352,Z7045,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z531 79),Z4995,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u79 Z1589 79),Z5519,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R Z2478 u64 64),(R (R Z6562 u28 28) u116 116),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3579,Z7209,Z3579,Z3579⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5103 u20 20) u84 84),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5618 u107 107),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2659,Z6786,Z2659,Z2659⟩,⟨Z3763,Z7407,Z3763,Z3763⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5192 u20 20) u84 84),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1997 7),(R Z5730 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z6910,Z3018,Z3018⟩,⟨(R (R (R Z4145 u20 20) u84 84) u102 102),(R Z7603 u116 116),(R (R (R Z4145 u20 20) u84 84) u102 102),(R (R (R Z4145 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z4912 u20 20) u84 84) u107 107),Z7802,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1388,Z5442,Z1388,Z1388⟩,⟨Z2339,(R Z6130 u28 28),Z2339,Z2339⟩,⟨Z3424,Z7077,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z5016 u106 106),Z599,Z599⟩,⟨Z1646,(R Z5541 u102 102),Z1646,Z1646⟩,⟨(R Z2505 u128 128),Z6634,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3619,(R Z7254 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5121 u20 20) u84 84),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1830,Z5652,Z1830,Z1830⟩,⟨(R u117 Z2761 117),(R Z6840 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3824,(R Z7459 u116 116),Z3824,Z3824⟩⟩,⟨⟨Z1105,Z5233,Z1105,Z1105⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5760 u106 106) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z3059 121),Z6937,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4219 u107 107),Z7663,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4319,(R Z7683 u116 116),(R u1 Z7 1)⟩,⟨Z1114,Z5239,Z1114,Z1114⟩,⟨Z2154,(R Z5767 u106 106),Z2154,Z2154⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6946,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4919 u20 20) u84 84),(R Z7810 u116 116),(R u7 Z309 7)⟩,⟨Z1393,Z5448,Z1393,Z1393⟩,⟨(R Z2347 u125 125),Z6190,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3433,Z7090,Z3433,Z3433⟩⟩,⟨⟨(R Z625 u15 15),(R Z5023 u107 107),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1658 u128 128),(R Z5546 u106 106),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2521 57),Z6659,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3635,Z7272,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1835,(R Z5657 u102 102),Z1835,Z1835⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6849,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3837,(R Z7472 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4419,(R Z7733 u28 28),(R u1 Z37 1)⟩,⟨Z1182,(R Z5266 u102 102),Z1182,Z1182⟩,⟨Z2215,(R Z5797 u107 107),Z2215,Z2215⟩,⟨(R u126 Z3209 126),(R Z6992 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4958,Z7833,(R u65 Z415 65)⟩,⟨(R Z1495 u125 125),(R Z5468 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,Z6318,Z2401,Z2401⟩,⟨Z3498,Z7141,Z3498,Z3498⟩⟩,⟨⟨Z665,Z5056,Z665,Z665⟩,⟨Z1714,Z5576,Z1714,Z1714⟩,⟨Z2573,Z6727,Z2573,Z2573⟩,⟨Z3691,Z7293,Z3691,Z3691⟩⟩,⟨⟨Z897,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z897,Z897⟩,⟨(R Z1868 u116 116),(R Z5679 u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6872 u116 116),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,⟨Z3877,(R Z7527 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4555 u106 106) u107 107),(R Z7751 u28 28),(R u65 Z71 65)⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2258 12),Z5841,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,Z7024,Z3319,Z3319⟩⟩,⟨⟨(R u26 Z460 26),(R Z4980 u102 102),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1560,Z5498,Z1560,Z1560⟩,⟨(R u79 Z2443 79),Z6466,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3547,Z7169,Z3547,Z3547⟩⟩,⟨⟨Z701,(R (R Z5090 u20 20) u84 84),Z701,Z701⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5601 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2623,Z6760,Z2623,Z2623⟩,⟨Z3739,(R Z7368 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5170 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1945,(R (R Z5712 u102 102) u106 106),Z1945,Z1945⟩,⟨(R u121 Z2952 121),Z6892,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4083 u106 106),(R Z7588 u28 28),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4671,Z7777,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1368,Z5426,Z1368,Z1368⟩,⟨Z2318,Z6014,Z2318,Z2318⟩,⟨Z3373,Z7059,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5003 u102 102) u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1601 u87 87),Z5525,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2484,Z6590,Z2484,Z2484⟩,⟨Z3595,Z7231,Z3595,Z3595⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5108 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1819,Z5625,Z1819,Z1819⟩,⟨(R Z2664 u116 116),Z6801,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3780,Z7430,Z3780,Z3780⟩⟩,⟨⟨Z1082,(R Z5212 u106 106),Z1082,Z1082⟩,⟨Z2052,(R Z5737 u102 102),Z2052,Z2052⟩,⟨(R u57 Z3029 57),Z6920,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4161 u20 20) u84 84),Z7623,(R (R Z4161 u20 20) u84 84),(R (R Z4161 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4339,(R Z7693 u28 28),(R u1 Z15 1)⟩,⟨(R Z1127 u118 118),Z5246,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2161 u58 58),(R Z5774 u106 106),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6957 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4927 u106 106),Z7818,(R u7 Z335 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5454 u102 102) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2356 62),Z6214,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R Z7097 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z631,Z5029,Z631,Z631⟩,⟨(R u1 Z1672 1),(R Z5553 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6686,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z7276 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5132 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R (R Z5663 u106 106) u107 107),Z1845,Z1845⟩,⟨Z2825,Z6856,Z2825,Z2825⟩,⟨Z3859,Z7482,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4439,(R Z7737 u28 28),(R u1 Z42 1)⟩,⟨(R u120 Z1223 120),(R Z5270 u106 106),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2245,(R Z5805 u107 107),Z2245,Z2245⟩,⟨(R Z3232 u64 64),(R (R Z6999 u28 28) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4965,Z7837,(R u65 Z424 65)⟩,⟨(R Z1499 u125 125),(R Z5475 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2406,(R Z6342 u116 116),Z2406,Z2406⟩,⟨Z3505,Z7148,Z3505,Z3505⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5061 u20 20) u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1726,(R Z5587 u102 102),Z1726,Z1726⟩,⟨(R Z2582 u58 58),Z6734,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3710,Z7300,Z3710,Z3710⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5152 u20 20) u84 84) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,Z5686,Z1893,Z1893⟩,⟨(R u57 Z2939 57),Z6878,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3881,Z7541,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4587 u106 106),(R Z7755 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u26 Z1296 26),Z5297,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u12 Z2262 12),Z5856,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3325,Z7033,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4986,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1574 u15 15),(R Z5510 u102 102),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2459,Z6522,Z2459,Z2459⟩,⟨Z3566,Z7197,Z3566,Z3566⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5094 u20 20) u84 84),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1773,(R (R Z5608 u106 106) u107 107),Z1773,Z1773⟩,⟨Z2634,Z6772,Z2634,Z2634⟩,⟨Z3755,Z7378,Z3755,Z3755⟩⟩,⟨⟨Z1044,(R (R Z5176 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R (R Z5718 u102 102) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6896,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4099,(R Z7592 u28 28),Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4904 u20 20) u84 84),Z7783,Z267⟩,⟨Z1373,(R Z5433 u106 106),Z1373,Z1373⟩,⟨Z2323,(R Z6062 u28 28),Z2323,Z2323⟩,⟨Z3380,Z7068,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z559 12),(R Z5007 u102 102),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5531,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2491,Z6610,Z2491,Z2491⟩,⟨Z3611,Z7241,Z3611,Z3611⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5114 u20 20) u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1823,Z5632,Z1823,Z1823⟩,⟨Z2680,Z6813,Z2680,Z2680⟩,⟨Z3794,(R Z7446 u28 28),Z3794,Z3794⟩⟩,⟨⟨Z1092,Z5220,Z1092,Z1092⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z5746 u102 102),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z3033 57),Z6925,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4171 u20 20) u84 84),Z7639,(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4371,Z7708,(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),Z5251,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,(R Z5782 u106 106),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6968,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4935,Z7823,(R u7 Z340 7)⟩,⟨Z1447,(R Z5458 u102 102),Z1447,Z1447⟩,⟨(R u62 Z2364 62),Z6279,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3449,Z7124,Z3449,Z3449⟩⟩,⟨⟨(R u79 Z641 79),Z5036,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1694 65),Z5559,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6698,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3663,Z7280,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5138 u20 20) u84 84) u102 102) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,(R Z5667 u106 106),Z1851,Z1851⟩,⟨(R Z2850 u56 56),Z6860,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3863,(R Z7491 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4467,(R Z7742 u28 28),(R u65 Z63 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5276 u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2250,(R Z5816 u107 107),Z2250,Z2250⟩,⟨Z3255,Z7006,Z3255,Z3255⟩⟩,⟨⟨Z436,(R Z4969 u106 106),(R Z7846 u116 116),Z436⟩,⟨(R u126 Z1541 126),Z5481,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z6366,Z2415,Z2415⟩,⟨Z3524,(R Z7156 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z689,(R (R Z5065 u20 20) u84 84),Z689,Z689⟩,⟨Z1738,Z5591,Z1738,Z1738⟩,⟨(R (R Z2607 u116 116) u118 118),Z6743,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3716,(R Z7322 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z932,(R (R (R Z5158 u20 20) u84 84) u107 107),Z932,Z932⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5696,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u57 Z2943 57),Z6884,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3886,Z7551,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4615 u107 107),(R (R Z7761 u28 28) u116 116),(R Z164 u20 20)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5312,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5974,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3339,Z7039,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z496 12),(R Z4992 u106 106),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1583,Z5514,Z1583,Z1583⟩,⟨Z2472,(R Z6550 u28 28),Z2472,Z2472⟩,⟨Z3572,Z7206,Z3572,Z3572⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5100 u20 20) u84 84),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1790,(R Z5615 u106 106),Z1790,Z1790⟩,⟨Z2655,(R Z6783 u28 28),Z2655,Z2655⟩,⟨Z3759,Z7402,Z3759,Z3759⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5182 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1993 7),(R (R Z5724 u102 102) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6900,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R (R Z4131 u20 20) u84 84),(R Z7596 u28 28),(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z271,(R (R Z4909 u20 20) u84 84),Z7798,Z271⟩,⟨Z1378,Z5437,Z1378,Z1378⟩,⟨Z2332,Z6103,Z2332,Z2332⟩,⟨Z3386,Z7074,Z3386,Z3386⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5013 u106 106),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1638,(R Z5535 u102 102),Z1638,Z1638⟩,⟨(R Z2501 u128 128),(R Z6622 u116 116),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3615,(R Z7248 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1827,Z5642,Z1827,Z1827⟩,⟨(R (R Z2692 u20 20) u56 56),Z6825,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3821,(R Z7450 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R Z1102 u30 30),(R Z5224 u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2095 57),(R (R Z5755 u106 106) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z6931,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4199,(R Z7648 u28 28),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4387 u107 107),Z7717,(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),(R (R Z5258 u102 102) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,(R Z5791 u107 107),Z2209,Z2209⟩,⟨(R u62 Z3191 62),Z6978,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4954,Z7829,(R u7 Z344 7)⟩,⟨(R Z1471 u30 30),(R (R Z5464 u106 106) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2377 126),Z6306,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3455,(R Z7132 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z653,Z5042,Z653,Z653⟩,⟨(R u65 Z1701 65),Z5566,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2566,Z6715,Z2566,Z2566⟩,⟨Z3675,(R Z7285 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1859,(R Z5673 u107 107),Z1859,Z1859⟩,⟨(R u117 Z2862 117),Z6865,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3873,(R Z7522 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4527 u102 102),(R (R Z7746 u28 28) u116 116),(R u65 Z67 65)⟩,⟨(R u57 Z1253 57),(R Z5283 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2254,Z5826,Z2254,Z2254⟩,⟨(R (R Z3259 u125 125) u128 128),Z7018,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4973,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1553,Z5488,Z1553,Z1553⟩,⟨(R Z2426 u15 15),(R Z6394 u116 116),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3531,Z7164,Z3531,Z3531⟩⟩,⟨⟨Z693,(R (R Z5071 u20 20) u84 84),Z693,Z693⟩,⟨(R (R Z1760 u102 102) u106 106),Z5597,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2613,(R Z6754 u28 28),Z2613,Z2613⟩,⟨Z3733,Z7342,Z3733,Z3733⟩⟩,⟨⟨Z943,(R (R (R Z5164 u20 20) u84 84) u107 107),Z943,Z943⟩,⟨Z1931,(R (R (R Z5708 u102 102) u106 106) u107 107),Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z6888,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4067,(R Z7568 u28 28),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4643,(R Z7765 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1363 u28 28),(R Z5422 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨Z3353,Z7048,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4996,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u79 Z1591 79),(R Z5521 u102 102),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2479 u64 64),Z6570,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3589,Z7211,Z3589,Z3589⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R (R Z5104 u20 20) u84 84) u102 102),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5619 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R Z2660 u116 116),Z6788,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3764,(R Z7413 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z1076,Z5208,Z1076,Z1076⟩,⟨Z2030,(R Z5731 u102 102),Z2030,Z2030⟩,⟨(R u57 Z3019 57),Z6911,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4147 u20 20) u84 84) u102 102),Z7605,(R (R (R Z4147 u20 20) u84 84) u102 102),(R (R (R Z4147 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4913 u20 20) u84 84),Z7803,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1389,(R Z5443 u102 102),Z1389,Z1389⟩,⟨(R Z2342 u125 125),(R Z6131 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,Z7078,Z3425,Z3425⟩⟩,⟨⟨Z609,(R Z5019 u106 106),Z609,Z609⟩,⟨Z1649,(R (R Z5542 u106 106) u107 107),Z1649,Z1649⟩,⟨(R Z2506 u128 128),Z6638,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3620,Z7261,Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R Z5122 u20 20) u84 84),Z811,Z811⟩,⟨Z1831,(R (R Z5653 u102 102) u106 106),Z1831,Z1831⟩,⟨(R u117 Z2764 117),(R Z6841 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3825,Z7461,Z3825,Z3825⟩⟩,⟨⟨Z1107,Z5234,Z1107,Z1107⟩,⟨Z2141,(R Z5761 u106 106),Z2141,Z2141⟩,⟨(R Z3069 u107 107),Z6938,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨Z4221,Z7667,Z4221,Z4221⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29343 ok29343)
