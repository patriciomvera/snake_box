import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s38370 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 6272613642368306118676) (lf 90117)) (node (lf 1368103) (lf 1053958868151468056) (lf 1368103) (lf 1368103)) (node (lf 1654980) (lf 109956934729780) (lf 1654980) (lf 1654980)) (node (lf 140203773485231) (lf 1130514567077117972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 109960827576452) (lf 15301640203) (lf 8191093047033168429088) (lf 109960827576452)) (node (lf 12819226795) (lf 105565599039546) (lf 12819226795) (lf 12819226795)) (node (lf 7986733143) (lf 1053944574500454458) (lf 7986733143) (lf 7986733143)) (node (lf 1007723) (lf 134701180911652) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 1053944576446644282) (lf 999917876880851032) (lf 10403111059)) (node (lf 9224227824150619963546) (lf 139653681234026) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701903) (lf 8634058127770183745620) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 5903588682303826657288) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 11543085080) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 125351171489832) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099005867796758692) (lf 1130480481410842632) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162439) (lf 1071957875511640072) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138823) (lf 3539325) (lf 882806691967041556) (lf 1138823)) (node (lf 1400875) (lf 1117015860944044056) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 125351037157428) (lf 14966972619) (lf 14966972619)) (node (lf 2056437) (lf 134702523662358) (lf 2056437) (lf 2056437))) (node (node (lf 11610988677) (lf 9060401192) (lf 999887084515360800) (lf 11610988677)) (node (lf 1532083) (lf 125357211287616) (lf 1532083) (lf 1532083)) (node (lf 66526963769429) (lf 105559962075200) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529118) (lf 1130511269750145062) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 116558232961156) (lf 954873081225707592) (lf 1071975465952673872) (lf 116558232961156)) (node (lf 11732696719620923834398) (lf 123151745187880) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9371954918371161129118) (lf 1053962166686400598) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227941) (lf 8559955857719852957704) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293657) (lf 102258474024984) (lf 53330676293657) (lf 53330676293657)) (node (lf 5839118409) (lf 1144008871808237612) (lf 5839118409) (lf 5839118409)) (node (lf 57731273269289) (lf 1103486371437723656) (lf 57731273269289) (lf 57731273269289)) (node (lf 3473749) (lf 8781623031379431981064) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409392645) (lf 9060122648) (lf 720658409120333846) (lf 1409392645)) (node (lf 8633913991695816810634) (lf 14630469672) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14698586323) (lf 139646433280052) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 1130511268944838682) (lf 991349) (lf 991349))) (node (node (lf 1433739) (lf 1008900883591462956) (lf 7969876235535350530084) (lf 1433739)) (node (lf 12416508055) (lf 123159530176596) (lf 12416508055) (lf 12416508055)) (node (lf 136354476007636) (lf 9371900862525073948744) (lf 136354476007636) (lf 136354476007636)) (node (lf 3252619) (lf 1130534359763107882) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233367) (lf 1144030862645379156) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581121) (lf 981890277923356712) (lf 1581121) (lf 1581121)) (node (lf 123709958062240) (lf 8412724223781565628506) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326251) (lf 6051252706886319079432) (lf 3326251) (lf 3326251))) (node (node (lf 3422855203) (lf 109955995041816) (lf 3422855203) (lf 3422855203)) (node (lf 5973286921) (lf 8634031084182186917932) (lf 5973286921) (lf 5973286921)) (node (lf 109412288176133265261609034) (lf 1130488178260787212) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 8781316788803793485836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 1105972) (lf 999900282413105174) (lf 7231862348606289805445)) (node (lf 11611185293) (lf 11543560236) (lf 11611185293) (lf 11611185293)) (node (lf 102762974708232082422267924) (lf 981886979388653626) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089207) (lf 134700912476192) (lf 2089207) (lf 2089207))) (node (node (lf 9731940489) (lf 125353386082356) (lf 1071957877524906022) (lf 9731940489)) (node (lf 1531963) (lf 128657491050586) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 9150611991234194735176) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 1130534361105285182) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 1026943869403299936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 614467) (lf 1026937269984591912) (lf 614467) (lf 614467)) (node (lf 59930430971973) (lf 9371972933313251541088) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211583) (lf 8191093033839028895752) (lf 3211583) (lf 3211583))) (node (node (lf 55528894275619) (lf 1008911876090232856) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 9150638997438796218412) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1130525561656688652) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 101164465651724) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 8191075026037589147668) (lf 155659)) (node (lf 1324114368224616482) (lf 123151745466392) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1605772) (lf 109958008471604) (lf 1605772) (lf 1605772)) (node (lf 1007735) (lf 1103500665894404116) (lf 1007735) (lf 1007735))) (node (node (lf 352267) (lf 15704342539) (lf 7969741125347505913888) (lf 352267)) (node (lf 16040583343) (lf 119859250413626) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 9372062984415078187066) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 1130525563267301412) (lf 2056427) (lf 2056427))) (node (node (lf 14161240211) (lf 1144016568389681163) (lf 882809985938522174) (lf 14161240211)) (node (lf 12685107373) (lf 954857684640038952) (lf 12685107373) (lf 12685107373)) (node (lf 105785658228184424664121374) (lf 9150593983432754987092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490073) (lf 8559919828922833928200) (lf 3490073) (lf 3490073))) (node (node (lf 10805829787) (lf 13422362648) (lf 10805829787) (lf 10805829787)) (node (lf 14295834821) (lf 136347495743528) (lf 14295834821) (lf 14295834821)) (node (lf 7449927779) (lf 1130484879457419272) (lf 7449927779) (lf 7449927779)) (node (lf 3293511) (lf 882780299124572168) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 3441023) (lf 855765298430066708) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1144039658134208536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 1008926169741606964) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056439) (lf 1130514567211335702) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 123154362794024) (lf 828753601907441700) (lf 647185)) (node (lf 12550824083) (lf 139650862661696) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 8634058116775067467840) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310388927) (lf 1103509463195516966) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47830836387863) (lf 1026930675263766600) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575583) (lf 139646432870440) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051161) (lf 123152148201558) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260711) (lf 828744803935240200) (lf 3260711) (lf 3260711))) (node (node (lf 87046201075363972919787536) (lf 94561490010136) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1468229558850879554) (lf 8412580083304722071596) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 66527500509225) (lf 1103500665089097736) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424599) (lf 5903624713299868942348) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630683653) (lf 116557292929048) (lf 8781370837496880168982) (lf 4630683653)) (node (lf 24741897609229) (lf 15704342568) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 8043645209526441345082) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 1130525562596212762) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 102258474123275) (lf 8191327236412815376420) (lf 1695879)) (node (lf 12819161239) (lf 136353669906516) (lf 12819161239) (lf 12819161239)) (node (lf 1794139) (lf 109958008586312) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 16845832272) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 125351037157387) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575613) (lf 1116998268757737512) (lf 12953575613) (lf 12953575613)) (node (lf 6913040483) (lf 9371954915616207143002) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 7010483398720960593928) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 128649974415384) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 1144008871808516140) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 1130493675819008012) (lf 131407411962059) (lf 131407411962059)) (node (lf 3490145) (lf 6272586616372495335436) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 12886007872) (lf 1044917583902015510) (lf 1122313)) (node (lf 1433647) (lf 12482723892) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 1144016568389910586) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264583256) (lf 1130522264463933472) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187977) (lf 136348502523956) (lf 8191327237512327004198) (lf 1187977)) (node (lf 11585104751532957843482) (lf 15033221216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1126021967331803290) (lf 9150639012831959007304) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211535) (lf 138002265931850) (lf 3211535) (lf 3211535))) (node (node (lf 837756402512576650) (lf 1053965465221333003) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235326147) (lf 1144030862041055272) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280644) (lf 9150639026026098540640) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326271) (lf 747672310303211528) (lf 3326271) (lf 3326271))) (node (node (lf 55528894308389) (lf 981894675969933336) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175328519692063694858) (lf 102260353220660) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 69826438324271) (lf 1130485979774369812) (lf 69826438324271) (lf 69826438324271)) (node (lf 3457387) (lf 5903633724897170210836) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 738671708118220820) (lf 548883)) (node (lf 22542605918217) (lf 139646433148952) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 981901273039798324) (lf 6376005711) (lf 6376005711)) (node (lf 1007715) (lf 1130534358286712852) (lf 1007715) (lf 1007715))) (node (node (lf 1400971) (lf 17046683659) (lf 101165807829024) (lf 1400971)) (node (lf 1581229) (lf 128655343566906) (lf 1581229) (lf 1581229)) (node (lf 48934106603545) (lf 8633977051981774651456) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007709) (lf 1103512761596231716) (lf 1007709) (lf 1007709))) (node (node (lf 46732801122323) (lf 981890280943468608) (lf 972885277557784644) (lf 46732801122323)) (node (lf 35738356244527) (lf 1053936877918584872) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195679) (lf 9150611997831264501844) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 6124985639985762959368) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 15033171992) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 900814488306352172) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798631) (lf 1130491476527284232) (lf 7986798631) (lf 7986798631)) (node (lf 3342667) (lf 909801896888844296) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 9060024331) (lf 999880487445594132) (lf 1597587)) (node (lf 102815948431523) (lf 1144042956669141016) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502259728) (lf 1144034160575987764) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056419) (lf 1130531059885998102) (lf 2056419) (lf 2056419))) (node (node (lf 647215) (lf 136348502523944) (lf 7453250307880231714852) (lf 647215)) (node (lf 11363716796102272647188) (lf 123158724870216) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426767385) (lf 8634103152771341254720) (lf 66526426767385) (lf 66526426767385)) (node (lf 1148555360443678910) (lf 1130507971483648042) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1252047977422454807) (lf 1144024265575612488) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325103) (lf 102260353220648) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 125351171489878) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408169) (lf 7969669054559328321544) (lf 3408169) (lf 3408169))) (node (node (lf 123156108132496) (lf 94563771711512) (lf 123156108132496) (lf 123156108132496)) (node (lf 5436416069) (lf 900814489246040108) (lf 5436416069) (lf 5436416069)) (node (lf 15638241481) (lf 1103509461182251016) (lf 15638241481) (lf 15638241481)) (node (lf 3359067) (lf 828743704692031500) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 9060532248) (lf 8191093041535610290198) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 102266124582956) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132995625029) (lf 7822320309438543102010) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523817079) (lf 1130493677161185312) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 116557292929076) (lf 7969759143044550311974) (lf 7600842271574581133446)) (node (lf 855785096216887446) (lf 15301640278) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232909840411) (lf 981894676775387208) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 134705745166440) (lf 3383707) (lf 3383707))) (node (node (lf 10330573015638421438472) (lf 1008926172627337306) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953559225) (lf 1026930672914726952) (lf 12953559225) (lf 12953559225)) (node (lf 15772459235) (lf 1053962166686498906) (lf 15772459235) (lf 15772459235)) (node (lf 3424565) (lf 8191075019440519381000) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 981886979388424216) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906181) (lf 9371927868729675431980) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126030764498763978) (lf 1130496974353940492) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3391845) (lf 6272631652368769122316) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205143287027277828) (lf 14228185172) (lf 7453223280784909303834) (lf 9740205143287027277828)) (node (lf 4228243495) (lf 704564) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109332) (lf 8634058113476532584506) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775325369) (lf 1130534359092019232) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812111379) (lf 864793392096739386) (lf 909820588586516522) (lf 1812111379)) (node (lf 103916399648939) (lf 15301656676) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869909) (lf 1008922871206690900) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 138003608223824) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 1053967664244621323) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734143692867) (lf 6845808680) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076773038304034852) (lf 1144039658134224996) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440961) (lf 7453250292487068925960) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565667) (lf 1053952271081603096) (lf 125905692565667) (lf 125905692565667)) (node (lf 15772278987) (lf 1116994970222805044) (lf 15772278987) (lf 15772278987)) (node (lf 13503584176538181550126) (lf 1103472078591655956) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3285391) (lf 7231799298206673846292) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 828753600833699860) (lf 1138821)) (node (lf 1333122667058085924) (lf 1144034160575987736) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 7449731147) (lf 1053958868151468084) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 1130491477466808342) (lf 811059) (lf 811059))) (node (node (lf 1206973497100812292) (lf 105562176487464) (lf 882793493264105504) (lf 1206973497100812292)) (node (lf 1466419) (lf 116561118134336) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 9150539929242110165056) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007229) (lf 134702523793446) (lf 2007229) (lf 2007229))) (node (node (lf 10000416900) (lf 1053947874981527616) (lf 8560289157077627813956) (lf 10000416900)) (node (lf 69823216705583) (lf 109955995041832) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612319) (lf 9372062998708729348180) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178785) (lf 7453151213295266594824) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 16643981336) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1008900880973856812) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 1103475376321282056) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342673) (lf 999873890375827464) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 1105944) (lf 6051252714582900473878) (lf 872488965)) (node (lf 129205167055019) (lf 12885426216) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704933395) (lf 125351171489844) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 1130494776270176282) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 94561490010123) (lf 999900283352629284) (lf 1302673)) (node (lf 12416606359) (lf 136352864600136) (lf 12416606359) (lf 12416606359)) (node (lf 136903762026697) (lf 8412670170690432434248) (lf 136903762026697) (lf 136903762026697)) (node (lf 3187075) (lf 134701583564842) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768341) (lf 1026937269984591883) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866527) (lf 1116994970222805032) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738332016672) (lf 139646433280086) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195179) (lf 828747002958528520) (lf 3195179) (lf 3195179))) (node (node (lf 123158188531856) (lf 1053936877918584856) (lf 123158188531856) (lf 123158188531856)) (node (lf 5973352521) (lf 9150485875051465343020) (lf 5973352521) (lf 5973352521)) (node (lf 1925227) (lf 1103463281961631756) (lf 1925227) (lf 1925227)) (node (lf 3490139) (lf 666609716033650700) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 1105960) (lf 8191102048734865047574) (lf 13221601413)) (node (lf 11611234445) (lf 11543429164) (lf 11611234445) (lf 11611234445)) (node (lf 48933972254741) (lf 9150485882748046737466) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 138001058627616) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957261) (lf 119855827861556) (lf 101166210482214) (lf 5435957261)) (node (lf 1107989974287171734) (lf 17046683734) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 104576584825608357357895706) (lf 1008916274539659336) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 138001460625470) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707987) (lf 1053962168901124186) (lf 50031738707987) (lf 50031738707987)) (node (lf 869299194305118368) (lf 1144024264971190312) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15772442787) (lf 9372063002007264231514) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 7010501413119470108680) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 900825483422728216) (lf 15235113123) (lf 15235113123)) (node (lf 127557845983428) (lf 9371954890327439704108) (lf 127557845983428) (lf 127557845983428)) (node (lf 7315742821) (lf 1130514566540247052) (lf 7315742821) (lf 7315742821)) (node (lf 3539301) (lf 8560027917512914272268) (lf 3539301) (lf 3539301)))) (node (node (node (lf 900799099506311300) (lf 14630469643) (lf 1044919782925271066) (lf 900799099506311300)) (node (lf 1433767) (lf 835636) (lf 1433767) (lf 1433767)) (node (lf 52232775720983) (lf 9150593969139103825978) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531563521802424) (lf 101166076616740) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 981886979388424203) (lf 118759604551760) (lf 10134659219)) (node (lf 105015911211163) (lf 15704342630) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 1117009263874195540) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 1103509466953613406) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 139646433280011) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 1026943867054456872) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474179749) (lf 1144050653250650214) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 101164197216264) (lf 3178821) (lf 3178821))) (node (node (lf 1026915284114751620) (lf 981901273039798296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314800843) (lf 105559961894964) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 138001058529300) (lf 16040943791) (lf 16040943791)) (node (lf 3359091) (lf 8559964871516177481748) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 828750302298767380) (lf 155653)) (node (lf 56627600613411) (lf 1117009263874179096) (lf 56627600613411) (lf 56627600613411)) (node (lf 13557596300) (lf 981894675969933364) (lf 13557596300) (lf 13557596300)) (node (lf 1144045712696787118) (lf 81371712847892) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1138699) (lf 1106022) (lf 8560027928508030550048) (lf 1138699)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (node (lf 6376054807) (lf 1144016568390041658) (lf 6376054807) (lf 6376054807)) (node (lf 1007707) (lf 137999715794980) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 1053944574500093963) (lf 1044953873154637912) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 139654620758136) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701855) (lf 9150566961834990714964) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 6051162634893771505672) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 426008) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 1053967664244621352) (lf 14295802051) (lf 14295802051)) (node (lf 7449944167) (lf 666607519493423112) (lf 7449944167) (lf 7449944167)) (node (lf 3211591) (lf 855758701360300040) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 3359103) (lf 101165002522644) (lf 1204359)) (node (lf 58827831877675) (lf 1144037459110920216) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 6845808692) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 138001058545686) (lf 2007267) (lf 2007267))) (node (node (lf 774698310208405636) (lf 5771689995) (lf 1044923081460154400) (lf 774698310208405636)) (node (lf 1466531) (lf 12885737536) (lf 1466531) (lf 1466531)) (node (lf 53332287332377) (lf 1053947873035206720) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902529086) (lf 1130514568285077542) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14228299908) (lf 109960223178824) (lf 1044957166320730192) (lf 14228299908)) (node (lf 11732696719070832476190) (lf 6845530152) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1144037465621381278) (lf 1117012562409111638) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162407) (lf 8781316786604770230280) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293649) (lf 109955994943512) (lf 53330676293649) (lf 53330676293649)) (node (lf 6912925769) (lf 8043618180232095678508) (lf 6912925769) (lf 6912925769)) (node (lf 66527500738633) (lf 1130507969201946632) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 8560289124092278980616) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 102263641554968) (lf 7969714098252183502870) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 15033172008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916739) (lf 1117021358502264884) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 1130514567479771162) (lf 958565) (lf 958565))) (node (node (lf 1695883) (lf 1008900880973791243) (lf 972867685371740196) (lf 1695883)) (node (lf 16577405095) (lf 125358553464916) (lf 16577405095) (lf 16577405095)) (node (lf 136354006204616) (lf 981894675970048072) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293443) (lf 138001461477438) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346057) (lf 119855827861590) (lf 48929945346057) (lf 48929945346057)) (node (lf 21475369022) (lf 1008911876090232872) (lf 21475369022) (lf 21475369022)) (node (lf 15101313184) (lf 1008926170144309338) (lf 15101313184) (lf 15101313184)) (node (lf 3375405) (lf 6125039683181291503624) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 116553870114840) (lf 2886000675) (lf 2886000675)) (node (lf 7047028745) (lf 9150539918246993887276) (lf 7047028745) (lf 7047028745)) (node (lf 109412288176133265261609002) (lf 1103469879031496716) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342687) (lf 5903633720499123699724) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122439) (lf 425995) (lf 882787995705966614) (lf 1122439)) (node (lf 12684992653) (lf 128654404042796) (lf 12684992653) (lf 12684992653)) (node (lf 102762974726246480931749908) (lf 1008908577555529786) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 137999447359520) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 125351036878859) (lf 7969876236634862157862) (lf 10805715085)) (node (lf 34638576050203) (lf 136354072559706) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 9371972920119112007752) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 1130522266879852612) (lf 3244301) (lf 3244301))) (node (node (lf 120407194820755) (lf 1026943867054456843) (lf 120407194820755) (lf 120407194820755)) (node (lf 811075) (lf 116555078336552) (lf 811075) (lf 811075)) (node (lf 59930430971941) (lf 1053965465221382240) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244351) (lf 8560027915313891016712) (lf 3244351) (lf 3244351))) (node (node (lf 29140078370853) (lf 1053947873035026456) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979607107) (lf 9371999926323713490988) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 1103509461450686476) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359083) (lf 1044936278015803404) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3473785) (lf 8560009907512451268628) (lf 286731)) (node (lf 1324114368627277863) (lf 125351037157400) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 1695823) (lf 1117002666804314164) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 972858891627593748) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 16644104312) (lf 8191102054232423186464) (lf 614411)) (node (lf 1433773) (lf 123157785346106) (lf 1433773) (lf 1433773)) (node (lf 53332287348821) (lf 7822320312737077985344) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056411) (lf 1103509463061299236) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 900825487650652224) (lf 7969876249829001691198) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 94563771711528) (lf 12953559213) (lf 12953559213)) (node (lf 105785658223678075989245982) (lf 9371954912317672259668) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522841) (lf 5534689829625983565832) (lf 3522841) (lf 3522841))) (node (node (lf 10805829783) (lf 14227767320) (lf 10805829783) (lf 10805829783)) (node (lf 15369576645) (lf 139646433280040) (lf 15369576645) (lf 15369576645)) (node (lf 6913024039) (lf 1130485978969063432) (lf 6913024039) (lf 6913024039)) (node (lf 3342663) (lf 7969876220142187741192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 3506559) (lf 8560145015501272629268) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 128649974824984) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632502259728) (lf 1026940568519524404) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 137998776270870) (lf 2023651) (lf 2023651))) (node (node (lf 385035) (lf 123151745089547) (lf 747687703466000420) (lf 385035)) (node (lf 29140480991253) (lf 116561655005256) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 9150566950839874437184) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310257855) (lf 1130531060959739942) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1252017190694215698) (lf 109960223309896) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 17114341567) (lf 864793387331960872) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051105) (lf 1053965465221333078) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309863) (lf 7010438362724686807048) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454623) (lf 837764092583575576) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468229559387799624) (lf 8633941012189639344172) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 13282196222757368004680) (lf 1130522262853320712) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490135) (lf 6051198665889813790732) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 9060401176) (lf 6125057705276382412822) (lf 4630814725)) (node (lf 59926403915789) (lf 16643981352) (lf 59926403915789) (lf 59926403915789)) (node (lf 981901281160872082) (lf 8412580091001303466042) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007269) (lf 1130531060154433562) (lf 2007269) (lf 2007269))) (node (node (lf 1433759) (lf 105562176487476) (lf 8560262117887677497380) (lf 1433759)) (node (lf 16577454247) (lf 139652204838996) (lf 16577454247) (lf 16577454247)) (node (lf 52233044189211) (lf 1053952271081717832) (lf 52233044189211) (lf 52233044189211)) (node (lf 3416479) (lf 134704671424600) (lf 3416479) (lf 3416479))) (node (node (lf 48930482233353) (lf 136348502523990) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575609) (lf 954873077803057192) (lf 12953575609) (lf 12953575609)) (node (lf 7181475939) (lf 8634103167064992415834) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 7231844327605877866504) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 136347495333912) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 8265123224305089069100) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962027) (lf 1103473177566429196) (lf 131407411962027) (lf 131407411962027)) (node (lf 3514795) (lf 828747003226963980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666230281) (lf 12885426187) (lf 8191327228716233981974) (lf 22541666230281)) (node (lf 3154468903) (lf 12885426228) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 8265123232001670463546) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988130267224) (lf 1130525562998865952) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1319057) (lf 136348770959412) (lf 8560262118987189125158) (lf 1319057)) (node (lf 11585104749883086422042) (lf 128657893703776) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1126020317460381850) (lf 9371999941716876279880) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244303) (lf 1130525565817438282) (lf 3244303) (lf 3244303))) (node (node (lf 981871590588432522) (lf 1117015861950873696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 119852807929896) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 9371999954911015813216) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 7969741112153366380552) (lf 3350935) (lf 3350935))) (node (node (lf 55528894341157) (lf 1008916274136809496) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 981886979388424244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291535) (lf 1130488178797658132) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539307) (lf 6124994653782087483412) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548899) (lf 3219847) (lf 7969732111551181389844) (lf 548899)) (node (lf 57727112241189) (lf 1008926169741606936) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747535) (lf 1008922871206674484) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 1130488178931875862) (lf 1007699) (lf 1007699))) (node (node (lf 1663115) (lf 94560953106443) (lf 972878685319921696) (lf 1663115)) (node (lf 1417361) (lf 136351925076026) (lf 1417361) (lf 1417361)) (node (lf 53332287348809) (lf 8043735284817523802176) (lf 53332287348809) (lf 53332287348809)) (node (lf 893021) (lf 1130534359360454692) (lf 893021) (lf 893021))) (node (node (lf 29138736029701) (lf 1008911878707740736) (lf 999906875724660804) (lf 29138736029701)) (node (lf 69823350956091) (lf 1116987273641295912) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862863) (lf 9371972926716181774420) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 828743704423596040) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 15301640216) (lf 12819095707) (lf 12819095707)) (node (lf 15369674949) (lf 954857684640104492) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798886) (lf 1103472077786349576) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 7969903241739952013320) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 105562176487435) (lf 1044916484390387732) (lf 1597603)) (node (lf 129204227498147) (lf 11543085096) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728595) (lf 1026943867054456884) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403))) (node (node (lf 9961593105864873607178) (lf 139647037456424) (lf 882806693040783396) (lf 9961593105864873607178)) (node (lf 1387172460461588500) (lf 125357748158536) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 103971162662587912732344344) (lf 9371972915721065496640) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1148555360443547838) (lf 1130511270018580522) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1252047977422446610) (lf 1144024264971190283) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819325087) (lf 981886979388424232) (lf 12819325087) (lf 12819325087)) (node (lf 53332287299617) (lf 1053967664244621398) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457321) (lf 8191029983444245594120) (lf 3457321) (lf 3457321))) (node (node (lf 123158188531870) (lf 1008900880973791256) (lf 123158188531870) (lf 123158188531870)) (node (lf 5973286981) (lf 8043681230626878980140) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899593) (lf 1044909888595886088) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 7010429357724455305228) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 128649974185995) (lf 8560027923010472411158) (lf 13221568645)) (node (lf 1351139264859242508) (lf 105564659515436) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 51132995624981) (lf 8043681238323460374586) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 1130494776672829472) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 116553870114827) (lf 855785095410728998) (lf 1187857)) (node (lf 1107989974287270054) (lf 835670) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 50033349713947) (lf 8634058121173113978952) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 138004682702958) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1026940568519524363) (lf 1269787) (lf 1269787)) (node (lf 106115557171361) (lf 109958008471592) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 1144034160576086106) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 8560009900915381501960) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 102261426962456) (lf 12013854883) (lf 12013854883)) (node (lf 119310502109321) (lf 8412724198492798189612) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126030764498763946) (lf 134702523580428) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3424613) (lf 828752500785184780) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205152083120300036) (lf 14227767307) (lf 828753601236353050) (lf 9740205152083120300036)) (node (lf 7449468967) (lf 14630469684) (lf 7449468967) (lf 7449468967)) (node (lf 1098995421161226388) (lf 9150566947541339553850) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136904835801273) (lf 1130494776941264932) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812127763) (lf 900822189115768890) (lf 107764488208452) (lf 1812127763)) (node (lf 103916399648923) (lf 128658162139236) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321749) (lf 1026937269984608340) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 134705744511056) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 1117018060974129252) (lf 1302559) (lf 1302559)) (node (lf 55530236715075) (lf 136347495612456) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108474425541) (lf 9150639028225121796196) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506497) (lf 8781415865796572561416) (lf 3506497) (lf 3506497))) (node (node (lf 125905692565637) (lf 1117002666804314136) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698504387) (lf 900825483422728244) (lf 14698504387) (lf 14698504387)) (node (lf 110621361574202983892762670) (lf 738671711003901972) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3309935) (lf 675621313334919188) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 747678907372978196) (lf 1204357)) (node (lf 10920940888539839889416) (lf 1026943867054456856) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 778319) (lf 1117009263874179124) (lf 778319) (lf 778319)) (node (lf 679987) (lf 1130493676490096662) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 109960223064104) (lf 8191237162221244547104) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 12885606464) (lf 3959857203) (lf 3959857203)) (node (lf 48934106505241) (lf 9371900858127027437632) (lf 48934106505241) (lf 48934106505241)) (node (lf 16779215036) (lf 101166210834470) (lf 16779215036) (lf 16779215036))) (node (node (lf 116558232961156) (lf 1116998269764829248) (lf 999910174259544138) (lf 116558232961156)) (node (lf 69823216705567) (lf 116553870114856) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144037465621479630) (lf 1008926169741606998) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211553) (lf 666607517010395144) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 17046683672) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 1026915279751774252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498665) (lf 1130496974085505032) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375445) (lf 1044909887320621064) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409359877) (lf 196619) (lf 6125039690877872898070) (lf 1409359877)) (node (lf 129205167022243) (lf 13422362664) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 1053967664244621364) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1130496975293464602) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 837764092583575563) (lf 1044936279626416164) (lf 1433745)) (node (lf 12819308711) (lf 139651399532616) (lf 12819308711) (lf 12819308711)) (node (lf 136904298930377) (lf 954873079011115080) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 138000118448170) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 116557293076564) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 1144016568389681192) (lf 17114325167) (lf 17114325167)) (node (lf 12986944727638820388896) (lf 1117021358502264918) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244331) (lf 693629114774667272) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 1116987273641295896) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 954857684774584364) (lf 7047094345) (lf 7047094345)) (node (lf 61030211084363) (lf 1130484879725854732) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539291) (lf 7969660049559096819724) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 327691) (lf 7453250300183650320406) (lf 11074183301)) (node (lf 103915460059301) (lf 119858310889516) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995510293) (lf 9371846811632964010042) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 1130507970812559392) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 119852807651339) (lf 972878685722574886) (lf 2214731785)) (node (lf 1107989973884518550) (lf 123159932829786) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 104576584816600607743361050) (lf 8634085142770878251080) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 1130525565012131902) (lf 3293449) (lf 3293449))) (node (node (lf 10404224882845061103626) (lf 1117012563684425818) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1597507) (lf 116554004594728) (lf 1597507) (lf 1597507)) (node (lf 1053967672365564066) (lf 1026943867188707424) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3391803) (lf 7231862342004387381256) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 954868679756480536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118760746287240) (lf 8634103141776224976940) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315742765) (lf 134699570298892) (lf 7315742765) (lf 7315742765)) (node (lf 3359079) (lf 8781388846397831544844) (lf 3359079) (lf 3359079)))) (node (node (node (lf 900799099506311300) (lf 15033491552) (lf 6125057710773940551712) (lf 900799099506311300)) (node (lf 1564847) (lf 15704342580) (lf 1564847) (lf 1564847)) (node (lf 5973401623) (lf 9371954898024021098554) (lf 5973401623) (lf 5973401623)) (node (lf 1121530463204868280) (lf 1103486373316771876) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10403094675) (lf 981886982677020730) (lf 122058139484240) (lf 10403094675)) (node (lf 102816351084699) (lf 16643981414) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 1144030862041071700) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 1130531064717836382) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 1144042956669141003) (lf 6375612447) (lf 6375612447)) (node (lf 11953868501719538221060) (lf 123152148201512) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099005867797004484) (lf 9372063010803357253738) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3195205) (lf 972878683709308936) (lf 3195205) (lf 3195205))) (node (node (lf 125355399856260) (lf 1008922871206674456) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314768067) (lf 1053947873035026484) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114718415) (lf 1103486372243030036) (lf 17114718415) (lf 17114718415)) (node (lf 3391859) (lf 7453178241490100633620) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 720657309608706068) (lf 286725)) (node (lf 1324083581899038754) (lf 1144030862041055256) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1654924) (lf 1008916274136809524) (lf 1654924) (lf 1654924)) (node (lf 1958121) (lf 81372115501076) (lf 1958121) (lf 1958121))) (node (node (lf 106507) (lf 835595) (lf 828753601639006240) (lf 106507)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (node (lf 7986667543) (lf 9150639005135377612858) (lf 7986667543) (lf 7986667543)) (node (lf 1007675) (lf 1103500666968145956) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 1116994971229945914) (lf 1071975470918910040) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 837764092583575592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 8412724220483030745172) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408153) (lf 6124949611188743929864) (lf 3408153) (lf 3408153))) (node (node (lf 6375596055) (lf 12482723864) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 1117018059967332392) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616103) (lf 1103463281693196296) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 7969849198544423469064) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 3383707) (lf 972878684514615316) (lf 1335431)) (node (lf 58827831894059) (lf 125351171489816) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 136347495612468) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 1130507970141470742) (lf 2007251) (lf 2007251))) (node (node (lf 139275) (lf 119852807553035) (lf 8191327234213792120864) (lf 139275)) (node (lf 1466515) (lf 128655746220096) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 8412697187890150195264) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902398014) (lf 137999850012710) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 981894678989979720) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 128649974415400) (lf 12953575611) (lf 12953575611)) (node (lf 1144036915530023070) (lf 1144034160575987798) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211559) (lf 5903633718300100444168) (lf 3211559) (lf 3211559))) (node (node (lf 10625612834976808763408) (lf 125351036780568) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6912925763) (lf 8633913990591875072044) (lf 6912925763) (lf 6912925763)) (node (lf 66527500738601) (lf 1130514566271811592) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539285) (lf 5534689831825006821388) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 105562176487448) (lf 8191075027137100775446) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 15301640232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916691) (lf 1144042956669141044) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 137999044706330) (lf 958549) (lf 958549))) (node (node (lf 1302663) (lf 1026915282100977708) (lf 999889283538616356) (lf 1302663)) (node (lf 16577405079) (lf 14227914836) (lf 16577405079) (lf 16577405079)) (node (lf 136354476007624) (lf 1008916274136924232) (lf 136354476007624) (lf 136354476007624)) (node (lf 3318163) (lf 138002266783818) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 123154362794070) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028256) (lf 1026926274868150312) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101264032) (lf 8634085152666482901082) (lf 15101264032) (lf 15101264032)) (node (lf 3391789) (lf 6272613635771236352008) (lf 3391789) (lf 3391789))) (node (node (lf 3422871587) (lf 5771788312) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 1008900880974135340) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288167125515646877738) (lf 1130491476795719692) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 6051225687487578062860) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1237127) (lf 12483354682) (lf 972859988790345750) (lf 1237127)) (node (lf 103915460010125) (lf 136350985551916) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400518164) (lf 1026922976333447226) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13872496543863466164312) (lf 1103500666699710496) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187981) (lf 9060532276) (lf 972868784883367974) (lf 1187981)) (node (lf 11585104751532957909034) (lf 139652607492186) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1126021967331868874) (lf 1117002666804559944) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326221) (lf 1130525565414785092) (lf 3326221) (lf 3326221))) (node (node (lf 120409073901723) (lf 123154362843232) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 1053958868151468072) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1117015860944093280) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 828753600028393480) (lf 3277119) (lf 3277119))) (node (node (lf 55528357437477) (lf 954873077803057176) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 9372062976718496792620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61030076833871) (lf 1130534357749841932) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391851) (lf 972854491232206860) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548875) (lf 3506553) (lf 828752501322055700) (lf 548875)) (node (lf 1324114368627269666) (lf 128649974693912) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 5436465227) (lf 1144024264971190324) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 1103509461987557396) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 16643981323) (lf 8560036935707285307424) (lf 1155211)) (node (lf 1581231) (lf 125356808634426) (lf 1581231) (lf 1581231)) (node (lf 48934106603593) (lf 8043681241621995257920) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056379) (lf 1044925281758674980) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 954868683179196480) (lf 972881979022901310) (lf 1220629)) (node (lf 105565801365676) (lf 981879282806915112) (lf 105565801365676) (lf 105565801365676)) (node (lf 123710025195727) (lf 1026937270118940756) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 5903624711100845686792) (lf 3162395) (lf 3162395))) (node (node (lf 12819112095) (lf 704536) (lf 12819112095) (lf 12819112095)) (node (lf 13490495621) (lf 1144050653250650152) (lf 13490495621) (lf 13490495621)) (node (lf 7986864231) (lf 1103466580228128776) (lf 7986864231) (lf 7986864231)) (node (lf 3195211) (lf 8191237149027105013768) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 3539327) (lf 882786896194338836) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 139646433280024) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513254010252492816) (lf 119853613269044) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023635) (lf 1130525562327777302) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 125353386082344) (lf 7969741127546529169444) (lf 385055)) (node (lf 1387172460461703204) (lf 13422477384) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287234073) (lf 8634085138372831739968) (lf 53332287234073) (lf 53332287234073)) (node (lf 140203773386943) (lf 1130534359494672422) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256777031044749778962) (lf 1053952273028038728) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 140200686117039) (lf 900822184887795752) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018385) (lf 1117015860944044118) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 7231799291609604079624) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454609) (lf 900814488306286616) (lf 123708011454609) (lf 123708011454609)) (node (lf 1468229559387799618) (lf 9371810775139363586092) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 13282128667113555558440) (lf 1130525561388253192) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178841) (lf 6124985642184786214924) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9463472261) (lf 123154362794008) (lf 828752501456273430) (lf 9463472261)) (node (lf 1351104630041640972) (lf 17046683688) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 8633941019886220738618) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 1130534358689366042) (lf 2007253) (lf 2007253))) (node (node (lf 1695903) (lf 109960223064116) (lf 8560289139485441769508) (lf 1695903)) (node (lf 16577454231) (lf 14630469718) (lf 16577454231) (lf 16577454231)) (node (lf 51133398212635) (lf 1117002666804428872) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 134705074077790) (lf 3449251) (lf 3449251))) (node (node (lf 10330573015638421454868) (lf 136348770959446) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691389089) (lf 109956934729768) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806339) (lf 9150612001129799385178) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 720650712538939400) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 900822184887795736) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 8412697176895033917484) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 1130494775330652172) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539297) (lf 7453178237092054122508) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40134926082057) (lf 13422878792) (lf 8560289131788860375062) (lf 40134926082057)) (node (lf 4228243499) (lf 13422362676) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 8412697184591615311930) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456473) (lf 1103509462792863776) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1204243) (lf 139647037456436) (lf 8560289140584953397286) (lf 1204243)) (node (lf 105016045559979) (lf 136354475212896) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956382669815962) (lf 9372062992111659581512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 1130534361910591562) (lf 3260687) (lf 3260687))) (node (node (lf 981886983952621706) (lf 1144037459715145824) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15235375299) (lf 123151745466408) (lf 15235375299) (lf 15235375299)) (node (lf 107598678058756990325784612) (lf 9372063005305799114848) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375425) (lf 8191102041038283653128) (lf 3375425) (lf 3375425))) (node (node (lf 55528894275589) (lf 1026930672914726936) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893198019) (lf 102261426962484) (lf 13893198019) (lf 13893198019)) (node (lf 13503516619794991923246) (lf 1103469879568367636) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3195245) (lf 828744804740546580) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 9518817198302440800260) (lf 3375485) (lf 8560027921910960783380) (lf 9518817198302440800260)) (node (lf 57727112241161) (lf 1026940568519524376) (lf 57727112241161) (lf 57727112241161)) (node (lf 647243) (lf 1026937269984591924) (lf 647243) (lf 647243)) (node (lf 1007667) (lf 1103469879702585366) (lf 1007667) (lf 1007667))) (node (node (lf 1155085) (lf 9060122664) (lf 999900283084193824) (lf 1155085)) (node (lf 1581201) (lf 139650460008506) (lf 1581201) (lf 1581201)) (node (lf 66526963769431) (lf 954868680964603968) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711434936395595868) (lf 1130496976098770982) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 46732801155093) (lf 1026926277217255488) (lf 1044942872669454404) (lf 46732801155093)) (node (lf 69823350956079) (lf 1144008871808172072) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862815) (lf 9150639019429028773972) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293467) (lf 7010429355525432049672) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 835608) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 94563771777068) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 1130493675550572552) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 8560199052099731406856) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 9060401163) (lf 1071938082557263892) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 426024) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839167571) (lf 1117015860944044084) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 1130491477735243802) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 139646432772107) (lf 101166076264484) (lf 1187979)) (node (lf 12819308723) (lf 13422608456) (lf 12819308723) (lf 12819308723)) (node (lf 123709622493385) (lf 954873077937373256) (lf 123709622493385) (lf 123709622493385)) (node (lf 1148555359906676926) (lf 909820591472197674) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10671546515) (lf 116557292945492) (lf 10671546515) (lf 10671546515)) (node (lf 17114325179) (lf 1026922976333217832) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517712) (lf 1117018059967332438) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522857) (lf 8559964864919107715080) (lf 3522857) (lf 3522857))) (node (node (lf 1008911880453079184) (lf 1026915279751708696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7047028805) (lf 8265042159511796252716) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 1130531058946473992) (lf 16712016073) (lf 16712016073)) (node (lf 3440987) (lf 7231790286609372577804) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 136348502523928) (lf 828753600967917590) (lf 10000375941)) (node (lf 11611234469) (lf 109962706092076) (lf 11611234469) (lf 11611234469)) (node (lf 46734814781461) (lf 900822186901176378) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 1130496975696117792) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 9060401204) (lf 882806693175001126) (lf 1140957193)) (node (lf 1107989974287270038) (lf 15704342614) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584825608357357961290) (lf 9150566955237920948296) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 1130511271360757822) (lf 3211529) (lf 3211529))) (node (node (lf 50029859659795) (lf 119855827959898) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953559201) (lf 1053952271081603112) (lf 12953559201) (lf 12953559201)) (node (lf 15369789603) (lf 9150639022727563657306) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 6125057697579801018376) (lf 3506485) (lf 3506485))) (node (node (lf 15235080355) (lf 1053944574500093976) (lf 15235080355) (lf 15235080355)) (node (lf 128106595131529) (lf 8634085127377715462188) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126030764498567338) (lf 1130507969470382092) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3457381) (lf 7010501415318493364236) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205152083657228297) (lf 1106006) (lf 7453250302382673575962) (lf 9740205152083657228297)) (node (lf 7449600047) (lf 15033172020) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070629994644) (lf 9371927876426256826426) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1121531563521933528) (lf 1130496975964553252) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3422740499) (lf 954865381221548043) (lf 1044942878038360132) (lf 3422740499)) (node (lf 103916399583387) (lf 136354743648356) (lf 103916399583387) (lf 103916399583387)) (node (lf 1567305453124927572) (lf 116555078352980) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 3227925) (lf 138004279394384) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 1144039658134208523) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 1008926169741606952) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474425509) (lf 9371999957110039068772) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522881) (lf 882806691161735176) (lf 3522881) (lf 3522881))) (node (node (lf 94569074278532) (lf 1144024264971190296) (lf 94569074278532) (lf 94569074278532)) (node (lf 15772246211) (lf 981890277923356724) (lf 15772246211) (lf 15772246211)) (node (lf 17114718443) (lf 1130493676355878932) (lf 17114718443) (lf 17114718443)) (node (lf 3342703) (lf 7969669061156398088212) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 7969741118750436147220) (lf 1335429)) (node (lf 1333122667058085896) (lf 123152148201496) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 909391) (lf 119852807929908) (lf 909391) (lf 909391)) (node (lf 111830139851395718072385586) (lf 1130494776001740822) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731940485) (lf 116557292929064) (lf 8560172043696106668064) (lf 9731940485)) (node (lf 3557187619) (lf 119859653066816) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882073) (lf 981890277923536960) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089087) (lf 138001058676774) (lf 2089087) (lf 2089087))) (node (node (lf 14228299922) (lf 1116998270033264704) (lf 999917870841004112) (lf 14228299922)) (node (lf 11732417495893935505438) (lf 5771788328) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008928926708908190) (lf 1026940568519524438) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244321) (lf 7969660047360073564168) (lf 3244321) (lf 3244321))) (node (node (lf 8191210140627843104918) (lf 94560953106456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5839069251) (lf 94564845518892) (lf 5839069251) (lf 5839069251)) (node (lf 66527500755017) (lf 134702523547656) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391829) (lf 8191327221019652587528) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 1138712) (lf 828750302432985110) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 14227767336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839151123) (lf 1117018059967332404) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 138001058578458) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695889) (lf 981879282806915083) (lf 1071957877390688292) (lf 1695889)) (node (lf 12819308695) (lf 14227783764) (lf 12819308695) (lf 12819308695)) (node (lf 1117015867454554312) (lf 8634031099575349706824) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3219847) (lf 1130525563669954602) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346069) (lf 1053958868151468043) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325151) (lf 900825483422728232) (lf 17114325151) (lf 17114325151)) (node (lf 123710025179297) (lf 1144042956669141078) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260715) (lf 7969687068957837836296) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 1144008871808172056) (lf 2617548835) (lf 2617548835)) (node (lf 5436416009) (lf 8265096202707324796972) (lf 5436416009) (lf 5436416009)) (node (lf 61030211084331) (lf 1130485979237498892) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342685) (lf 8191020978444014092300) (lf 3342685) (lf 3342685)))) (node (node (node (lf 13221666949) (lf 11543830572) (lf 101165136740374) (lf 13221666949)) (node (lf 95119232770189) (lf 123156845821996) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 954865381355978810) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114800375) (lf 1103489671583268896) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957257) (lf 119856096297012) (lf 999900283486847014) (lf 5435957257)) (node (lf 16711688377) (lf 125358956118106) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825607806998102042) (lf 9150593976835685220424) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 1103509464806129726) (lf 3326217) (lf 3326217))) (node (node (lf 10404368998033136959498) (lf 1144034161180262490) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 565315) (lf 981901273039798312) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 8634103170363527299168) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 738665111048454152) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 105558888153112) (lf 1351717) (lf 1351717)) (node (lf 127556839309448) (lf 9150611975841031946284) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315693613) (lf 137998105182220) (lf 7315693613) (lf 7315693613)) (node (lf 3408231) (lf 828753600296828940) (lf 3408231) (lf 3408231)))) (node (node (node (lf 109960357789828) (lf 15033171979) (lf 828752502127362080) (lf 109960357789828)) (node (lf 1958063) (lf 16643981364) (lf 1958063) (lf 1958063)) (node (lf 6376054867) (lf 1026922976467779642) (lf 6376054867) (lf 6376054867)) (node (lf 2056315) (lf 1130507971080994852) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1008908580172857402) (lf 127555697705040) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 17046683750) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690001999) (lf 8265123246295321624660) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 1130534363252768862) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 1144050653854679160) (lf 2080595991) (lf 2080595991)) (node (lf 11953940559313576148996) (lf 1053965465221333032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099005867797004452) (lf 137999045009434) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227973) (lf 999900281473581064) (lf 3227973) (lf 3227973))) (node (node (lf 1026915284114751620) (lf 1026937269984591896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 1144019866924613684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114718383) (lf 1130507970007253012) (lf 17114718383) (lf 17114718383)) (node (lf 3424627) (lf 6051252713483388846100) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 7969714097152671875092) (lf 548869)) (node (lf 10847144907794660253730) (lf 119852807929880) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 13557596300) (lf 1026930672914726964) (lf 13557596300) (lf 13557596300)) (node (lf 1949928) (lf 137998642053140) (lf 1949928) (lf 1949928))) (node (node (lf 221195) (lf 15704580202) (lf 747685504442744864) (lf 221195)) (node (lf 16040452263) (lf 12482953274) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 9371999934020294885434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089211) (lf 1103503965503078436) (lf 2089211) (lf 2089211))) (node (node (lf 12013756563) (lf 1116994971498381370) (lf 1071984267011932264) (lf 12013756563)) (node (lf 12953559227) (lf 864785690750451752) (lf 12953559227) (lf 12953559227)) (node (lf 69825364418591) (lf 1008922871609426004) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424537) (lf 7969624018563054534664) (lf 3424537) (lf 3424537))) (node (node (lf 6375858207) (lf 12885426200) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 1144039658134208552) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047274535) (lf 666607519896076296) (lf 7047274535) (lf 7047274535)) (node (lf 3260743) (lf 8560145008904202862600) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 3408255) (lf 1044936278552674324) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1053967664244621336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 139646433148980) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007219) (lf 1130511268676403222) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 119856096297000) (lf 8560289137286418513952) (lf 385041)) (node (lf 12550824099) (lf 136352327729216) (lf 12550824099) (lf 12550824099)) (node (lf 48933972287513) (lf 981890278728876096) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310388959) (lf 1130525563401519142) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47830433718291) (lf 1008916276754251848) (lf 47830433718291) (lf 47830433718291)) (node (lf 140200686117051) (lf 136347495333928) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 1026943867054456918) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 6051207670890045292552) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884619280) (lf 6845431832) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1468220762757857346) (lf 9371783753541599313964) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 57731139051561) (lf 137997836746760) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359063) (lf 5682263784414951669772) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 109960223064088) (lf 8560009908611962896406) (lf 2483200005)) (node (lf 1417261) (lf 835624) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1144050653250650164) (lf 14698569923) (lf 14698569923)) (node (lf 958517) (lf 1130522264061280282) (lf 958517) (lf 958517))) (node (node (lf 1433735) (lf 1053936877918584843) (lf 1044925280483409956) (lf 1433735)) (node (lf 12013854871) (lf 128657088397396) (lf 12013854871) (lf 12013854871)) (node (lf 1117015867454554312) (lf 1026930672914841672) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326211) (lf 16443179088) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233365) (lf 125353386082390) (lf 48930482233365) (lf 48930482233365)) (node (lf 21475368992) (lf 1053947873035026472) (lf 21475368992) (lf 21475368992)) (node (lf 1859683) (lf 9150593986731289870426) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 828750301493461000) (lf 3440941) (lf 3440941))) (node (node (lf 6644097059) (lf 125351036878872) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874309) (lf 1026915279752052780) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176132714901618730) (lf 1103472078054785036) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3440993) (lf 6125012663782550487052) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1368199) (lf 12482723851) (lf 999881586957221910) (lf 1368199)) (node (lf 846771849111306380) (lf 139649520484396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307530437) (lf 1053944574500323386) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583272) (lf 972865488697360416) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805715081) (lf 128651921014836) (lf 1044926379995037734) (lf 10805715081)) (node (lf 11585104751532957909018) (lf 125359358771296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1126021967331868826) (lf 1144024264971436104) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162383) (lf 1130534361507938372) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 1053965467167572064) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 1117009263874179112) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 1144037459110969440) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309887) (lf 7010510420318724866056) (lf 3309887) (lf 3309887))) (node (node (lf 29139809902597) (lf 109956934729752) (lf 29139809902597) (lf 29139809902597)) (node (lf 12175328513094792527882) (lf 900822184887795764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61030076833839) (lf 1103464382010146836) (lf 61030076833839) (lf 61030076833839)) (node (lf 3441003) (lf 1044912086343876620) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 7010501419716539875348) (lf 286739)) (node (lf 95668720124038) (lf 136347495612440) (lf 95668720124038) (lf 95668720124038)) (node (lf 663631) (lf 116554004594740) (lf 663631) (lf 663631)) (node (lf 974899) (lf 1130531059751780372) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 17046757502) (lf 7453250305681208459296) (lf 1269899)) (node (lf 12953428113) (lf 12483084346) (lf 12953428113) (lf 12953428113)) (node (lf 66526426882133) (lf 900825485436059712) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007725) (lf 1130531060825522212) (lf 1007725) (lf 1007725))) (node (node (lf 29138736029715) (lf 105562176667712) (lf 8191327250706466537534) (lf 29138736029715)) (node (lf 1564735) (lf 1008900880973791272) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 8634103163766457532500) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195163) (lf 6051198663690790535176) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 14630469656) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 864785690750517292) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 1130488177992351752) (lf 7449927719) (lf 7449927719)) (node (lf 3293515) (lf 8560172030501967134728) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 9059893259) (lf 972858889278717972) (lf 1335443)) (node (lf 102816082665643) (lf 1117021358502264856) (lf 102816082665643) (lf 102816082665643)) (node (lf 1513262256791076880) (lf 1117012562409111604) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023603) (lf 1103509462121775126) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 9060532264) (lf 8191102056431446442020) (lf 647199)) (node (lf 1387172460461703188) (lf 119860189937736) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769369) (lf 1026926275002662976) (lf 66526963769369) (lf 66526963769369)) (node (lf 1148555360443678942) (lf 138001058709546) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1252047977019793426) (lf 1117002667811340360) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 140200686117023) (lf 954865381221548072) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018337) (lf 1144037459110920278) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375401) (lf 675614716265152520) (lf 3375401) (lf 3375401))) (node (node (lf 105563922088080) (lf 954857684640038936) (lf 105563922088080) (lf 105563922088080)) (node (lf 1646665) (lf 7822320301741961707564) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 1044909888193232904) (lf 16712016101) (lf 16712016101)) (node (lf 3277145) (lf 6272559594774731063308) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 125353386082328) (lf 7969732112650693017622) (lf 10000343173)) (node (lf 1351139264859291684) (lf 11543150636) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 48933972369429) (lf 9371810782835944980538) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 1103472079396962336) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 109955995041803) (lf 828755801064947750) (lf 1695919)) (node (lf 16577257623) (lf 15033172054) (lf 16577257623) (lf 16577257623)) (node (lf 52232909905947) (lf 1144024264971305032) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 138003608961118) (lf 3514795) (lf 3514795))) (node (node (lf 10330573015638421454856) (lf 139647037456470) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953575585) (lf 1008916274136809512) (lf 12953575585) (lf 12953575585)) (node (lf 7181492323) (lf 9371972930014716657754) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 7969714090555602108424) (lf 3391797) (lf 3391797))) (node (node (lf 15235063971) (lf 102260353220632) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 8634058105779951190060) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207851638955) (lf 1103475376589717516) (lf 129207851638955) (lf 129207851638955)) (node (lf 3375461) (lf 8781343810401557757964) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740061028098951421956) (lf 13422362635) (lf 828752501724708890) (lf 9740061028098951421956)) (node (lf 7449468971) (lf 14227767348) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109380) (lf 981886980193992762) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775456441) (lf 1130531060557086752) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1543675923) (lf 139646432870411) (lf 101166478917674) (lf 1543675923)) (node (lf 105016045559963) (lf 139653010145376) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321755) (lf 981901273039814740) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 134704670638160) (lf 3293455) (lf 3293455))) (node (node (lf 981886983751221386) (lf 1144037459110920203) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1613893) (lf 125351037157416) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1117018059967348836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 8560036922513145774088) (lf 3408193) (lf 3408193))) (node (node (lf 88255274378863047984037892) (lf 109958008471576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698537163) (lf 1053944574500094004) (lf 14698537163) (lf 14698537163)) (node (lf 13503584176538449985582) (lf 1130491477332590612) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3162479) (lf 7010438369321756573716) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 8781388850795878055956) (lf 1106053)) (node (lf 57727112224777) (lf 1053962166686400536) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 116555078336564) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 720658412006014998) (lf 811091) (lf 811091))) (node (node (lf 9887652990688889487364) (lf 102258474024971) (lf 8560145022098342395936) (lf 9887652990688889487364)) (node (lf 105564794618000) (lf 109964048269376) (lf 105564794618000) (lf 105564794618000)) (node (lf 53332287348761) (lf 8634031095177303195712) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056381) (lf 101166210785318) (lf 2056381) (lf 2056381))) (node (node (lf 10182981044251920580612) (lf 105562176798784) (lf 8560262135479863541828) (lf 10182981044251920580612)) (node (lf 69823350956063) (lf 105557411659816) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612367) (lf 9371999948313946046548) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326235) (lf 7231790284410349322248) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 15704342552) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 981879282806980652) (lf 15369543813) (lf 15369543813)) (node (lf 66527500755045) (lf 1130494775062216712) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 972852292208951304) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 9060532235) (lf 8191327227616722354196) (lf 1089541)) (node (lf 102816082649251) (lf 12482723880) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107603027) (lf 1144037459110920244) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 1130493676758532122) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 94567060111404) (lf 972878685588357156) (lf 1187975)) (node (lf 12416606375) (lf 128656283091016) (lf 12416606375) (lf 12416606375)) (node (lf 136904298930389) (lf 8265096218100487585864) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 1130514568553513002) (lf 3162371) (lf 3162371))) (node (node (lf 86871553228934) (lf 1008922873824018516) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551866543) (lf 1053944574500093992) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517664) (lf 1144039658134208598) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162411) (lf 5903651732698609958920) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453079184) (lf 94564845453336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4899512329) (lf 8633977040986658373676) (lf 4899512329) (lf 4899512329)) (node (lf 136355080077512) (lf 1130534357481406472) (lf 136355080077512) (lf 136355080077512)) (node (lf 3473755) (lf 7453151215494289850380) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074117765) (lf 139647037456408) (lf 7969741119849947774998) (lf 11074117765)) (node (lf 12684992683) (lf 116559775957036) (lf 12684992683) (lf 12684992683)) (node (lf 51133264076869) (lf 8633977048683239768122) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 134702523744288) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 5771788299) (lf 909828290939273254) (lf 2214731789)) (node (lf 1107986675349635222) (lf 16643981398) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 104576584825608357357961242) (lf 9371927884122838220872) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 1130514569895690302) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 1053962166686400523) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526433) (lf 1117002666804314152) (lf 12953526433) (lf 12953526433)) (node (lf 15772442819) (lf 9371999951612480929882) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 828752500516749320) (lf 3522869) (lf 3522869))) (node (node (lf 12013887651) (lf 1144016568389681176) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906121) (lf 9150593961442522431532) (lf 128107668906121) (lf 128107668906121)) (node (lf 1126029114627145898) (lf 1103489670241091596) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3506533) (lf 7453223273088327909388) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79174032212100) (lf 704523) (lf 101165405175834) (lf 79174032212100)) (node (lf 1433771) (lf 15301640244) (lf 1433771) (lf 1433771)) (node (lf 6376071255) (lf 8634085135074296856634) (lf 6376071255) (lf 6376071255)) (node (lf 1121531563521933496) (lf 134702523777060) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570224147) (lf 102263641784378) (lf 111063023091786) (lf 5570224147)) (node (lf 105015911276699) (lf 139653278580836) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 1053958868151484500) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 138004682096720) (lf 3277077) (lf 3277077))) (node (node (lf 2214846487) (lf 136348502524006) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 1117012562409111592) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1117021358502264934) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 909828288926007304) (lf 3547567) (lf 3547567))) (node (node (lf 125355869642914) (lf 116554004594712) (lf 125355869642914) (lf 125355869642914)) (node (lf 15772377291) (lf 1026926274868150324) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 134702523645972) (lf 16040943823) (lf 16040943823)) (node (lf 3482023) (lf 8191029990041315360788) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 7453250299084138692628) (lf 1597573)) (node (lf 1333122667058069512) (lf 1053965465221333016) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 7449862223) (lf 123151745466420) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1130496975025029142) (lf 2023669) (lf 2023669))) (node (node (lf 11611021453) (lf 116553870016523) (lf 972865486348484640) (lf 11611021453)) (node (lf 3557187603) (lf 123158187999296) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332425) (lf 1026926274868330560) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 1130507971215212582) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558232961156) (lf 1144019867529101376) (lf 1044953867785797712) (lf 116558232961156)) (node (lf 96114251527134608856825886) (lf 119852807651368) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621479582) (lf 119853613269078) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277089) (lf 8191020976244990836744) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 3489988632) (lf 1318945) (lf 1318945)) (node (lf 6912811075) (lf 1116987273641361452) (lf 6912811075) (lf 6912811075)) (node (lf 66527500754985) (lf 138001058430984) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 8560262102494514708488) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 9060024344) (lf 7010483406417541988374) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 704552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107586579) (lf 1144039658134208564) (lf 6107586579) (lf 6107586579)) (node (lf 2007157) (lf 1130507970409906202) (lf 2007157) (lf 2007157))) (node (node (lf 1302667) (lf 981879286095626284) (lf 882795692287361060) (lf 1302667)) (node (lf 16577454265) (lf 119860995244116) (lf 16577454265) (lf 16577454265)) (node (lf 123159866671304) (lf 9150539933640156676168) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227907) (lf 1130531061228175402) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 1117009264881107028) (lf 18143619768329) (lf 18143619768329)) (node (lf 9371810785588751483038) (lf 954868679756480552) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101313240) (lf 1144050653250650198) (lf 15101313240) (lf 15101313240)) (node (lf 3309867) (lf 8559982879317617229832) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 102258474123288) (lf 2885984291) (lf 2885984291)) (node (lf 7047159881) (lf 8412670155297269645356) (lf 7047159881) (lf 7047159881)) (node (lf 61030076604459) (lf 1103466580496564236) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 8559955859918876213260) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221798021) (lf 11543085067) (lf 972878684648833046) (lf 13221798021)) (node (lf 12684992677) (lf 125355869110316) (lf 12684992677) (lf 12684992677)) (node (lf 102762974726248130400632852) (lf 954865382429720634) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2040055) (lf 1130514567882424352) (lf 2040055) (lf 2040055))) (node (node (lf 5436088337) (lf 123154362794036) (lf 1044936279760633894) (lf 5436088337)) (node (lf 16644571321) (lf 14630568026) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 1026930673049174088) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 1130531062570352702) (lf 3178765) (lf 3178765))) (node (node (lf 10404369013426501148682) (lf 1144034161448697946) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 5033730115) (lf 1008922871206674472) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520101) (lf 9150612004428334268512) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522875) (lf 7969732104954111623176) (lf 3522875) (lf 3522875))) (node (node (lf 29139809902627) (lf 981890277923356696) (lf 29139809902627) (lf 29139809902627)) (node (lf 127557845983368) (lf 9371972904725949218860) (lf 127557845983368) (lf 127557845983368)) (node (lf 1639370194860933164) (lf 1103503963892465676) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3457383) (lf 828755799320117260) (lf 3457383) (lf 3457383)))) (node (node (node (lf 109960827576454) (lf 15301927012) (lf 7969732118148251156512) (lf 109960827576454)) (node (lf 11745452199) (lf 17046683700) (lf 11745452199) (lf 11745452199)) (node (lf 5839151127) (lf 8634103149472806371386) (lf 5839151127) (lf 5839151127)) (node (lf 1040507) (lf 1130514568150859812) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 1026922976333217803) (lf 130854232637520) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 136355146301546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 8412697198885266473044) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 5460866824533992112136) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 327704) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 1117015860944044072) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 134704670924888) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342661) (lf 1044936277747367944) (lf 3342661) (lf 3342661))) (node (node (lf 125355869642884) (lf 116555078336536) (lf 125355869642884) (lf 125355869642884)) (node (lf 13624713357) (lf 954873077803057204) (lf 13624713357) (lf 13624713357)) (node (lf 140203773485263) (lf 1103489670777962516) (lf 140203773485263) (lf 140203773485263)) (node (lf 3539315) (lf 6125039689778361270292) (lf 3539315) (lf 3539315)))))))
set_option maxRecDepth 524288 in
private def p38370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0e37387370166055c11646d18da21a92940c6410da2476a910c61d24421f3a93fc8130e71495692a8726a4fb05d4059809924f71b9c40886dea4a3023402680a28e47298453c81eb15e11ae601c86c500e6081c36980130d721e041d446c98f1602cc36486f08d8b1c8c39586b90d8a1b4c3c492508d831b0493cc6eb016549de05986e70dd61ae436086d30f0a49469288072a4eb20043c252738e561f043c4527183760912937c36109060eb2936c68b0d0e1492935c58f075149a60178244a4cf16fc1b084d107d548160479204a4cb03b4079922f1c75498e0799252a4c301bc001812aa4bf013c03b525da4ae02ca929d2530165496e40086fca4b3120c71152578dfa495640086eaa4a71bb48bc812aa4a3001c1d4524f810e022471d524d811a4802925c8110df149260338076a46f00f406d813f246701bc911c0b32407480c3694ed3890604ca5c1c7f10e251af60f58b8283ff07fc15d8ed283ff488c74986bd24923ab40ff8211246507fe0ff92231d263ab40de86bd011a492491b868d0d0e09ec12c8ec1011209ac925924d067e0d2c1028727100248e437580d1081602ca926d2370d7a0964760826b0112066c77e841b01661bac3608727240d492e35e923d1ce2492406d92339b6e01348ac52238d7a098491b521ba4461c8a904c17d02551c3640887228d7b1af405f921a8d7b379491b923d1ce2035c04286970e1a3b04133921b0336065c0c98efd1c66393435e813f0272492a35ec0f3083648243448687246602cc09586f90df61ae435e87190e1e069c0ae815b09f60894580524b9c2236dc02d918ca3ff204c387470d9bca48dc91e8e7101ae482413d8085048e1a3434586890d0e09541228e93005e00cc021922f1c9a025c36f86b90e1a47fc19f80cd0336065c1fe8efd1c663bb407984d102b9492691b868d0d0e02e405d828f067d491e345868707fe3b9c77b835d0762490477e924588421492921c8110f014906207818101661b9c37586b90d821e4c3c2842b09f20e9a91fc8130dd148f60c6868d0d0e09ec91dc34f067d48de91b8ed2a46703cc91952398c6a18a4032806705ad48de346868704f60d2c19f923581720a5a1a6c68d0d0e06341a6833ea4671b9c37486eb0d721af436087190e1e1bf40d3815d09f204b2918c0e100ed48be0c991eaa45b015c051522b8dfe48a63f88728a44f04ac03792258df2488e40886d2a44320943fc521f8d1a1a24908c091242145be049916ea43b1b14395521b8d1a1a1c8ff921984f60cfa90bc04d00ed485641387e590321f92909c72b01661b1437752058d1a1a2c9025211850209020ffd2111c9a05f471982bd1da507de0fb801d03fd48460b9920f8d1a1a2c906c08f02d9482e1e9914ea41305cc346868b02ea05dc7268e33011e4812903c1c3040948160808170a4072044373520180aa028a8ffc34b1da547f6236811ea3f7072410751f98c62188402880530afd47de074805300f547d632886a323e744dc89251f1803e00cc0fa51ef8d461b4641186d1102b205434a51ed81ce01da8f5c68d0d1647a60478170a273194489c51e78d1a1a2434382890c064796066833ea3c719341c4846ea37b46f43ac51e183a6075431e466988be1e8c33486cf8d9e20328efc64d0d354776329859d2249476e32891c0a36346c43ac51d9900a475e40c874e8d9b201c36691d58ee20d0a8e9c6b90f2610b28e8c19b067e473e0678522a39b197c32482dd0cf1472e0e78034a3931b443b651c783420d128e2c5b50c0d470e3ce88190f89470633f86a48ea31d441a286cd0ee146fe41191bd904a1d328ddc2af22e71a548b98750a373190433447fd8ffa18723cfc8090f3d46de343865d0d611c263678708a36b1e6c3d8c8250f6146ce3d891b1904a200a8d7c0eb052d46b632485b50ce91e9e41287a6a3571a3417f8301054e08fa8d4d1a30c79469e4048750a34b0a5414680d0a34700bc018855aa3430764141823ea33f0a0411e519d84fe08fa8cdc393080146661fb8400a32f14d48cac80710121f1a2bdc64b0af5464e322848d086a11728c8c2ff230a02440e58281047d463e19382fea31b018c8c5c0e900ed01f603183d700f9462607c8118a30f461c1dd8f96a30f0ee41df8f9a86071a341848302a30b1a341815183817202f428e5181833214728bfc30b0d3545f603180e700f145ee3c391798fe21bfa8bbc6430ae245d634a87d322e7202440d41cf839a073c31e517181261a246d6916f88420ff28b6c65d0a3545ae33984c6a2d3039c8b3c18b035d4596303827d22c71094068516181fe112a8afd03708f63fda8aec40d085d456e073915980c601da8abc0e700c60f4c03c41b9816e03140da41b3837202e40d9467b897619ea8aac6490cf5454e324865d0cf1454606581b4a29f018c074807aa29b018c1ea807aa29710ac3c0914990221e4a28fcda509a236b228dc51f019a146a894c6950686205c40c876e8d97206c3668751102e1b2c4029128a28f1a543d89145904a20528a1c283048145060e8823ca27f1904333856b227b20143e8c8190fa144ee31986250d3544e633386a3226f200c89ac825104544ce3208655093a19a2898c10902d544be32085a9095619aa896c443088a00d2895c641225319a430782aca24f13bc34184f908761352892c6410cc9) (ReplayFast.packedGroup 6 0x4c4474a826f261d4c4604686890d1a0964120530f8c0a3ab2986c31d02b61d9c3e08714a4f749ec059530b80ae0974984c1cb03e94c1e37480b2a60b0d5c16f5149816610c48a486e6a60709f4303530181b64afc72952ff8122214a97ecc3b068d4bee072829684871a24346809104aa090a97cc02f02dd4bde94e81a4a5eb0d2c16d52f381e64bc609f8d7ca5b3035496c52df8cc60b7a96cc09700e24b5694d86e2a59f03cc09552bb85c6089a95bc4ef087613e426b521989f235828e4c6870d1a064c90c4e478112089a10cc2190e66202a6f7c64125b105b6047868b0d1a09e414b80b902d937ae047868b0d1a4b7a518c31306851a9618d92bf0d4928be13b824490a71a2434688528d4b0c6c902808f0d161a343528a2f028a04fc95b8de88d4b0c6c6f581950d4a0d04902868b0d0e1a245188a171c8e47246f78e2ca3931a3418d808f0d1635f4076816e9c8f1a2c3448a170d0e28c47358def89f6150c50f4deba41e0c6a3adc8190eb535f606d8177034a04ac656d25b0e392fee3f8873c8d4b0c6c3448bfb0fde278c1a186890d1a27543438a310cfa1dbc3ba88190eee1d6c41682e70c1e4b543524bfba40a28bc0a2813f257637a2517d2051c3204ec95d8dee8daf018c02791ec86370c6c6f586d71393018c027918a8daf363c36b91c90dae0c6c6f58d7d259e18d431486870d121a345fd8e1305aa0b6c16e83571c6a04fc51889d5145e272414d82af0eae1ddc40792d9042e38dc02d81c919470a440fa4bfb863637ac07c92cf194638e41088cac8daf4b3c36b8e4717f6328c31a862905a638e410a8e4b25bb19cc16f4ca3858238f25fdce4717f638fc709813f1c6a03ac65181aea5531e643b586e49947384c34386890d1a063c72484831946319c1898d3ca3ef06ec1074e479c8e1a1c346923d04f638d419f92a901b605cc0cb819b1c26392409f80710da6204437c84830261391e96786870d1a01b45fd827b067e066c96a8e4897f738fc3f7c6870d121a348fb46d79c8e1fbc36b83cd1c891fbe72386870d121a3491e827b1c6a0cfc0cb819b1c2639242a092dc8daf2fec7258e47063637ac9678e3f0fde1b5c71c92c5042203e4656ce3718ef016c08c46d784f24aa497886d700e2050c71e82c11c251fbe72386870d121a340758e451c6a15142998c771ad60c4c65646d78dae20043cb86d310221fbc3028e451c9a09d420985ef08621a7c29385331c9238d40c781b4a5e3037472252a9807200f46e0922d9c6e47e60728261052d2fee31086290b2a19d416f8e3c8e9f0234072826124590c6e71e874f1c6e0c6c34386890d1a2fec6c7806300a201dc05d80b9154a2c04548833f062638fa61dc8070ee12fee61d831b0d0e1a243468bef188a2fec4e48313027638fc15e8e1298770c6c71e82df23f230ec6c751f98e9e0c6c96782df23f204ec0a48e131c8e0b043398e39042a392a8fcc67d0d0e1a243468a3113aa278c18992948e9f0c6c96786870d121a343a78e3d05be30ec6c782111c720aec1608e3f1c2604ec8fbca3113aa0c4c4f14c3b821a1884344863300c64bb42388473097247da3a7c31b259e1a1c344868d17de31145fd89c91c7a0c4c16f8e3f05760af471c8e13042604f472586731c8d0c6e96786891c7a0b7418d8d8f00c647e44e48c430e9e30ec725835701d238d403f814707ae391a8fcc31b1b1e4b3c3a78e3703d2018c34480e900ee47e4579474f86361d3c6c7485383a209fc122474fa5e2463218dce3d05ba04346be92cf0d0e1a2434692f31462275442989c9145e0c6c40c880525b2167c515431b853635f4967867d0e9e1d6c15682e705d6077c0f1821106320c6c1148e390e760b044008e130dfa4aa2979c14506ae38d2978c10d0c421a24319805f08e64bbe53d92ed932e045456352eb8a4e146a361c7c10d854ba6716869f1c654b9e33392e58d2a201440c8816a5c71d4c399c7f70e65480e059920300e14b8603b92df803605ba96ec4790a5e34aa96dc0b9018a497a334c641086e12a427886688d9f1b3c3d15195a32a14da96cc6510ccd4b5e41387b390321eca61dc6210c621a242ca85a50afa30ea96ac68b0d0e1a245188a170a0a2832403c809100d4b4e37780b2a5a338fc9028e24a59f1a2452452cda40a38f2965c7ab0f9620aa3cec8190f394b26323829b055d4b1e1228eb0a58b18d431482daa3930d2c71e4759a3921d62961c65909fe1a92960c29b05591b2e3658694a57f062490752bd8b2e44fa902c19124094aee047868b0d1a4ada95cc08f0d161a3401d8dfd256f03ec0b752b581c64932959c8251046476a958ce3b0b7e390a28fc51f1b1d499675e92651da7061476952af86c20052928c0e124a1480605c80bf24014a563239294a55b02f4301529585364a52946d28d1c2605d470c52ab82e639540ba81771c76481470f52a9825603cc0778deaa54f1bb439480b30bd60832952c229254702cc91f87388e6f204439b407d80a201f2950c1c30b1e083294fc8010e4d4a7638e929b90021b5a94cc4131d494a5e0599257026548be07680f3245d4a5615691bd05cd4a4e4128758a5230d94204522fa45e38e2947c647055a4764333528d82ee05f471a528b809e45f2944c6350c520d3416b52878b1e3a8a370c8130dc14a162c78e38a28b187434a91450ff1)) (q (ReplayFast.packedGroup 6 0x5cc7099229a4ce3b5a713c5bf07d1384e34f86f985c60c8a23cc11b03164cda08dd22708f23a840b980cb017e1a243468e131c3a38b404386f90836046c70f82450396386c10892711c6609cc2c785e501aa4ca23bcc6870c0517969098206823711e406680cb0d0e1a242f284791c3a09ac9138e2d08363a84709808702e6032c34586870d12046c71484d10b7e355c34f8e252512386406d80b30dd2204c3c683e882371be47508e13010e033405f868b0d120ff4018801f06b60d942c78e27007e0edc1d487810f06204440987790d760dec00a844d01e2046c6f452278c6a18a40cd8e6983320b6a37cc0cb017e1a2434681bb0386091470f45e58c0638ca23cc6350c52049491786f90bca049475080cb1cde4c0423c8e5b1c7e021c7348211042a3b0c1ab93269cd311e42f28e5b0df204940658e6f260239a47618357244e49c477052279d4238fc0438eab02e6032c345868904e6107c2c782070e561f04377878901664c3c06a8ed71baa13449888ca90b7e3ac223cc0cb024a179473793010df23a849448e35244e3a8471a80f3010e05cc108821508f139a62f281251d42032c9638e6f1cd238fc9448e349cdf063c0cd8e5a9cd303cc04392c706821be42f2812502e6032c980922904220854993928908f3396499c8e6f266e09ac999841f252e11e47348673263d4c9e0b980b901963aac73e8edf052e090c8fc86052662091c7588dd51dc209ac06a841f254948a606581250bca4b1c98086f9019a02fc34586890d1a489c9148eab010e05cc06680cb0d0e1a2476c80dd082202cc37588010e4e081c301858f1dc14c3e06680bf0d161a241fe835b0906106c1d647fb90321fec30e522984d63ac4122931100660ff4202522781e61be42f2812501964a24914922704d639549888404a44f03cc9148e5f082e021c0b992270e561f043779335016548a60b980cd019602fc34586890d1a0ff40198483048a04cc72a86ff04d648a490353019db64a2473552c7824a18d4314922f861e0b6a6bec52708611be62f28125019618d43148e5325120b6a2f2c6f91afa179491792f08bcb3a849798e3d06961792725c211007a01ba6bec6f9027e3a847258d7d1c7d392e0b992c70df204fc06d82710db608549808d7d1d421a2406580bf0d1a090492781731c9638ec0e186051c8a393420980b3250a1bac94f820ca6034b1c14885e4a58f3a8437c813f1c7235f60798d7ca54f0b8c18e522d9d1e0902739c0f3010e39cc0ad471d8e3a069a755c0cb017e1a2434681bb03864b1a739c68b0d0e1c3c409871b0e534bac0d346f9868204fc06d8ea102e602e406585e51c72021c96786f90dfe20443f886df0da61bb439480b3245a39cc01e806f042e3aac14b930f048e4a6604b8dcca45b3a8471c80870682036c05c80cb0e9e0a5c6e68e8f848e1cf601c80968e53033406586870d124a6499f45e5827e036c7508173019a02fc3458689245a179435287291c6e090c71d826b0db6085472586051c9a4cbc9584729827e036c7508173019a032c343868904221b6c13986031c99179609f8173259e1bfc3f886f910221b4c36f922d01b6033406586870d121cf42f286db00de09cc01e860325f1179606d80b90196084410a8297048e1ca42f2827325f2181475f82431d1d1ca604380cb017e1a2434681bb000a091404b8dd08bcb1bb4043817301661ca406680cb0d0e1a24106860325f217949538b00a5f33b041218e928e7b04fc0b992cf0dfe1fc439e87290dda021c06d80cd0172032c3438689038609ac059820d052e180c1238229044e4c9c2f282e303363b82916c13f01b605cc05c80cb245a021c96786ff0fe21bb4394873d25f2084410a9311052e47e41238e751d1e070c1358605045202cc10685e51d254be609f80db02e6033406586870d121b6c135827326224c02916c13f01b63a840b980cb245a1b6c13593111c7548b675080cb042248b2750c0cb017e1a2c344868d032a4cf497c8ea11d4d4c063018ec0a5f3032c06280bf0d161a340b7802f041d3a8675092f91d293a8699e841b03263a7c98081530d4a05cc06680cb0d0e1a24044826d01661bac40087851d423a8c2df933f8c063ab2750d33d08364cfc06680bf0d161a241fe835b06ca120c1d383b71d414d2e13a8ec0a6930edc1d453479c524d161fe8033041d4d0e2988430a6831a7c2f8533fa40a4cf470e92ff1c3e054c35280cd017e1a2c344868d24e238cc2df8e2907fa00c40b75271819a032c930c6870d12180a913c0cb017e1a243469207040a49c472a46db8db61f043958205001e001491346db8db61c049305255a4aa082a999d3331cdd4cf690281930c6a18a410082daa6771fc43b253399caa090c728533781b64cd606e8e62a6671814738533184863ac406680cb017e1a2c34491f90c0a3b842df8ed7265f4a441fe532d86824cae1238296a6534c446de52f9a5f20912993c26b0386022434386890dda1ca4059820d0bca180c20d8efca64b496c388523f802a02cc91f86baa64718d43148145027e37e471180f92643019409b819705a54c7e72d834b05bd4c7607c9318a63709f43015317a62e3932121c1cb04854c660328199026d4c5e1718ec0a61b05fc043930ca627019407c93128efb20043be531580ca4c4e0c581368f171dac3c5530f84d2) (q (ReplayFast.packedGroup 6 0x39bc049842307fa0d6c1b284091d42038c8fd80d105063aea737c6890d1a3adc774809110a60a0c06e8e6e9ce7106c268808702361a2c344868d1ce6024c21183fd00660d6c1b284091d4247ec75d8283048947ee0438eb381ba0ef49204ea184d203940684e738d121a3472f8eb71dd2036c0488853050639be12283bd1d46072c1388e7f1c6702cc108803d033b1bac94d807282373a840ce80dd02363912711d2ff1d7537a677e84831c65046e9388de9031e062c0c6819d01ba046c97f8ebb1c563b641718ef71de21a1c346932e9bd34cdc0ce4dbd85763aba394d2ff1d5d1bc637880b28dff38b42688e288bd34d2475943e387c64cc20ced3531b7a49c408d92ff0d161a2434692e90e52067463885e903363ac47708de90b7e3b5a2f4d2e9033a47ec99f92711d42046c97f924f02e617a471180b2833b4ba439491fb1b7a05cc0ce819b1cde39cc712419da5d247ec99f92711d42046c97f924f02e606740ff9229016609bc37f80f31c3d48a691492e9a3f636f4938811b25fe1a2c344819f031a4ce47588ee11bd238942418ed70b7e13446904729a3f636f499f92711d42046c97f924f02e61ca471180b325d217a634586870d1206742f481fe9c4747ec6de8ea102364bfc92781730dd2204c387815d01e6388c7124729a3f636f499f92711d42046c97f924f02e6056439480b30dfe4ba60cd8eb39d6209bc77046ff82364bfc7508173019a02fc3458689033a07fc1378e551c3e3af424184d126b63adc37f83fd0fe20d6c1b28787074e0edc75947299b7a05cc34586870dce204438c922909ee066c7379267027e1ca2914c6eb10021bf48fd811b1d4205cc0ce82bb1cb24b3c8fd811b019a032c06280bf0d161a2471684d1268d47ee6de933f24e23a8408d92ff249e05cc092819724ce3ac4770826f01661ba4409878d245237a608d80cd0196031405f868b0d124d122f4c26f1c3e3af42418d210bd234926ded33f24e23a8408d92ff249e05cc06580c5269202cc37486eb0dda204c40087f10e1e1ce43c287bf26a64d340c5818f25d2056c9ac800f01e203cc1138de9048e47ec95a8e1b049236f2974c18f0316046c97f8ea1019a02fc3458689262e0b8c9a58ebb1c3e3af475b83bd09060ff41ad83a68a17493c34586870d1a142c63a816101e64ba2285d31705c6387c75e869f0906142a9b1c69f06454d8623684bea6b31a1c3468ec11c3e4cbc75e5353a4e2046c06680cb018a02fc3458689268a4d4a9a6d34d1d42046c97f924f267e05cc938934901661ba440987390e1e0b8c0ad800f044e091c9ac535f88da131a9a6cea102364bfc927933f02e649c49a480b30dd6200437e86e710221e4c75d8e55077a4d349a18ebca6bb04ec096535b827e04b29accea102364bfc927933f02e649c49a480b30dda1fc43b280b901960c7614b834106394d5e05986ed0fe21d9437488130e72083c0dd932d844e4cb418e535586820a5a634c68b0d0e1a3463a8c6909a2120c714535382364bfc75093518d4a4d3e9588e4ca69b3a8408d92ff1c7605cc0cc92cf1c3d4c7e3458687263d4d2e0b9818b031e387c75e84830d3e1344285534984da4d2a99fd27102364bfc7508173083a106c7268ec103fe3bf4770818f03320b8c7388e731c654cf61fe8eb6a29314c48a44781a3a61e0299cce6f1db6063473552eba5d610c2711c2bb1c454cd694d8796a66316fc1f343e384da0b8c008801302c20f8c1164e73827e39ca997c4830d3e31a2994c01307cd4b3e09f92cea64f107420a8eeca4cf3b6c0cc8e24a44f1b9c059411b819a032c34386890c06046a77ac6051de93b961718c6a88f3181476f411b8236065c23c8dd99bb209cc13a8e9e9bb33ab41388ee088f311e408d8197244e3a840b980cb017e1a243468dd91d5a39347708efd0836021c05986eb10021c9c7728ec1048a06ec0e58e9304220812772cea11c9a021c0b9841b01661ba4409870f019a02fc345868905c6056c0af801109a23bb41fe83651dce0edc9208ef69bb311e408d8197244e3a846ec8ea71db639249338ebd05c610749338ebd03863a84724808702e6033405f868b0d1202cc37486eb1026200439c8785045a16fc77583fd06b60d942c793491dc9499e7508e49010e05cc06680cb017e1a2c344868d048a00cc0dd81cb07fa3a2477582110832499a6ecc41f08f23a840b980cd017e1a2c3448dd90d4a38e4993924f256202cc1fe86eb250a0d6c1b288011c821e149a453279d4205cc06580bf0d121a341229311048606ec6e08e37010a4a2610892678b1e17926ecc41f08f205cc04380b30dd620043c2926725121b9c40886df0236065c06580bf0d121a34994869f264e134475b82412622091c39e8dd8a653021c06580bf0d121a3475882412622091c39e8dd4a64f1a2c3438ae4a63f1a7c2688ae4a61f1cf46e453018d161a1c7588eb70d3e13446a95289819a032c05f868b0d121a341fe803306b60d941228eb324d63a52933c47924cd49ae2c79348a4cf02fc066868b0d12046c0cb818b083e05cc04380b30dd2204c3c686ed0fe21d9493383fd06b61bac40087852512394c73183bd24d54a26913811b0316150c0cb841f02e6021c05986e710221e4c343868d25121a7c1718c8318f614c4963c58f1d494a2676c8531077a10aa933c087083e) (ReplayFast.packedGroup 6 0x21c9874ed584ea021c0bf80b30dd620043c28eb71d2a3ab62c78ea11d75214e01086c1264e3b040488853061e37640bf808701663a3e37588010e4e3b0404888531d5a0c3c6ec92f9042206f410246c18d161a1c08d84250a49026e07992968043008404d86c10dde275c76d46ef9d1e021c0bf8ed51dfa107413780b30dce20443c9842d1de11b06010809b1dfa1b0420e80871d7a491c3778edb02fe3b9a923c09b1d7a09dc9234ee7812609dc37f8ed5877a3bc2360c09b0d823a3e06e8ef09ce73a9c77e86890d1a384e2c78c809bc309dc98846c181363bac3608edb0136275e08d86870d1a09ec739833e8ddf021c344868d0122214c1408ea7048a09cc0dd81cb1d120844102872b0f821bbc0598175247a39aa360c02101363bf420c808702fe09d405986e910261c3c39c878d0d824bfc1f18ebc8d83008404d8efd0832021c0bf827501661ba440987391d4e1b0475e85bf05c6070c11646c18136008477e8419010e05fc13a80b301221b9c40886df0136021c344868d04ee4c441208e8f1bc1026e010809b13ae3a4c010841b01361b044eb8ee1010e06041378b3b1db2372615d8ec8967702cc37388110f260ef421649d78302021c1718dc901ba3bdc34f86870d1a2cec03589d69b9309b420d80b30dda1fc43b293631b91320e05986eb10021e1437388110f2649ea360c09b1c2600843608c831daa037413d8ed89dab0084709809b0d82320c049868b0d12033c1fe836506b609a420d8181010e02cc37588010f0a09ec0108ee11d3e49ac76a4c8381261a2c34480cf07fa0d941ad82690836060404386870d1a0b8c77380b301ba3bdc34f92c719053b9e13481810dda1fc43b293630dda1fc43b286eb10021e1420d8ee706460edc28283a68d8349943608e9381b6037476c923d1cc51b06010841b010e060404d92651dc209bc05986eb10021c9c37388110f264cc43608087030209bc0598e93266f046c343868d23f747ec74f4e938dde1f043f9826f1d254cc613792a11d494996010809b0302021c343868d05c609b4932869f19064cc406e92c6a6631a7c20d80b30dda1fc43b28322a5e703942045265a4ca037477b526584da372620d80b30dce1bb440887f10f261d9420d83231dee1b061de84fb0855026e08d86870d1a026c36092ff1d620a1419f82c9068248f470f92f31ca91b0636082770d82008404d8ee11c26046c343868d248e37246ec827323f70cfc1a58e9c9b931a24049868d048a072c12082470836060404380b30dce204436f8dc89dc307fc77046c18136008420d8181010e3b0474a8eb104e647ec92386c124c947ee0108ec11d2a09cc70980930d161a2406783fd06b647ea932c6fd24ca387c15e8eae8137026c13b8e1301261a2c344809b019e0ff41ad826923f747ec75d409b8042491c04d932fa5fe3aec1de841b010e06049a48c68a48f035406e8ebb2622377204dc021061e37643448e130126106c0c080870d1a02cc37388110dbe026c9238241048a091c0e58dc9a6221cf46ee8dcd1b920ef42c7821124ed491e34f80210836021c0c0830f1bb202cc37787c10fe63a54749c58f0be1026e049808702361a243468ec10482091412381cb1d26491c01e809b1bc9490605986ef0f821fcc2f84e7f9dda1a1c3468e7e9c270084268841b0302021c77480dd1c2609a405986ed0fe21d9413b8eb7248209ec76b4e7fa50e320a709c4d11dd203740108eed083606040438e7f1d6e09bc05986ed0fe21d947094c7b9dd21a1c34685431cbe14c463d4e1382361a1c3468e1325d34ba476b4e7f8d121a340488853048a3a8c0dd81cb04e639fc10892870bc94ba619f834b1d8949062688eed1c2706041378e128043008421191d384fa4982010c27d00424982750c40d06c238ce1de83a8804300847758ef11c663b6c346811b0d0e0cfc0108e7386963b3a719c021077a030c20680dd010e05fc37f8ebd04da31a605991d30dcd1bfe344868d10a6091475381cb04e238cc744402184fa00820cec19d0165008634386890042180a0acd1a5069648e2010c02102b2134434684231dae490437f8c69090613ec631923d0a8505663438689255e056413684d10302008404386870d123ba406e841101661ba440987390c06030c0648ea082b313440c080870d161a240ac8e730126108c01383fca55f108c301527b882203741de843109f20eaa750c0bd1d663a841134eb38376070c1078ea29d43091c20280a300b21002739c1811ce5056677484111cdd00860ab815925d200847508289255e3b6a750ce2d02361a1c34692af1db60cfc1a092f11cd60d347674779a4f6025a010c021010e1a2c3448ea10126108c1fe835b0ef209a41448eb31db11de634487791d43008426892e902b2046c343868d0dfe3b5c144833f06824bc472f834d1d890086268868b0d121a341718ea1004a008401380c70192091499e52e982b2055c97492af1db60af476752af810e1a2434682e31d7a02444298283245209147538eeb0376072c1388e89007a3bc406e840d01661ba440986bb255d4ba626880651d421a2c34492410126108c1fe835b25d209a414491fb1db14ba634484d124821de62118778a4833b5c15e8ec4a4531a34048868905060914019868b08460ff2750c2e302ae39ce739841b09a2021c08d868b0d12)))) (q (q (ReplayFast.packedGroup 6 0xd0491e808704e602cc37388111cb21c6499181a488f3046c343815f04f61a3419f834b08f23b226f4d255016511e60af923d084a11e4653c18102ea39aa23cc15f0d1a09ec08d8687067e0d2c74e842502be1a3413d811b0d0e0cfc1a584791d9d2556135920688f3057c21180c30d1a09ec08d8687067e0d2c043847904d6329c762836112aa3a82653c6890d1a161c302829104823afa4aac021010e37a223cc3bd01661b9c375881110021e4c3c2872708f238cc009820c88f3178491e858726864cca0afc4791db2046c345868702be102c29289550836107477e49558816474a0afc15f08f249ec010868b0d0e1a2434680c3019e10849238ea51dd2163c6a88c6f1aa616fc1898ed5194e0a44120415f88f23a940bf80871dea474c6ec80b30042046c34586870d1a057c2c7895518de354c171869f1dc63af20afc6e910261c3c0bf8021010e3a3c171815e9deb05fc23c8021010e1a2c34386890d1a030c0678ef51bb202cc37388110dbe3bc477b869f18ea0b8c75d922d0ec13bd60bf8479010e108c7748ea506c209c405986eb10021e1442983a907863bd2429c5871de911e623c8853081649ea429c8531d3e11e408d868b0d0e14940108087084a10847708ed70b1e0d846f48ea0a4af204c3c64853881e11e408d868b0d0e214c29251fb812209dc068485382fe11e404384251bb2214a773c0eb0a153b8e13b8ee29dcb02cc37388110da601cc00285e49dc71a2434680910482398e14980d09c631d3c202450b86ae06ba23cc021010e1a2c343840f077a11e48e98dd91c623b6c74f8ee10302163c0598d530dce1bac40888010f261e1421884ff0a1538c623c91d31bb2103c043817f1675387634f8d529c37150c010868b0d1a3bf47388e8f0a623b92285c3a707560d6c1b08c57250e3bb223cc3bd081e0084043868b0d0e142c76d8e9f030211e47708dd90b1e02cc6a986e70dd6204440087930f0a10c427f83aa88f3103c010808708463b5c1b08de91d42161c23c4de98f063756409878d07c91bfe6ea8de11d61142e1de840f010e05fc7188dd901661ba4409870f1dc6142c06480210236398a285c08702fe02cc37687f10f7e1ba4409870f019e030c01081530d121a342858de90dfe090c12284831c3606ec9448e1c9dc71bac40087850dd2204c387817f077a103c0108087074e00440ae4ead86ae0b4a054c6e90dd6204c400870f0f0a02a41d34e31884605fc20780871c6202cc13682711d2a3a4e6f084049c63108c06483bd081e008408d86e90dd6204c400870f0f0a02a41d38e330c0a398c71885871d4e120c70e4e319df6120c7184e6f8192398e09b817f010e03b40ae40a982fe0084043801106c205841718e6e804302a474980209b9b02cc92b812c8ccb0a24301402180421a2c343811b0cca14926e2c15302ea4a341648e5a9b7b48f476c4c578d161a24411c09307f9199608d8687019e1a3405486651db21b0619f834b1d9119960548021084236f43328ed705763b12332cdc51b7a02a401084251dc21b0413783bd0816033c06484f7010e1a1c344868d06c216fc6438c571902160c2c686070b6216d463f820f190a190c0dd91db045a4a0c411873b10222094400879310061e142188665092a0e9a6e2c40b010e02a401084251dc21b04137815710a702cc37388110f26214a6dec0a900421b0421080cf02361a1c3468dbd25d2008421280a91dc2033c08d86870d121a342df8c810b1e47ea6dec0a90042109477086c104de102c067808702ae02cc37588010e4e4a8499b46c181521b0497f8dbd1d611b060548021084a3b84210840b019e030c043811b1b9a37743608de11d623a5491e82731d5a4aac36446c181523754360923d02ea37126eec0950809373634386890d1a3adc76b824105220cfa360c0a900421094770840b1ba237341398ee68153008436080db01aa03746ee808d0ec20b8c069811b00d21a2c343868d0152148498891d3261e3bdc7318ea507fe14f42c78ee307b63152988c06704f20342054c021084202a2987d1d30fdf3ba477b85bf261d1d866ee8de11d7502a636080dd01aa02a405380d302fe0084344868d019e491c7748ddd1bc23aec17185bf07c6204c3b0831d166e0a4403587ee87c71c3c39c878d07c54c3e344868d1c263a92771c3c1076e3b8a360c68b00421a1c08d92450d814be61e4842aa5d7024c3458689258f0ff41b2802704f24a6697980d08d83008408d868b0d0e1b042058524a4cb09e4930409b82fe021c04d46c18042046c34586870d821492759c70f25311b06360826d010e05fc05986e910261c3c39c878d24ca0f8c963806705c6033c7598227048e02f4067808702fe02cc37687f10eca0c7294cc08725314b1e93286c104da021c0bf80b30dd620043c286e910261e3439c870f05c60f8c9438ee91c664a66008815a87c705fc04383e2a4cb1b04136808702fe02cc37388110f260084429811b0d161a1c2929247884a3bda429c68b0d0e4992360c0210d821a2c343811b24891b0601086c1264e214c13a817f0042021c05986e710221e4c923926ba5fe1a2c343926aa4f7046c936526b9d7649961de92eaa48f214c13a817f1daa3b9e04886890d1a09dc1218de10482091412381bb010e02cc37388110dbe3b9c01e928925313b9e37388110dbe) (q (ReplayFast.packedGroup 6 0x3bc42c792050d3e38ac2418d388d73033c06480c30d92046c345868d0d7205c4017820f18eb481496247619d82163c74a46b9877a037420580210d4a393413a86b925fe493c95884210ec11ae60108e4d04ea0ef406e840b0d4a1a2c3438e390b1e1ae495884211c9231d470e46b98042090c6f08e371b82084435c4c758042393471c858f04ea0374205868712b2392434f897919052cee1388e948d93008408d86c9241e38fa364c6fd0d92474a3b0c95918d11bf6010811b01ba483c72246c9804210944ac84230816030c3b0826d0112046c345868d01661bac40086fd0d92391445f920502e238ac07680fb09064d7470346c98042046c345868d0d92390c775920502e238a407680fb09064d7470047618042046c3b092ff241e38ea4afd2430da5214e010811b0d161a243468e3f1d62023c4af4761a3a61d8413e80210186108c2128c751676256413888528ec3035406e876090a7022c205802101661bac40087850d92391445f8853240a49bc7154c758042046c34586890d1a38e44af8e949677008408d868b0d121a347218eb712bf49a40b849598306061c71692051c911b260458b3a8153022c3648ea08043008405480db1d1d23ee74f8ee10d161a242c78d508e531ddc3ba8346804302a406e80d500421a2c3468ed90ec20b8c59980a900421a2c346806b13a1089634f858f1aa5057e059836102b102a608d815f0152103c205841525d63ba2054c15f015208940bf8dbd1b891bbe34586870d1a0b8c34f8c74844b02a40af8dc90152057c13c822524c23b644af815f04f202a411292610e510896054815f25fe021c11288bf0bd202cc76c86e910261e3405488bf02be4bfc01080871a4a1bbc21092471c4e3ba245fc4251de10896054815f25fe00841128ed901521ca6010868b0d0e1a3439482e318ea1a7c77b47298152388c0af4225810e108c7748ed91d760d8413680b302b3375437440a982be046c3458687015205640bf8dc5247a149423c4159844a057c0548159057649ec7674159844a1ca40af811b0d0e09e4346833f247a02a4010868b0d1213dc2a18e3302b20a444ac8223117d0896054815f25fe0084043811b044a23ec2f480b30dd2204c3c6895f1d623b8471392eb1dad257e0af92ff02361a2c34385250ddf1bbc75e48fba4ca057a112c0a902be09e497f80670042021c3458689044a17a405986e910261e3447d8eb11dc2389c76b8093268923ee054815f04f24bfc033802102a6046c34586870d1a32b407580d111f6257c34f9316995b1bb43f887bf09ee057c97f80210d161a1c3468e1b0d3e31d42848ca785c614c472a49d7811a024c202422582be09e4054926083ff32b40d440a98152057c08d868704f21a34164833f06820c3c91e8dc505764bfc01080870d1608940ff8ca713ae1084394826f01661b9c374881110261c643c6851b0a4e389c72f8e29027e06a2394c15f05761ca2653c3bd0042021c27b88a704de02cc37588010f0a496434586870d12329a112c0a902be0aec2128ecf0152057c34382c9084a48f42a1830f1b8a4bfc01080870d161a244538e19016638cc1128d219aae351427f8d209c671a2c343868d18ea31ac27f8c609c33108c054815f05920c3c91e8dc50dd6200437e8e191cbe38a409f80f31c3f120c0964e198dd2204c3c68021010e3aba453c5430d16395470f85310906346a054c15f015205fc0be8e191c4902a60af92ff015217a401080870166229c37488130f1a38cc76d84211dae3abe1b083e49c67057c97f80a90bd2021c05986ed0fe21d9437488130e721c3c45380bd04f2008469282e302c2003c9964d25a5fe3af437388110f2649aa453c3bd0152057c010808701661bac4008785114e3b846928e1985823b0a692c68b0d0e1a247128483194f34841d585e31a49229e04380bd02be09e403388a705c64d5a453d32f02bd02a621280a908f305fc0c08eda8153021c05480b308f2229c1368ec2914f057c97f84791d5d1b060cf85310a861b02054c479077a10940af92ff0dce20443c984311d9e108c1de8eaf1d86008434586870d1a02a417184ff18e911e62118425017a057c13c92ff00ce008404384790166181410782c10392229c3458e1904da389476f8ca71cf938663458ebf1c3e39d4653c483042e2daa4a8ce5b04da395223cc47902be0ef408d86e710221e4c16084310a4e25444adc357036d254672d8e6b1c32120c054447982be4bfc0108087033e150c23c80b30d8214c4453cedb04da3af2360c68b0d0e1a243468c6b1a92351411283191d6111e60af83bd0dce1bac40888010f261bf41609343259e38b20afc15f08f2102c8e9841d03fd11e623c815f0d1a09ec08d86870d8111e623c868d02be09ec08d8687067e48f4010868b24da150c4538e531d4e14c44a88158914f48f4653868d04f6046c343833f06960c3c01086210d1618a433e8e331dc218140ac867712be229c4ad82150c8244e2719ce8f02361a1c13d868d067e0d0491e85431c66275a747c11b0d0e09ec346833f069648f472c4e33810e09cc05986e710221e4c38c80210d161a1c34485311a9235140d485e31bd201b49a1447982be046c343827b0d1a0cfc1a5923d08f205d472c447988f2057c0ff868d04f6046c343833f06963a7408d868702be09ec346833f0696) (ReplayFast.packedGroup 6 0x1ba440987390e1e1b9c40887931d9e13444bc8e550dfa3afa1adc27901d20a5c12392ff12a2150c23c835b01661b9c374881110261e4c3878739114e3bc475d84d112f30b8c95d800f02c1229e4538efb077610b2453d2ff09a20b0471982e3114d089e97f895111f60d6c113495184da254475e8ebb09a21b0247dc279081649821adc54325fe23ec778835b1d7523ee97f80df1caa0d6c73542278fde03a423c92ff249e188434586310d1a02cc37488130e721814148857d11f63bc475d8e8309a20b8c0df8c6d1666079411348fb8c6218842be80b30dda1fc43b286e910261ce437388110f26150c97f868b0d1a0ff44bc84d111f62ccc6538b7492f309e497f8ebd05c60c7247dc68b0d1a134447d82e3037e089c0f28c6c91f71a2c72a8ebf0a624d0c2d38d4087fb1a2c3468e751d12394417184d107f91ae60108d9b05c61ae245fc0912285134e031805100f5133626984cd22890c6e07181ae84871bb405940a9809a018c91840798d121a3403c80bf019605cc0548e3f1c8638e4045827124e20c6c72682431bc2090420c8e371b82091c021877901b239123f7c05123191bbe0108db7263e36b2364c4d10dde1b223b0c69f0a62352237fc5450a351ae62a180210d161a3428f8dad1b4e36441fec53118d50d6e17189788153021c03c8173019a474c9938dd901523b5c74f8ee11d560d842c7835b1c4a03cc1fe85bf1d621bfc1218e7d0086005435d88130dd21e0c059926f01ae4ce21fece9f019a474c770858f0d122be21adce9f019a474c770858f0d16049493384d115bd02a63148079019a474c31a80a91dda4a1c16d8ee90d0e062c0cc8e5f0a863bac298869f1acd02a6314863501520b6a112c3d5080102a603c80cd23a6032c05f86890d1a062c0cc80a90fde08943b08ebc844b09140abc0e900ed02a6010868b0d0e365c6db851f044a36b203cce9300f101de012801d00ed01e6344868d00f202a418d817f1dae3a7c7588ee10b7e23ec2c78157190102a61ad8e3f015225621adc0a908f101e631a862905b601e41fe831b0d720d6a364c6c91df90d6e45f835b22d218d43148eac86b71a241ad8dbd1dad0d6e345868705c632b47768e7f0d3e0d6a656c68b0d0e14943f7c2e30d0e1a2434687ef0b7e321c34f8e728fdf3bf426886c98a8632b477b431ba69e0c6a35cc3fd00f222fc692807907fa22fc20580bd00ca1b2492787ef1dae3a8c6418eed05c6163c05986e90dd6204c4008eb30f0a1ae41d447ef87fa493c03c88bf0d921a243f78dbd9d3e3b842c785bf15f11fbe17187ef05c6102c344868d1b7a16fc1f18c8110261ba405980df0b1e394a6dec40b00ca39c406f80b30dd2204c387815b000603c493e8e111bca01549184cad8d161a3417186ef18d614c473848bf80421a243468d971b4636946db82e30b7e384a1fed1d307fa008445f8d251b1d22fe21283fd004232b445f8d251b5932b60108d251b4922fe1fe80790d92493c45f88130e4a32b4692c065026e006c8f64cad8042365c0e1820d1677161c3028db4917f1344205878d1d5d0ff613e80650d92008445f8d8f1c8a38d407480df07fa275c06848bfa3a601e4364842507fa214c6418b3b1cd6037c45f4c839dd2037c72f4b3b85c6150c4bcc4d11c65214e76c80df1cb505660108d9101be369a03cd24f02b200846cd8eb71d82106403286c900f202cc4298eba8ec33b043b0930080f300846cd8ec1083203a403286eb10021e141b0876107520ebc03c801b026d0206029808082b300846cd80e900ca09f40ac80d1005204da0acceb71d7610340108d9b0d92493c21281590166214e06c8dd10def013491841599d6e0d8471d8ebd09a2103492781588d931b24136826b1d3d1b2659d8eb087fb1094205924f01661b9c37586ed102220043f887930e4e1d941fe86c90dee391471a8e490a6210ba37bc40b01661ba440987390e1e1b9c4088793084a02f413e82970c0a091c37b82e31db2396c76d8edf0dfb0eec9a146f7844e003c0e181611d46134475346c98682109420580bd00ca1bdc9538e391c8a1b2472446f7884a102c05e80651d3e3b6476d86c98bc200840e1820d0b0e181499993431b6a1ae61d7807e87fb1ba4409870f1d623adc71d8ebd09a239ba08dc7f10ded02a621291d28043046c90780a907fa0aec0108e3c8d4b47241a582d687fb02a4010811b0c6a18a4343868d04f60cfc1a592cd05ad0d6e2928eea81530084352811b0d161a2434686c9015238fc9688ee1011e05c495c803101f637f409d835b011209bc2df8ed707fa102c21086fd1db23b6c1de818524050d6e054885304ee3ac2054c6c902361a2c34486b901524bfc9078c8301264b1a054c6b902361a2c34385250d92376435c802102361a2c343868912b202a404983fd00620d6c1b291eb1c8239347249285076e107434f83a912f21e1440086eb0dfa02ca054c11b0152483c69240a98d9200844ac8dd90236483c06e93270042393471c8e430b1e02a2641c02126a11ae636480210d7232b44ac8c8325fe4d2497f8d25240a1a2c34680c3023605c40768cad08161bf47788e2b1d76120c6a8c089252d34960108e4499071ae46418cad819e030c01086a502361a2c344868d248e10847228ee902e216fc01782451d75320e36486b900421a1c77b8e451d4a))) (q (ReplayFast.packedGroup 6 0xf9a1f2c08b07c90fa604583e88133021404c42b18c8e0ac2157c647055d0ace32382b288c3191423044658c8a1192231c64508c5117e322845e855b191c156422d811208b21f5c08b07d5199e32086668d4319fc35042e58d0a0b9226dc68309b5135e34184d685d71a1417542e98d0a0ba2173c68505cd19ae320866a88bb191422e46a38cfe1a8a2b8c6430ae115a632185688ad7190c2b543238d0e0c8a3f9c06524bd1fa640487fc8f5320243d4470790121c1a3e9c8090fa51f2e40c87f88e8b20643a246bf90021afa390c8010e411bd640086f48eef204491346b790221ada3bac7770ee91d7e3bb875e8eaf1ddc3ab474b8eee1d2a39ac7770e691c2e3bb870a8f931f2c3e447b98f961ee23d5c7cb0f551e8e3e587a28fc71fdc3f447df8fee1f7a3eac7f70fa91b1e41286c68fb720943f1476b904a1f6a27ac76b09e91fc63b587f48f871dac3e147998ed61e623bfc76b0efd1f063e087f28fc31f043f047bf8fe21efa3d7c7f10f5d1c7e3f8871e8bbf204c2ef46bb90261aea3bdc8130ef51a5641086948fff207c34a47f9902e1a523f6c81d0d291ef640d86948c3b1ffc30e46c78ff218722efc7ed0bbd13d63de84f4802b1b1c00a46bf8d7e005235dc6bb00291ade35b80148ddb036c3764b3b81e64822517c647258125e634192b692b319fc96149518122468247dc0912339229e048919e8afb192c2be45d38d12174a122c091048908f6048823c847f024411f424181220902429c09122811ad634386b48d631a1c35842ff8d1a0bfa357c6870d5d1ace34386b28ceb192433a44718c9a11c2273c68b09cd175e34485d689d31a2c27444eb8d1613aa272c68b09c901fe031807e81470234051413780ca04da2c0c64b0b0115fe325857e88eb193423a446f8c9a11ba239c64d08e5175634485d48ba31a242e8407b80c601ea33bc6490ced19e63248678860b1a3418243018d1a0c0217ec68d05f91e46047913082d7023c0b54169811e05a20b7c08f02dd13b634584ec82bf0f840af46e781221b9a3c6c17f12b11e16028914e8ecf014c8ab4765804236da3b1c0211b551d860108da68e9300846d2473f8042366a39cc0211b2d1cae0108d948e4f00846c847138042362a387c0211b111bfe0108d808dfb00846c746f78042368a377c0211b691bb697b806e8dd7155c01a46e98ea61b0e3fb87488d4b063c0d746358f2610ba310c0550231147e0c7853d03610ff629e818f0a450c8e2fa86b486432fec38942258f821d9a0b8c27102fe0b8c90383230e4e20043b1415f80f218d4314815f240a1a920afc17102be101491c86f6841f1dac3c841718d92057e346807904f61a1c1a5833f01720314310815f00f21a3413d868706960cfc0cd80210a3e1a2c3448ae082bf3a4c346807904f61a1c1a5833f017248f415e928d017e057c14b80c5242e1a5c3f7826682bf00846cb8d9b04d616fc0af8db682db0054361872a816703bc09c812a80f301e495f83fd00f202cc0108da31bd6019c8c540b387fa019c03c80b301d20892059c3fd00f200846d281711b6e008497f8d9b0b7e10641368d9102f2022c0ac80b30dd2204c39c878d041e05b412393290451083e37687f10eca09b40108d9102f20d04190869f1b5a0654907417184f2019c047868b0d0e1a243468603041e033401781708dcf1a243468a2e8d9300846cf46c18a6610aa2f4c0fb00690ff663a807887c707a489f4225811e1a2c34692e082bf022c01086890d1a09f46d38159081a02cc37588010e4e057c10681bb038609146cd415f80422cea03cc15f00f200846c7806701d218820afc22500f2057c0108da301ce019c310435b831e14fa143c2870457019c107422582be01e497f83fd0bd20894115827900ce0d6c00e820e84570b8c97f924f004236941b080211b6e16fc20c80eb04f20f8c14b824704561cfc3e0878f07cd0ff60af80eb00f2019c01083fd0c4236921fec07902be03ac033822507fa188690b840488f3062c06843fd882a10141b080211b4e18146da83bb05c609b4075827925fe493c310868b0c621a1c344868d07c60a5c8fc82471b2a15f40df92bb0e7620043c283a90c06109428f8b330b3631b21f1c02106ae367a112c07902be4bfc0108d9b044a008497f8d9b06b703ac924431d881a106477b4227817202f42924225809a014c203415f82be01e411380211b4603a403384050c0e0134112807a82bf057c0108da500f2089c77692ff1d6e05fc2f48279249e3ba4641841301660d6c07482790dd21bb440987f10e721d9495d831d26550d6e03391f682bf089c0af807925fe493c1ad80e904f2019c34586870c0e083c00e807b07ae1bfa18ec2e301d205fc13c829106390d6e0bf92ff0bd200846db8d9b08320f8c40986e902b202ca113c15f00f209e43438689084a180a0afc07925fe493c23c82271dae3b6c2688edb082e396c97f8ed910a61b040af422780f24bfc1138eb705c63bac72f868b0d1a150c7748c7b0a6231ac2828c62844f01e411386ef08f24bfc92787ef0d920d6c73580df081a0ff2364cef10d923aea1fec54326920ff41ad8efd1d7a0b8c2df81bf0d734a8c116435b8a861a2c34384d10d923b043b08e54844f11e403c827925fe493c35c80e911f625441138297048e18141ad8ec90dce037c72c46e78166) (q (ReplayFast.packedGroup 6 0x1d329bcc13705b549261839248a6ef29dc4c9811515854dd6430811510e122b69ba88ad03c623829bac1eb03ca22529b9c067045600ac0685371900a1f442b4536f8d1a0c1c34d536d8ca644929b5c04f229d4da625c91e2a6cf0ddc9b2c54b0ad14d76306860f25ed4d6e330832b0d654d66328912488ab185c22a856ea6af0fdc203535389de13ec26a43918f9e1f6c2e0438187020e4401a53518bba079412951738c8e45ca9a7cf65076e43529a6d0cf21ae16fc8704e359c6a01ca9a2c09301224d129a5c1e50ae14d262da8676a4d749ac29b53478b6a12fa9a2c62b0bad4d0e28e86b4a6831784351533f8bc20c3c358533d900a475c9645339855e4cde3ab880f23714cce0468019012200ac0fd8266a663169489f532f896a11ba996c56b26571f543a95329a34e28ba993c3530d3545ce8b98a2ea64b192c34d5323900a475c517531f8a9615aa98bc093011e143c274530f89464c0621b845ea5c3024c04792e0a5f310d4248845ea5ef117c975c2af25d31d5c3d252e1888213aa96dc019005607d296cc08d0122099a72fce5f04cd4b5e3f687d50ad139ae20a8e6aa5ab099c968c019005607ea75fcebf0b854b3e34287caa59b024c0488e06a58f00e403892d50e793bb677687bca58b472422e52c38fa21f2c308856aa58309fc0e8822aa57f489409552bb84f24ada95cc1d703b218f295bc1c904551ade0de86b6a56703ac1ab8296a563163c1d552ab8116105c3bb52a783260be40b452a38cae1a8a94ac0eb031a0342946c0eb031e0342944c27704aa4a1e0e5823ca50b1dbc3b891d7100e44aa8bbc59922ed4a0e9598802a50344f4333527d8a9615ba72cce59074d49ee7dd81431f4949ce96b84d6a4e3016c08f526f84f60a5a936d335085949ae3e487fea4d303bc0798fa6a4cf1aec36a526581de05f40ad9325025949862bc81faa4bf017c01a525d883a160c1d4525982ee497409847c789e614d43e287c70f3a201c232845f076a183489252558b860c3c11082fca49f469c3b85249864a0a8417e4e89861e3a22923c5490ad548e621a848b08bd48de23b845ea46314dc916c7c91055489e3cf8828a4371694892412381f605a208ec1230036047290bc30f12b1483e1c48474a41318dc2bd52078882478a901c44108dd47de2d78674a3eb1f4c3f351ed8c3215ba8f5c6750c5615f28e9c5af1d6547263d187fea34313ec8cfc4ef0a6d46762208470a3231764751518f8a0a13728c5c44108e50ba618982e8a30f1a2434d51718b6215ea8b4c44122c70e4c23945c58fda1f8c2e247438fb61d0a8abc3930afd45363ae91a72591450e11a8302a28315442e85139861e0bfa898c3f709c93bf63e285349df7155401a4ef78d423bd62f086069de313ec26c4eed8f3e117a775c65123713ba6140833e9dc7068429d4edf86de15a276dc5550aa600d276cc44109c9398e1458e629daf0c2434d4e7d89e239f276ac5fd01a13b163a582509d870bbc34d4ec1891e3a5275fc7e30fd93af618783449d7708d42e94eb78d2a18248dc4eb38aa215f2758d2e522493abe11a82fc9d5b0c9c755c5f50d610bae14d82ea9d4f12e48d64ea5839608fa751c08b011239fa74fc8070fcd3a5697291b89d2725e4747ce830f693a260cf83589d07201c8dc4e7f8a96171273ec43709b539d63c49275243a49e400582069ce7006c0fa4e71a522208a737c05b03f539ae1b083c312bf0ea44af80728dbf492c36f4e5f8c9607ea72dc03f076e0ea472cc95f00e139560c8810102d1394e27087909ca303a4724c053229939166f080a28dd715643754e418ab618f271fc0eb035d38f633086ae9c6f12ec16f46b9811209b417186b89c6b486c1034e3386aa1a6a716c7e90f6a1352715d15b0316006c09b4e298bf61aba713c27b01d60d3c14b4e25837a392c90d82049c4703949264e1d805e046270dc3510d3538661e680710dba1e642184e1380364562708c5510af5381e2fa85d49c0313bc3de4dfd84fa0a5a634c41318d111e603284789bd7032c0d74de581d6329e1a78ca69bc3098c34d4dc5833637126eac35d074d37462fb80d08e37069c04c86e10e353726692839a9b8b0a248b14dc18aa2175a37ac6f50dc536f6635806e9b6f0a6c1724db5806607ea6d6c533034d36ae915820c9b4f099434d4da58ce6130a6d1c6490d35367e096932502b9366e01281f483fb073c0fe495580e6486c4aa4d978f160ea26cac58706ba0ea26c8c05701c609940514d8f8d5a148a6c5d1750add36262bc839a9b031a543ba83449a4b0da41b3863c995b01bc9128b3a994f06340d74c83809e4562640c7ff0f9214d263dc0f925b604da63ac0f9026d31ae36a86e10131318e09f8b3a85b30ebc26242d185a218bc16c4bfba4e60ea2412c41f26811de604287788da319fc368482182ee48da40fc0dd25f1207620893429037022c713409b84e2026a40cc67f2501205e04292d8902719fc89c48118b2a461a404c68d232102ce0bb80b2900305dc9ad473d810a1cf23fec68525291fe633f91f48fef1a348c747f58d1645c233dc6490cf5171e34085c68b8b1a042e245c38d02170a2e0c6810b81137634184dc89b31a0c26c44d58d0613522b6c6430ad915be321856e82b7021c0ad4229811208a20aec08702b905860438160812f021404b43e78116) (ReplayFast.packedGroup 6 0x47c18782a1097223cc48593bd119a1d4496448e580c60eec79046c5818a4d1c05b8839036e412c84588e50d8a04fc09d895f0972242c46693cb08da226c9d782b32457475c824c76f068d257e362883912be239409d813f018a4d1c05b81b7209612240318023002e12fc1ee836f209248ac08f93bb113948ae21a846123871e743e2903ea093008c00b811f277622a281fc4f30a6d257e47288390d8a04ec09f908b209612240318923128a12e41ee893506de13cc29b91c308c90016009800512bd1b1644a88e501ba422c0629347016e20e40db904b0192019c032922b208a411c81d8523042a103c2c386c5041609cc13890490d5a40fa915c06700ca008c00b93bd028a12e408f8ff91fd608549e748e5a11603149a380b7107206dc825806500c6008c00b88e51e4a4ef425c811f26e9239684580c5268e02dc41c81b7209648ac0318f5300ce3d0c2c38023002e24ac45784b91276047c4728115277548ae84593471072412c03380630046005c9de81390972047c7908f110b0e48aa845d3471072422c44a53dd80ca018c1dd8f34a1174f7484593e31141422e06280b7036e01b49ef81a121160e8c4b253df80c60eec7a953dd921e0e8c48b53d98cba19da9a5c5dd269548be9178f749e2f0ef403183b11e2d4e9e032806327b14d1e9a3904b275219cc9d388950192031425c852310da018c1de8f7ca68f4ea49a3904aa6eb4dd478553a98cbe0b7433b504ba39a412a833c11508c9412e9ee93df20ce197c8258675275216d442353a9818a02dc0db8017004a4fac10893a927d94f769ef9067018a02dc0318f9d27ba19d48e681b71e9e16d49de53dfa0ce22549f793df27ba42b433a93f1069618148db53f1877a0ebc9d980c5016e06dc0318f4f21160e8c91553ef80c60ef47ce53e1886a1172825c0632096226a917c5af0735396e1ae8e5aa3ef232c0f48914a0cf018c9f4904b8b6a0f7a4a3d32b05592316031858f1f41225683388c5112a412c4a350ad819203142914947a7ba018c7cb883f002e00944a382110cea4ea48614947a3ee42b244ad06727ba23148fb93e1018a02dc0db906727ba23140318017004a07ec4a3904b27da3e5c0338065042222a444c8895279e14e482187c50f9a04ec8eb8775055e0d1414c922ea7db0194031904f1ebe04fc83f504ba7ba46b49f44947802e00940fd93eb2096251c24b88a911be07a44b053eb80ce01940318f6b20ae04fc84453e185ba4f82856c841107e019c00b802503f6213c0f490aca097019c03280632095251e00b802503f6019c03280631096228446a894703d2412e7aa814320954fa69f493eb128a12b449153eb892e126c49353e9909a211c249884aa7bb032406293dca7cf04648ce5067918a419c88e53e3874622ba833c06520ce11ec9f153e580ca018c7ce847b1e654f8e9f0894527c60b74487884b018a02dc03181a1036e3d429f1d3e105ba251448793e31096031405b8065034206dc82253e3918a243c4a280c5016e06dc42581a1028642929f0c8c500c64f7c7be88c527be01948809061078211ec491865f23594f7e06480c50cf24f7632e8522a10f3dec0a08f28918b032406290870a4623129ecd3d727b23c4c032806327b704e479453d980ca4f5c0318f46a7af4f5c09f81451fd94f5e801813b20794f2e80593bb279548ae48b81a112c904ce106922b02654f5679781391e354f460118017023d41b6345869a92b704ec82e48c59072256c9e886730046005c9e688c502324f22462c06700ca23148369058a7a320e403293cd27a241849e9c13f21294f460318f7c918b04fc46290a727970f0c44d53c980ca018c79993d31ea141b6032906d0786085444d495b9072421c06480c5016e12e429193c92796256c9e853cb818a03242918023002e047c032806327963ccc9e9c1391e3d4f2e03293cb028a3fda9e8c06500c63d449e59044a79f22a40d08898a793031484380c90a464f249e353cd818a02dc0d853cb818a02dc0118017027604fc16e81b7023e40229e4c67321f54f1e32f8676a78b1a3476b53c386864f063ba882ca77f475c15753bd924e211c0d0890aa76304fc0a28ff2a11725140d0890ea10f4ec433982dd10b2421c4348839034221ea843c0c5016e06dc84348c580ce018c8458f51042a429a45bd375107122b645688b703c607a446253bb80ce018c9dcd00b1ffe085478653b7a5d24b229dac06700ca0cd415082daa10f019c0318f4d210e085485150aba15608547ae53b18cba19dc2da80c5016e4e9c0db93b12767214442383a310954ec6032806320ba3de409f9090a75f07740f4858112514eb61088f9aa757005c01281faa75316bc0fd53a780ce019419582d0a74b045491c4e5f8d32397a9d1c3d700fd001e36c8787077a0e9c0038070840f1b1410353a18c6e18ec0ed539f848a08fc9cec2a127370c2417f5399832204da9cbc35d07660e9a9cacad1092a2b9a070c273040d013602680e0a417014c9055393819a02f40db53918cc21ac2270c4e123d11e3e1f385ed0f821e3a9c7c4d102c14d8e0c3827526c54e3607180a2a7170db431e5389803a04629c3c26b0419367e0be80f30272367a070c0e100f54e1611487410fe217b29c1c39900b615fa0d6c1ad0a854e063f687e30b814dfe3f187b6a6fb39c4202537b8fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x25b43568f810b1e259238ece4500c63de407a80651e523d1c06f916b12be018c0328f2902ee1c72722d01b01aa0ef403186c9016e005c7638e451fc1406e1e183bd00ce406c9e790d921fa392c9e590b4a0371b54955901b01ea0ef4370803b07fe02647f0501b81ea0ef4032905d01de019c86c86d50da600ec87b808b06c21adc80d90b521de40d42024e1f830a387a955c3b7077a43ca8fec30f05a1366e12f8d9aa2d7149c8b54d9b802e366a8b5c531106d40d605b801704ba028a80dc08903861aea7f8c0d701313cb61a98f23818a3c6605b81ae9e2f031401182ef02d13c4606280b712e71a6c1a981ae92bf496c05946f58082035c37a48a18af6227631b84728b23018c7a583b11e9907164108f8f07623e6a07ac0f5038a4dd42c8483580ca018c79683b11e5d20861dd88208b23018c78b8f1a81eb164403683bd076e03d40e280651142418a2c8c0f5038a0edc2c8870b8906212a2c8c06526ea3fc2285cf110b1e3c8a0e2c89d0046005c8fe850b00c61c3c07a841b038a0ebc6c180650b220f0c8198ff3030a1c2c7dc8793818e02dc70d8de1052d1c2e031870f075e360c01c80d51c36019c80d80c7016e0a5c3028247206a09cc3bc459180c63c6a285c0f50836071444e83af00c60ef41dd8f210e160e4c285852722d5142e03188350b2201947858185018a02dc4b980df0a163c32385c3bd038a0eec031889d01ea019478584830836257c0318f210b2219cc0328f0b030a1c2c78680df085e1e4c95587771e3202141ff8efe8e1712240cf884b12960544385880f0cd5257e44e8027002e0ebc1cd81c50776018c1de8f210ce61c3c1b7848901ea031405b85270a623c344af81b68d9f1b3c33553bd827e036c9de53ed8eae0aca9f4cf13077a408a0e2c89d27d2071481153e980c622741de81c51e254f4632a91b8a77b03cc9de53b58cce476415753ab8ec636a434d434d8192031c0138c57069a01e244ed375113a0f041de902e913b018c44e48a1890622826c4cd8907820ef487c530180c642b4408930107723e6a99bc3b707860f0488b50ad878242b2980c06310223e7a856c3bd0786447a84cc5dd03d60acc78fd32b0ae138961088e249c074a0c6f74d8980c63dec1dc8f789b0f197433a4d83804e005c326864b073525ce3bb863491cb03240338063004e315c0afc15f0e9122c633093b4912b13c498040f5a6ea03d23fcd33725910b661de9090838f0ef484c41c588da4f4207ac0f5077a0f0c81980f505b207141db83bd205a071c9e59010838f019c80d82111151071607a83c107860ef40329031204640bc339853d200a036c9d88e031c0a019c80d80651fe6212c4178855074611fc24283a1224a200c07b81c704e609c481a90290ff2362207ac0631e3e0ebc07a86c527d2131478e40f580c6019c78880651e163c4c4588f0d02ee42b478e8f1b1e2e239420783bb0762037c33980f5074611fc24281c50b22071c41ac08501163bfc1ff8f188b23018c0338f1104e6181479141c782ee4b4c90e820c838b018c78e8f130ce6361c0338f111b0606f40e380f71e1e1f3c40185790ada44944b940f7838e071436340f580c6361c0338f1100ca3c2c6c1883512964eac44a827124f24a5c93a801101ea03dc1d685910b164d7a44ac0631e46360c44a53ab8b1e09cc93c9275075a004494b535fa24a1b1c40150ad8282236623d884a916314f444ecf1d07723c6a44acf1510261ab44a745398d9e449216cc0630a4e14e4362889526ea0b6478e48958a4e42b2410c3b51f111f1e2a585d90ad51bb634d835105bd14e644a889d0b2a208441b8025078222c43e3866b100a203440791d70f921dd429c853509de1bb40ee93ab0566236490188d08ddb019c9af86eca7d715242b446ed81b6019c032906521ca430c09f8177007a1bb41a193e384e21b6a458c3c1076e227441088370d8a019c012911111624eae2bc8e6e916322c49afd0c30422439244ec3af0d8a0edc1e183c1113a131488b4d898d5a215a44ec3c10d8a0ebc410935f078620dc88f4821906e20841e190329063475c1594821906e0edc1e0902d113a0e4c41093ab20212086033901b00ca3fcc2ca86c5042220c4458866b0c0a203481a87c9083a09cc4108538913b0f041d783b7205a019c80d86c51b124044108889ca15b1b1485653cf876e43ca6c4c027002e362244ec8b10f8e22729e5c57927554ef601c80990dc6496c09553af8ca21a82920c3f70ba142b62558493129520de362883700c60eec1de83b905b23e7a4bbc6ad0c0d24ee18991da918b0d841f24837875e1b149d784bd275e0ef41dd83b9084e10a436293ef215a018c0338f6b00ca3cc434e8661277a1ab4462893b106e25dc920866b02ee20343e4903ea77b181435853af87720324062889527de14749ba919ca483019c0318f6b1f4223141399240a6eb008c00b8118a67b475c156522f83d228ba825d33d0cd5257e326869b0616222c430885d0cd60e4c402887f0fa207ac2ee8570912b0ebc36284c4908f031405b81b7274d1bd604c86f5022d1b1606280b700c6225482593470d8a19cc42383af12be06dc1de83b11eea11b4845d3a72765257e1d78063004e005c1de83b1245d211e36285b5108e412c362866d0ce64d1c06280b700ce01940118017036e4e9c08682d105ae) (q (ReplayFast.packedGroup 6 0x505632086451835504e2ca8666a8230624068540f8f9620146f7540d822a2642a05c5871c79502633f87cb100a4d62a03c0f511993a7e74f936ca80b1284245894aa80703d4436540188ca4ffe97482b29833305460c93fb8c864f2a9eec8b727492fbe9ee93fb17dd4ff60d0898284ff074413f8244a7f702ec05c8245005e05a29fcc64b27ef095c34d53f58cba1aca9f9c0fb02414fc624f84a1091633329f7c49f0916279a5f7c3ef27ba1a2c12b8beea7bf06240da4bef81261a6c13b861f0c4e2fbc72a824503a20b6a9eec3ef0d16024c18482fb05f21a6c9ee8293254d4f7630f806500ce0b6a953c22f02ca03425f7c281254e064c01180d08b8b305460c8bef0c8617129e5c6810b8b17642e253a5a00e40bc2989036a733117c30d82ae8b8b152c2e2538f8cfe4d9e3288e94a5cb4b943354bef8d0a1a045f7530f893e128460549cb8cfe1a0462248e78942128c4e548e191c21764473478f88321e3a35cc17f0d7107be2cb81ee8e37035c38d400781ba001a97fc0e700fd1be613686f8a56313cc9d2482187862082955c4f1261d4a860c0938ea52b17649b3527d883a4ac291cc0d9013148a613d9294a31f10ec8c74ef189de3bc240ec0df1039206e20a881a9fe309bc95048178072205a409c64110253c0e02f8f0287cb10341f24521832a148278bc1951e2d20be072882e9c9b01047f84e438bb249f271dc10127311fde27992388e7b035439e47f5860e1fda010c0210fe938e6043808b1c86022471d92ff1c7248a49938e4c9ca71a2c346816f00621a2490680cd1046064c03c44e1832a13824b1c1951ca525462e5895090a709fc42948c3a796021404488c312c64aac4b44ea3810a0224444885f1d4622029e6c36508e54f2e46181eb12c54eae2c78206a70f139c31d9184a6e3021c04482eaa68f109414180d0a64f163c442530183d60942762c4b50a7d3a8e75181eb1d8a1faa955c2510e863a8a8f9c2a105a545ae08a92f8912707a444950ef896e19e2856c7d30ad541961959390a0c7166c0f285dd248d40d63e88730a03700bc00d81fa800b00141044fa18c760b5a7c9d22500e1081e00282069e5b070c9c34811a15a2042404d18504aa2022788d0ad1f360ee47cf44e182121382782c1bd04e20812781c2550af2072c0fc4f018882139a091c19502451de606c84130ef138f632891f30d410f961af83e491f7074447d437d81ce4e8a025c04b078e15941be4da59c7a0cfa290c42109c614826c1c55707ea174241fc83f1b06293c0f48a5e9b07078c0f28a76907f28cc52281eb14690b1e0498065059e0b1c8f0863d06da00d241bc62b0c4618c431b91e1106b09e4115482f84b21c8602c80a28e3b021c079817d247d1c2e2488497093a342235bd17f035d164607493a283df194c2a493710ccd07160e28937092a24d20e2c4a1091e2512070c58f01c103d603280f5038a07bc1e083bd20c907be03280631e620ee479741c78dc61c840f741c580ca03d403181c71e5e0ebc38e8713038a360c7d093dc838f03d4032871d077a0f0c834867301ea01941d781c51b06018c38986ed0e3907160328835076e0ef483140f5906e1adc0e283b7077a03d441f81c70a7a164488940f5906e071407a813b075e36922c8c0f5038a04ec38541c58d6e20dc07a871d105e04e40e2434d87623e620e2c1c5069a0ebc261864d1e2216420e2c063038936966d284c4838b19cc0e24ddd89e210dc22e46b78d6e1c7407a883f105e0ebc6c1813b069a1a6c0318f2d1e990d36031834d0e4d369638586c4907f03d409c882f875e4eca3c9c6a1226e46e235bc3af01ea369409c916b01be05dc1dd83bd1b061c7406380630e361e4c3778f0907fe3e5435b8e1b008e47e47b146b786c2018c1de83bb00ce3dbc07a813902ee037c8b5871b1e121bbc417840f01de1c740638e1b23f23d8c35b86348e37010438d479381ea369409c88370e3a19cc42a83af22d620bc06f817707760ef46c1848901de212c1ce8485224a202c40787330eea20fc6ee80470f261adc7c9871904e20d0c0d4479391ca019c03187931e0937760318f030e561e4a41fc1dd043e20fa6d2cda5075e1c746ee8d83069a3c426eec063077a3c041d78d831bb93f868cd84c29bbb018c39387929b4b377441b871d077a0ebc6c180c9004e315c6d293cd27be3e8633986ec9b4b20dc38e8da5096e009c0648c57075e360c3764da5875e36941d78d83077a009c0648095080a315c06280b712e64f7a7c9c0df02ee3cf620792529e2f138c0b5495b83ea15fa41bc0f5106e04ec41c48d98d8a215241bc0f5106e04f446c483792b61c7407a806326023e5c1d8840f1f163e8478b8f3d030620dc7c24f3d81de018c929808501163c1c1ff8f929e2f018c6d4876301b21e4c783483780c605f479e8f17106d3e8603380631ed609cc3028fa09c8b1f243b94d898c5a18ec16d495b81ea1c7403181391e9e36a43b1932700c603d409c8f231e9d20de03193aa8e3b03d4031871d106e256c09d813d1ef5256e41b806500c63ca41e0905e906f03d438e806300ca20dc79483bd12b520de07a810d0e3a4e9c1d780c5016e018c09d887509063df429e81b7268e131238ec0631c8a0194794870b0e3a39140318f79077636240338f6500ca3df429e88370d8a25ac168830f1c06) (ReplayFast.packedGroup 6 0x6e61f781210612024c0dc938702ca0a4411788711cc508be279809311c221ec73141b987de024c1178293227621c40dc513b85220484279809306120a4c1f792a70a8644eca0c84e6a54f08bc43d81b981a24a9c19981b8a91b165c9b65399a6ba4e62a45c48f183d52262ca86068c1b191434a87ff0f963a543ab87a3100a1834328866b225611742b28af6a90f0db42ad5485861e0d0a3f5c7290fd5520e3289462a8ff11240b384e6a8e707a4923544d8b2e199aa24c7550eae1e8c34a861308c5501619a93f38cc21aca8e4c6471d29470e27f91c30fed46ce8e48464903313fc93541b989ce18ec9cd41218c7e04840dc8291061220642a193c52366189c1819473035d4f762ec87caa36706240c6830099fb0ccc17e481990320c240908887032633f2443c309110e0bf240cc3090242206467ed185110f189c9e248198d1a0c246d1812103720a440a9816b00620aa441182fd28920c3c8d98a6f158e221c67e8d051a12342c67885d90a0a2062443c647110e4f742ec8ac2a7bb2b2ca268818910f340c68c8d1119f213ec32c8886a3670f8432291b30d024f7489483430bb21dbc56e87b31cf94f763408645154217643ff87b91cfa2a72443c5d90da106e60dc863f8c964f120dcc12106124e1c0b283ef037221c40498e628373024c09083ef06124e1c0b2829111c218fc3468da328fe005c9f9888710f650140dc8063002e009432393dd097a07ec13383ff07ba165443f885903d25206340854b0bb23c668ba856a91c3150c78c8e628c7f29bc049812107de0c249c381650c7e237c731463f8d1a0c246d194150c7e272ca3f88ed11c223a4a029366a8ff0484184809307de4e1ca19c1651cc518fe18483ef01260f84a1993c50c3e1abc2f08e630c7e221c43f93818d02152c2ec9380a8fb4dc44335473817251caa3dc8050f66449aa3cc5a90b3a2e02a3bc64d278947668ec866aa45b48b429a53cd812600d408c93cca8eb124c69d425d84ba10222f4c09308de11c41b285e8a8e705ac05e80311045347627f8d1ca8e305ac06688229d071d743288e82a8df0c2c6d1546d88e6507607d8118a82f19043218c3ca7f30e249fb80fb08e53b5e345864d1dad24be07a892e921703d4485492d81ea24b29fbc389023211ca9e5c39508114bf60c9833e9c8b39141a34efd8f663bf22e2c10d055d009e01385c4a4434bf48dc51bd892a33ca8d8c221279519a608a86689cff176473f4db785be39da5f7c031003e047a2e2c0c910450fb61b6882282432fbc1f681210b893696340854f0ca61feca2f470fa37a36da090c64704420f840908da527962b0c090870f1b4a0f84110864727962b7421b8af7151a0a6c57886810a9e195ca0b4da5958e04843878ae1044236945798aff16022a448d8859715f146c61488aa51bb30c4c6f791b11b6d369621b86830c8e36942ca85b514922adc5798b0115222be40f483770536152432b92210ad9369637b86068f1b4b248ec8dee8e1f1bdc35a8281048a00cc41180cd0522369237bc423050650722e2c3ed17de1714090c27727ee16c49fc864b04fe091c122801d005e00cc0ec81cb0242208c2bf80bd019a108c1ff807b04ae0a4434d833f0e1e1d843b28dd90dee1bfc3c680410ef14fde9fb8245019e208c1b683650af54fe634393f8a7ef07640e5857c8b8b08841f085c50c8a4fdaa0ec2450066208a747c65109423a3ca114829a83a20a2a35c48f094a332a8dfd1bf0d4551a62ca9358a8cf0b54a32c191020205aaa31c4a11d294e668dc880523ae1e749cc54618c36117aa07c67f281d517e4028666a8bb35ec6aa867f28a9516e40a87b109aa51662828d2aa8af47242315455a28e508a9bfd37f2845514e3398f46a8a31f9ca27d1a70565513627d84ff19dd4fbe08a899aa523128c9f743ed97de0fb4948543f95f650de55c83a315ad50d64188804a84710dc9a951b5886e4d4c3289434983311741d8853487db108c1f680cd017a032414883090d1a512460c8f11835e150a60cc25908121a341848da3052208841f0944d183250dc99291b49023204478851b58c8e0dbca1f93cb15862b9c15491b527360c3c57b8af50ca21284a118342a36b054c8da848b094234d28dacadd086e46d473e543f95422a9c5548a390bb2152c32883e2a86f1a3418493250d1a0c246d18ac715d62a94154943727360c3c1a1876d160244d44ac8ad4a86f054c8d9cb0115fe1944a1b4c198d1a0c246d18221264a30641878a7514fe29cc53e8a77287e28d260ccc1905524e6c0a98a7511ce29fc5398a7d14ee28d48d98e7ca36b46d422e544d84b210241188093006a0e5c1c6868d0612368ca25c5b70c0d5126a188e28a88f14146945445822a261aa21c4fb1c0546ce32891b2a88307a457954338d1a0ce4a19543f89f61694701529197de208c12c929087c716941f1543795fe2bcc52485a5286d46ce8d9921aa87b197c31e543b87462632a1cc01f03f550de5708aff1cfa50d68d98666a8671acca18c61f0d354fde9fb8a7a85d70bac8de8a2ea82f505ca15542fa50646e2a16c5af0af950ae2a785e30b8d50a632a8c26a7ef4f2c53b4bef97de139c312868b27ed509e1c68408a84b1d5c15754239d061dc2a10c1f30afd507e2d8838b07b950764038deea837469c157541982ca06baa0bc7e90fcd))) (q (ReplayFast.packedGroup 6 0x32ac5bb854b03d20d1c2b594998fa61dc25a0d359100a203c3e88775068e32945a0854b03d215aaa2ac1b902424a9e2788a72a28b06e40908d5989e22b92227c1b9089e192c9988d49a6de52925bac5db0ffd1fa62f186570d411c562828d268be3079489f444fa66206e41f085f10e2a113c27886810c8a1fa4a5c85d9102a1ec4a118aec8fd310dc27886810c8a194474787e90bb2152ca4c87bd1bfa451422c87d31ab11fa65e985db254e37f2227c44f0d2613cc6a38bcb1a8219440f5854b16e9113e57186810c8a19446a485d90a9652643de8dfd089e1f4c3f484591ab30aac7214d49979a35042ed84a11bf91c56a5f871507221a043228d4928aa30d26a4ce8f14e91c56a5f83910d0219146149483185d17c61f08a7f1a922c0c21b94bd0d0219141708af70bb24e049fd94990f7a20541378111100e1ec426a8e7d083e06040ad87150f8251342f84d49a97a1a043228d491ab2353c5e884a10bb207ac36554c38c1e0ab2a60c4f109e62b6a998c1b9298204842788ada96eb4cc45ba54c189e60482a5fc4f109e630a2a5ec4f109e635229ccc115273152ee3d89422835b0c1c04981ad26de150c06780cd0c4e0d3c8d582fd02d600bc11f54ab904652ac73854b98d0219146af8bdd1a9a52de2ed9454a96344eca5854b583d65202a4cc6810c8a5262a59c5db175106b6411801f1ce206b405154b1904639c4a558542a55f4c0c95754ad8846181aa55c01f2719529611794a3a276208a5b0c1e316c1527e9758464a91f1f843c44b1583d22c5295ec4ff0d4106e6a0281b8a3db130c29f476b8ed6200a5cdc6532579116e34686b50d5e18b430f8ec309cd0e462ec85db173506e60dc845b0722192c2b7936f15562b2c52b8ac71532176ca478ac923da2b0429f85430912067ca57548f87de523a8f6c3e10ca212ac8dc88050fca2384562439188b606e41f08a6f1596295c5638ac30bb607ac1c8854b0b2a15ac8f68ac49df716042be83971df50e462a594ad0722181aa4dd32b05654e1e2d28b5e9bfb19fc32891c888b706e422d856f0c964dbc6fe845b07de4e1ca47d31b283130663e487a318314e1e9c381b908b615bc1f0948f29361a4c2798ab115da2bac2528651237220143f288e115d1526ea4f949b094a1284558549f8cfe19141f08aff14ca176c3f687e311c22beaa4dc651237220343e488050f3a19fc8e4949b0bb62bac55b8c1915a9526e32891b9101a1f24402879d14ba295452c8c19886a13fc60c548f94ce2bbc5818b0109e61a042ed948ea70f06e422d856f0c964dbc4e58a7f270e37f629f854301d637f29c3c1b9149e29ec2ed864507c229d427987ed0fc64b126fec4c31bfa506242ec5af0cbe1fae25f86748c1b123c2528cc48adf0e2c2049251283d116e1f783f303721a3422d856f0a7e150ca4f860d0fd621740f5949b15fe4e1c552549b8bba024c1f0854b295a1f3c3ec87db0e9617042f0860704a6025420483d10736005ca4d8aa911c22a8aa4fc3410a8651a60758deb052d518e39487d8a58b238453c51b18c8a4b1242ec68d14ca4e1c52947eb8d1a29f49c38a6a8c1b2a84a4b8af48adf06e43068af30c8a29ec5758b0114c613cc33f81eb0bba15bc34a836f0e96102404a82528c1b116c0dc860d07c21fac42e91b109e607aca0682b329561d4a94ac54b0bb216542b58ae923db1f3c3ed88e0a36307ac2ec86810c8a52c243fc115131121763228a6714ba13cc9c085e314c11fae2ec86810c8a29f453a84f327021fb42f087d5238a29b494a85a7146918363228ae714be13cc2ed8a77107e07dc9bb94a288b706e4a3487eb10ba14fc2448b0114c62bcc33f865103d6177430691b9100a1f448eb82b3055a116c8f6485d95e62bac5808a6309e6128433f85dd0c191faea3483ef0372024c3f591b10a7e150c244887f0a96176404983e110ba07aca5687cf0fb617042f094a50c0d217642e949b14a521fe2a18aa110fe526a8d8c7eb28d206e4a31864507c246c40f594b309e62a7ca06949ea967176434094b18fda52ae3ea94aca36319145298a5d249213cc8d847eba8d206e41f094ab0a7e150c244819f296217642a587eb294b152c2ec85950cd620143e894a4a9632bdca57c651244152aea3194ab091e128456754ab8bb21a0430684f315de297432881eb237220143e891d71c86116c15954638d0219145738af714be13cca315469a8d229eaa52c83f0ad551a60dc83e114ee293ca55853f091251a4a5294ac8fd7181c2f087eaa95b152c2ec8e430ad60dbc2ca84090c0e02542f085c10e86094aa34c54b0bb21f3c3ea87db101617042f0860728d229faa55c64514fe29d427993812953178c53c54a789e629d2a52c1e51469528e15987570d2a04746f954a1a8c20ac2a4fd2490442514473f549da5d645aaa4dc1ab234952662ec87bd234e201c3cf82b3055e186c30784630aca199aa4bc64926dd52562d19294a8c719442ed9462a927197435743918bc20e42a48c4bb23595136329944c8fd71fac2e05413a826181a2b7c6450f7a1f4c2b7854915f1523e3228afd15de194ca31538b86d64e2a9f6d3ed0d2950662d78606a70f0c1c6d152a7891e1284693422f8066007c117513b819e256e05e829691c3153c2f185c090f716549a0860690e30c1c150832505fd08be1b6836512b5) (q (ReplayFast.packedGroup 6 0x4abc962c4ef14814abe1f18a42a3bb2bbc2778ae4a32b048422d8d6d280a46526b6c64d1ad9465622d81210c9a4f148ca94a525322bdc9ca8dfca32b0484a3b94a51d632b742778ae69af719047584d6da78a52c25f1c64107c24e042f0913b17c5359631d8443088a51c41824d598c720bf2461d1952371116e090864d26de116a436d13d2249116e4368a7d02421104273914507de21b4461809308b624bca19445b9ab2191c34083e114ca2bec2ed854f102a1f6c47085c108b62c0a6acc44109ce0fbc0498d59111650ca6accaa708820e4c239810d07c23594a028afb0d262c0c8ee8d590ede14ac1a34d658726110423992c50d2604341f08bd71af651446b2854f0b82116c6b64d7b83c62dfa436c8c302421104273809307c235ec1f792af10da0e4c2208473021a11bc244869309ce19349968ec323ba20148dc86511dad47768eb87e5056647744708a6103c6291a8eeca6703c62932436c44110da50ca22dc5e108b535ee46186811af60484220839308e6043423784890c8247748e487bd0c1e506a8eec12107261104237848909ce451432087bd100e29b48ee8a789af7176c090844109ce45146bd933194c229541d18a589d871a3476186b2a65b18ac327915723720774a1a52c58a864ad42045147812a102276bc65315f9230e09084411af6230c53e8af514ca07ac76b844109ce05948da844109ce45142624ed788de46741b7810d2659230e6bd9147258a1a4c0908ea30882139c0b2914505c20f849988ed7100a230c9b3937f895612bc4c45367a89a19ac2d18ab49daf152c22087d123ae1f9476b8e7f0b8207840f581ed04de295472385a30e764d941b7837308e61afc086829f055d4cc622084e7228a2acc66ccad1176b0e8c57848c399b214fc6bd9147258a048422083e105c2139c0b28693228a3364237836f233a043499681eb11862ed424c8bc499b312248da88c391864cc40f58ed7100a19aca4685a319b13b5e2208ed6a663152c2208bb50b4619ac40287d123ae1f942b585691cfe17040f081ed06de0dcc13784731c8e043439d82af053e1afa5bcc1e316f14cb6a4d8e429daf1f448eb8e431dae0aca962c121255f1104273914514da4a9e53c83a314e146d671f8542a28f35ec8a381212532110427391450c821a043de91a7100e1f4c8da8723091211bc1b7883f1c8546d655991b5091212ac29f8ae6a53317642ed8a5ea2571764a594723a89a1c8c89551b5a39244ac3298722a28f35ec1f0839114f21a0432088150fb62384a028a7ea28b0e249fc913988e601542044ed786de04342394e9fa65a0aca436c01701ea4fe44364d7b9dae04826b6cd6d11c235921b6c49515b106e6220805f00b611ca0d6d1db02a644e2090c1ad158e0484a4b8d7b024206e489d882306d60db46834d7b96820482683c6490d1a0a84a1e4121824206e4148828d1a0d342e2ed87ca9a0f4924438823f005e00cca384b6183d62d82090d4050241326e8da8abe8d9b1b343334121837245140904c99a28e341a090c1ad07c204846858e9f1936326429f84891af6325274fc1ad159204842a1853f033e1224a5781ad1595342e0d68ac2824306b474f81b91a160482940d19726b148562e09215275d342e2ec86470d020f846858d031a1213bc3ff87b9224e33e290dc2a10609342e55f83e11a1646d62778ac09a171764323868127021ef440391b51a164e1c6f751b58c8e1ef440385e1236a46f6a448deea36b191c3ff87b9224e33ea8bac5d925024d928a3c49519e904860dc81ad1d3e1a0467f8d131a22341427791470bb604845df51478ca246f48e451458c7e529274fc1ad14dd35ee2ec88e10b2e3a7a6acc8e1242a1fa26a5c5dd0f9506b6a0281ac960f07ac0f48b0697c7208c1b2802701261ad419b833925311b2ea3d9124889f45d49b241ad837206b4365844f037235645f1812122892f8e0dc844f07c22f8c580867f1ab219145758ae114c62bcca1185dd228d1b2e36581b9035b2f8c0d64c45822a117a5f1c1b9089e2b8427881208d97113c0dc83e126621b2c11788230846181c5758ae116022bfc2ca91b48d9735641f086cb17c631145f08d731ad2177490d4c45886e19fc3228e8f1aba2f542ee945a97c719fc6ac8645179e352c6aa8d450bba520a365cd751ab219146ab8c4517c635ec6b586830bba07ac25086caa52b1d5ca61521b8c8a3a3ca2e4d5989e213cc6a24d49893e0ddc22e444f889e06e46a491451ab206b60d694b0a28b08bc4118423283135661f08d590bb2451490d9295255e181a94ac54b0bb219142ca883f252a15ac27987cf29764a9a90dc645297a486c2ca8ef52701451653a8a7f14e64dfc9624d598d0219145738af715ba297c27994b69a93113c5a0c6492789113e0dc844f0c9618fc6a4444f8372113c5a091450a8614fca5584890846181c6ac936709e22b8c2ca819f26b2203c3ba8347035a2a729b3c5950c8a4d9c53294b515e94d9e2ca819f0c8a4d644078775068e06b452994b515414a9e52d94b515b935666ac85950c8a486e57b94b514cd45165a0844f037214fc24492a714fa29fc1c886810c8a4d9a5a0c44f03720f848a294550a8614fc0cf848916821784090869309e22b74571854b0ca217043f38807243629025a0c48903720a44303859502421a4c2788b411a9a) (ReplayFast.packedGroup 6 0x3a5632c8e950d41531ea6382529ce3108473854e1a7821a8a939c6590a0a10ec93986a0a9bf0cdc2fe86b0a9bb144c35a54b9a97244ca986c0f126192be657c856aa9b70e242004bc58a0a2f120d6c50503594b2e1c184729d2b4b2c24344d78c863a520d6c80510061ecc89a81ad09ad52e64028803101a1e743d387c9297150be328942ea27b176489e4e93892a3a4aa6cc495095e281aa6bc7450edd2f862ee85d917c15356954842a9d2b07ac74a531f8bba17645e0513da24a44f498f54d3812a4d42a68c345187644ca3d4c43b0f52135aa67c6590876141493991c0a99b4fd4a5f851c962b07ac58a472383d21c8a918d23123812c5658a8ba0a8c3128c08a87bd23761e7ca3054cb89f613fc50354c98a96170a957c1eb255e0942227c681089d531e3a587d8933f07944cf54c5928e4c7aa61d24f055d52fe8db842527e91ea63d48486a97b108428e538b88464e2c4114ebd83423af2a5dc4f71d7a4fd2a59c7ef07b952063219480a5d7045497554b180aa047a9fcc57b00be07d28dcc68d27f13316a588cb5092e27924f5d4b3198a12444f54b758d022dd289bd1b9226e1a8a749c6551d254d0e0678283268552e697c8487296f04e429b538f8c824e3a77bc7cb104e3bda77ec4ef1dfa1352394c1a10e521a52a5ac3e106de1002a59c48d094e2822a58c493095a27da77bc65909fe3bda955c11525d64aaaa57c3810af552ae47d94a585760bf2a51d44f09d5527632b8cc8a90f00bc019844aa9070454a4e547f817a148a8d5c7cb104e1a828c9c327235514e632a8539232551ee40587df0b2551d608a92aaa8e317ec3034e47837e1afc39d8e46a8db072c9fd539989524e62760c6551d81517627b86b2a8b706841a35197a32e46e28e1c11513e53ade34091c29d2b3adc3ab82ad0c2a183c74a4b6396c616742cf8b4a96c732ec2d48b62a61f1a0c3408d00893f4c3c6058c35093e306a987d45b261e12ac5ff545b980a129460953f187de1002684d41705f9183630693f126fe280c3858cf88c1b3424306945a9a1333c46848499196d25e62778978a8b733742468d2ca8ab04548125451826e0b424bcc97909f23bf2a27c4210a452706a2789c1092e3002a27c4ad09262712618d44f186213e4613544f89fe13ec60e543d895e12544e252e58c824b92a1ac2ff06020244a0b5433811e0244180541ba83612742588cc4a83727ac24c8a08a82f0a9c1548034a3570c0417f80910c5e46aa8ddc6472375504e18786b29d6f203c75b53fb84ee08fa8d5c32723560c0414186b0a7f30bf44a8c9510c794f9e19386b2a673194499c52558a9e178c92a92a28b8b10cc30d85c4a79b195424c91c8a78718b42338674a70f4f0c3515379864a0a849bc538183c60ab29b3c505275d38f627f84951c7917162e28472a637073c0fa52afa89e1d1a8e1c67f0d06355a8dac2a1066a0bfa8bbc2a1066a0bf229ac4ff0a69451624591c29bfb49441ee47a98f521ed26bbc2c9060935b66f78d2ba27e201430c933c95f3183c4a341d5a2260edc7cc4121a86a19aa013c12103aa009a310cd2b093a287a0eac12117c604840ea844109ce05948da41d58c42048422081d526d224b655b8af907462b52436c1e905651886a0281d5024211042739145125a0fbca3f80931ada2bac310943314f60dbc580886d1aee51d46744d77892a12ac665486d8cfe21b46fe8d7317c233a46bb85dd03d645da6fecdfd1d872bcc2ee8a628c430484a3f84410c4135b622083930c4311cc310840890db1a4c57c8af314c62bfc55b85490cae07ac4364d1d896e14fa0eac12103aa009a22dc43b09a90f8e27d8d1c804f009c326845b104600cc018801f06d64f320eac3e30242193422084e703aa1974761445ba6de4f1489d42f389fe2b4a0eac12107c611042738d6d072a0fbca3f81d505de19b49f342efa636181a0eac12107c61104346947f09ce193434d82f308b60bbc0b2863d290e07549bc513983d607a45874d6d888244e4a36445b888216bc1c98581037251b21f1c12108b60f8c5f18d6c92b713ec3f443e3824219349e283e312b630d422d8681173e176c0908be3185e13bc1f094a5282e20543d891271849256e09083e308b6256ca3b8be3255e110ca5152af9a6a191c2ec86810f7a1f4c957836f1c864cb60f581e916254abe2398e23081146f607280a292b70484a3b895a9a6b2bb42778ae292b704845f1864707c6116c34083e1294a35346af8bdd09de176c40a87b1224e34d21f1c3e30c82116c34081210c9a0f845f18d6d12b64f14a52919507221f2c40a88050f6246f49c085e10d5e193ca09495b824251dc4ad4d65a30a0bfc140823e92b70f840908be307c6116c6b691950d0252941c892af27f6088432093810a964cb42218d6510460cc44ad532d8bc219048ca87bd0fa64cb4244846f06de52242b4532da32a190474a865128514abe3209195102a1ec48decc2b1866449c610519594ea13bc53943e382420f8c5f1c64d26dd2e6e3208e9487c7116c090864d1ada46542ec854b07c64f145f191bd09de296c5cd8adea37b29745748b9b83d62e6a1f1d19508b60f8a436c5a3095621b42b5472383d62c321f1c12128ee04846b683e30d02176432087bd100e469c1f093810bc2157439191bd06db0db457743e38a9617648ee865107c6)))) (q (q (ReplayFast.packedGroup 6 0x71632f85f110a207149d34feb9fd617c29d3c851274e252a9e9d3c12a254e9e2f8849710a94a762f8891b0d8a197448f84ff121d488640787750347068c1a3443d81de10f42435061a0c24f4c7be503783424882445c3e10ba1214631688511116198c0118017023211c49fb84c49b2f0e2426248518192031433085231b2e17c4445929d0cc6019c03280630046005c08f84c121d241ac7ce9037027625ac428529d8c9e253c4a0843509e652e442b49018d0a1a0448041c5892a0712933c60507b9071607a89230c5a07127f5c495095e212a6cbc5f10cc221d427f888e92db0e24239458ba3ae0a6c51792c90ff600f4087858b06c6365c00a41c58912478c0e2496b8b1e502a0d2c0db034a4a74038496783624e9a4a1c5f129fe13fc27d894292cb03d44a2496190ae13fc425488b8cbe222a4a2c92309fe24c249bc38f22e1249e4be84ff1295230e27984a11185244e09d81391ea523f603380650c7218ac16b48df8d0a0a6c36348c1a3ae1a1414d85c50d8d22a62c78f64909b0f44239414f81ba037c0a746cda4ce01ca2f8c8a900ce019401180170be225ac36280f5124e16d44a2865f11be3a9c4268937023e04542418feb00ca018c7fc82151e1517c64b2865329e203d449394c90b6225842f888c11226199c40291d72abe18143298667101e1dd440287e501ea249c2d889612aba25b447e95610d9923f6409830f062623f415082fd044208d4a608966aac7120c0035561861e558447e8313272225b2ab0c8b1054225b417e85e3046a259aaafc30911be48bc47e48c1852217c64b280f5124e53242d889610a92194ca7888c10bba17c2a64c9650ca653c4a64945eaabb52149c854c981ea249ca64955d12c153264a280f5124e259433195612abe0e24a64556181ea249c03183dcaabf1e7407a892706de07bc34993e1071224daaaec063283d556e40295598f3a4f82757c3091d5d227644e857eaaaf0dbc1ee54c9838a24fc245896a82db06f40b68f048df305fc37c51258bb24492a60c5d929914d9634393249937530464d46f78b9a1bda72cc5d926c9321e33f8c86904b09d44124801879200fc0384007827e001c1de9179100200440018e58a45748ac96455558c86352a8d9c64523654b0e32192c2a5d745ac14d92eaaaa71974357828927e955462618ecaaa9f14542a1554d8d0e1a6a76ac5fb1da9552e2898e28aa9309f4946432f865e0cb406855478a1e150aa61d4c32a254cde8128f7b0276417a941d28326b1441604684078126101a7cfc5e3220935ae047809309d5355e99b8f8b076a3e7a69fcd3d1ad613e46ab4d1985360c4c3a843878aa60e1c2bd4ced9a7e33b42468d18aa8b0c4c5f35543a47a01e2aa0c6390c560b52a9fd1ff0da954f611582d0aa7715540f8857ca2a302ec8a851e9831247a2875d0cb1f3e0844875553984ce0a2c1224c8189fe32028dfc313237e28baa9bc2c50c794f6e111824ea7af167c6474cc98b3e33229bdd3d71e8e4f6c78945c3844654249bd85c2aa6b0a6c1734c878d0a1a046435533870e54c62218472aa5f1a24992552d811e02448c2524f8626493a7fac0931fe954ae21a8cc2aa53066c17f552785be440a173c31305cd030605a80c1052d549605b80c7052d548e07581b6971716a42ce8b8a989f078c627552184ee09f42e9551f805e3b5a172c22305c95476029914ea61315442be930900be15ea91ac0cb24695026a81926ea7f308bc4115239808a48e20e6c639039a4fe2739c02f1ce53fd61b280349e3b1904a044769a086401c78e813f1fe917be2f787f10ed1410ea8d8f31028a410aa8dc13902763d3aa8cc2810489310e6218b9eaa2f16fc1144c5798ae01e2990d32105ad1d463a882aca82b191ca0a530d84da4c32a8ac28504554c36171930caa270c4c1a2524f8686493c51755118aa245042eb81cb28a1543e1f9840093430b8c4d042d985b23d1aa86c03b00e1313e5fe8a2f189d506e673859f16b14dfe9bf941aaa17078c126550983c628baa83c2d72a0b041431e5503817602e419f4c4397e2088c62154518bae17e411e53098aa2175c984857ca55b0a8ca814da580ce031ca284bd981764ab25e8c6411b492f265ec8bd109f22f22a81c2a50069479e8f38078a26f194489b47938ca21e4a85bd0db216e08447bd5501832e0cfaa7fc96d12ba13e44a74b198b3a2c62a7ec4f71051532e18982e4a523532c5098505141133169488cc494332864a7dc4f9142153e602e811ea9ef197ca7940fd81fa03fc31e54f5820a0b6a8a2c115228953ce15282d28e1f28bc189870ea9e322a42cf8964a9df246ca76c8990b3e245aa73d3231bdd3bf627d8efc8d73070c35c545180ca031419f82d09daf0b7ca284e9f8cce37bc76b482990524eba4fcc9f9091e12a4503486d822a21b222bc6510c8645d422b940e99ef07ac74f4cef99ee123c2548a0c93f327e424e8cee9407280ca7384a709223332738ce71080953ae67584991a7953a625284b113ed2eee5dd848f095226c25ddcbbb093a26ba67bccf7093a28025d8d4e9094a123c5d854e9977612645d7546ba8d632f424c8cf6940733e4501849b197d539e4f9848d141d3c7e78f82ac9adb07ac6b646d78dae0f6a892c54b0b8121ee3288805104e21ec8924d178cfe1a0468b54e5879e364aa71c65f2921) (q (ReplayFast.packedGroup 6 0x2b2408a8a7c9c2f25b43034dad822a283a6d5c4a91415046e024811a9b0f35ac28e4a19a522286451141f9846a08ec0fc4d6d83d2539a695c5f50c0d315e19e813686d70dac26f8822978704345e14c3d85a60b5c0cb9507026d2f0e964848923b1048e275812309c92ef60f586cc95f30f047ae4aa983d21b324ddc0e7036125f61c9846e92db1094aa4496b832a54a24b3c1c91cdd258632885dd1ad92576326906c929f13ec9d7494b98ae0d9403c49458ca245d24a1c05d08dd250607d80ff09cd249e20e93aa922b05e406f86f0922312dc33a4905970a2c9c0f58b1291ef078c0f28c3c91db014498d48e9807a01c246cd087029604fc82f410f91b2052c08748d99ebe050479348d184560b0c8f0488f81e604b2441c0fd023121d60e78e6e847b4ae411e4869877a40ca0d2c177027e0692432c4c902d5218695c88a690af0d2434d48559ca61bf2428c47b0965213e01c8070909706540b448498112021c7e441ff82ee21240ff812a909304e47d8477f8efe1b92422cae9132a0684551484381ce062c0db484195762ac427d8aae9067037c6d647f7809e047a3d3c0e7036d179600d807a801b003400985e48ee32a6c0d0898c8e1b2aa457781a113351b061dc86c08be7107c2f9470787ee13aa379c115277d1b7e086878c8d9b1b343058af88d9b34ac333458b881a10b227ec4fd136612844d7458997862f5c25189ba89fb12bc2548bbc890312ec33a447d9b0e12243e5926b0ede52ea1d2c48f2ab63baa1b1ce33035d0c460c6923a82bb00ec07880db02ba54fc0384241881e11ec9cb420981ce1512102c41506c20e9a0e2c0f102ea05720a6c241047a07642e8411b86ba0ecc22c837a8167393436f80b2822f15442e941138bea174a052c0a510e9043e09f904e81934ba43fb40c7861e5172052c0a509ee0314064851d0b12031c3628861116221942f888b1021e17c40898117125e481c49f41178be2125c06280b700ca018c21e81b12085043e42088550622210a063c0c50192029428e84f70d8a130422084c50046005c9fb40a58b124d6c41c85f1014a068443440a58be2162408b88390de602dc06281b70f4e029448588b111e2043c06384b9121a044e27992ea821f019403184831e49031e342890b106617c427c8911016e03140db88450c8e13f407a84c1123644cc32a811b100a0e3c8eb8915145e11f40f0858a814b045c2418117016e03140db88450b1220e4379806500c640f479280a5042a0b7c3399046814b045c05b80c5036e019423e848100c63c9470b85f10b1220e437987a7108a191c24b80f5038a471c3b8876d0e0e03dc0a68113021e029403986d30e1a081410480ab074a1b32052c64700ca385c07b80631e4a031c05380a501aa08147e1872523f21aec81c836305561b1a0e2c589038a504a3d3c06511960684241903d0f4e0d1a422c06700ca120c81d47a7a80e125c031876f0ee21e74403913311d212e433988d109e6555c9f046f3a6b617c424b80c5016e01940318023002e06dc08c8768887b19543fc431185361a1432384950caa4f443fc8805021a475c3ce919d145e21240ee84f3086a3b049f087fb0ace0dbc2a3857f109d046e24486630ff21304086918a822f03d42c485f1018a02dc03280630d8a212c42a8841092a19549e8935b11622014401880f036e211442191d70f4e1dd491087f9145e10f402383110982113408b86f30236492c36c80711ea202cc799431180ce4f948748e2506220d0a425c6c50b1217c4425885126b622c448d88d9120a0684086922a90a3212c2f884970caa17c406280b726b622c40db8941021a1fe481b88f0909717c424b86c511d219549ad90371195162644181c510a2215c42585f101920314291888f09124f4440191350caa190403380650cfe13fc4ac8793061e0b6c14c858f0b11235606d80b300763e4a2c4c06700ca41642c4847f0d8d212e42b88510912071446a88ed021a212c4a78651018a019c01187f926f223da425c94f0be212240338065121e212c99c8eeb0532203c16d87751d7923b642888570192031429188ed018a02dc4a2884a91db03d4491866312861304220896c9167008c00b84b9023d215e43a85f110ae23a447684ff0d89215e9ba885710a2032406285230be202dc4598927128b06c44a0c06527922504804813f1fed250609d8145208923662f880c5016e01940db891b27920684804813b208922ce06285f1016e1b1427f88d9036e247c42381a10ce603d44598945277612e408a894091b3031405b82dd12cd215e4ae85f090a303240628523038a17c4032806326ea214442b88d91296257642a89610d89252e24b933691b319e44a5485780ca018c42b884b095e4cda42bc06500c6125499b8961220121469ba80c9018a148c2f8806700ca214433f88570c82194446c8eeb100644d44ae84ff12b24f94874906b22be09c423f896b01de060c09d812b01ee36aa4aec8d926ea031405b806500c6212c0d8876891b33fac42bc5f110a2215c4ae84ff092e23624aec0f5038a248c8d6894a90af21449ba80c9018a148c0e28857129603d48d6892290af17c403284ff0d8a4f94835915f02762152428d37511da253c2f880c5016e01940318857092e1da40cf81b705ba25f49e88805101a1e743e492b1128246744a1919f12b9) (ReplayFast.packedGroup 6 0x1a9429f4c8b81ba38625b3cb671b59316e00d82930522322a5b3c6490c9a2d9c62d848b092a306a62dcb670c92316c6824b678c9619245b38d05091e357c0f48b7e96cf192c324864d091612545b34c8ba2b22f9a62dc48f18693156954842c98a34b0495d826697cf192416f8d9c968b00cc00f8e5e9677192c326805f26792cb600883a693d3276485d90df04223dfa4ecc9d9042a084c7ab49d9a152085c7b249cd8606064c17e4973932a2b1408a8a7892bf4fbc53f4921839a07da436c52112fd20b636286f3a0f608547a046c5842e084c7a1467189e628f2290ca43034228e2242c22b05b503ce58b8b07168900b636286070bee4c0c0168675268a4a343168d2b0a8a45b429181950e0d00b607986070bc24c0c27b8489005a384429084b70ce212143508827105a1f443ba93a912421bcc55991d712be25cc5f3886d18a11bce5188c8b17e60a6c3794973967a28c4596495f8c924f149798296924319244f789ed13b2268c5189063139a4f144d6472f84c61022338ce111a5633046738ccf19c610d44fa8b59181a07a42cd811505661d4c3aa87d50f46491c349845e8a4300b469591990a35121632c949c81ef06847228536805b181c2fb93030d8a34ac01680f7032a034407284850a421012242c0f7032a00b430385f71a56366c29240f7aa3a1b1430385f7260600b4946836f091203cc2f084f71a561cbc25b89211b3614940cc819b090a27bc4f289f513ce27a432d80f6890b1a2469584851982335c66784f10cbe0b6c1508c0d25d6316a242c48912be121433b937b0c9e043435088270f3a3774a958460890b12244af86490ce2386c24286a1104e20b43ce87751bba330c6468435068e3a5409c846092bf32ec65a865b0d4220b43ba93a90cbe0b6c1508c8b14623142397cd2b12e6146a242c657197633446ee93a905b60a843d28c8f277e315207bc6a1244e3772079d11f2a3a1b1430385f72606445c88f802d251a34ac07980f707860eec7a6872f032a3cec24284b708da146c78d84c90272367c1d18994890b03cc07b83bb0786445c24286711ef1121630384850e5e066c07980f707860eec9819117223e24847b485870d8a17dc016928d1e9a4c0c49082db054a53e478d813913291cbe98186070bee445c88f802d0d8a0344695942081e7121407983c307763cba079c48501e60ef479a44858c0e445c88f802d0bee4c0c3628d2b0332508406840f78d8a181c2fb9303222e447c016928d01e60ef47a98d2b01ee3e1c6e2819b05260394a098f09281601740598f2081ef03cc1de8f7f0c0e445c36285f72606447c016928d01e60ef47a9817701be36cc6d7840f1a564f947b7827101ee3cfc0ca941301a2398c0728f092816021402e927912be3c8207bc271010e026c93c83a308fe121494f8de9041a06f407b872f043d03ce36286070bee4c0c88b911f005a4a343248f9b2146036c87e8dbd22ca06640ca906920f204fc59d91790db203cc7f393d123f2431c72593e521cd03ce079813f01b600e4a128097048e4d5497854258dc6496c59d4dbd8c0e445c87e86c50bee4c0c88f802d251a428c06d8d2b01720a4c072941327ca3f9ca0590e70072017c02e90c7206608440a28dbca843089c6cd8522a23f4f24410c821223e44541db8f9aa23f0ef41d88f8ea22f2044074807b00a6445c1df83b50776444288bd117222a0ecc88f511787620ee488b5413896e148aa05d33d26120fdc113533d87360d94202402d803200b46e0933d07354f9634486491242119c46853d18d12386a9e4c0e900fd366e362851122ca03941fb840492e70fdc27593c3097d248634492bb1d6624824b2c01d00660e6a490c6490cbe19dc11582b7003a3722362c0f50d12368c3628921124b12dc4b24921925624842a489291b363aca490c921278e1a244928d2b1262248c21a86450cb219fc30385e10c92386c35088270ff65494466829b061223ca4b2c65f0ce9249636289250cee13dc06280b70d1219244b98542924b13dc695862d226203d449889230a0a2492362cd2b0d8a25942f853bf8eea28c29ddc4b50a894ebe1c99104a7570a6c95553a7812602341c58402a6f30c1ca9653758536530a99ec0c3017e4b8425b851ca673024404782a106054b5e9718a2e8acb3eac2b28fb4a56302440478335243548ee04980910bad48ae93a83a8a443024404783070601476625c920ea3870e2c2d884090e9e16028cfc257022522761c9889ca2bf39648ba87d90c1e509289cca8b09e62a12843c031088e212e275884b09c941ae56484f315d9417e3498aa98b4a2aa282cc4f31585413e54484f11509411601a81672869370604880931b81410e1cc9420a06f15540f89156a0130c4ca7095129de74b0441b85d29b6b36c41de8ef29a23192432684c298674cf430c856c825f03bc0974b99881e10b25b3cd1103d22d9a590cb21186607945cc4bd380be36d41cd4b79a2722de45e94ff783d2292a7e4c61905592d865b0864b0c9a3f245844b618c9619345b04feba4861eb27e4c1e9177d3416325864d1a0a2d7c0f48c12977b17745de4fc3846a49226d6c64d131a36b42548abc9c9b1b847264f938a924b5a799c0dd100136b63248dac997f32fc8e18c0a889f17642274dad984a19243268dad19f13c9e06691649d8312842548a1c9d7b))) (q (ReplayFast.packedGroup 6 0x1dc115424180963ea41eb8e491f763ed47dc873d22f609022f9c17301963bfc95b92c11f5616147d78dc31f8202241378fa51f620aec7278fb91f52103c06e818924d2494a2d6c305134116167d582171ba500060008fbb24f6052c0c58fa8800300042c28fa8800304fc7d28fb11b7e316c0008fbf027e3e947d8867301b605cc0cb8fb304ea06447d3808704861efc96987c124f249d40cc8fbd0d3e163c2f985b90b5a0ebc1e88d9b075116b67de8fa702e6033426284c30a4e3c0428484d11f6e208c1b295308b0b316c0c58189031e06347d28fa71f7a3ecc72e8fad1cc2082e241809a80033ec462d80011f5a39746d940018b0a0854139817304163e940c58fa901b616b4000420b84e604fc7d4818f031a3ef47d9820b0e5a1fc44124e5d827e3ea472e8e6181ba3ee272fc483075539760c68fb304ea063c7de869f083e06247d3808702e6090c99d92c10df23eba727c1311f7e3bfc06d8fb30c0a3f040b98275083a393c2418fbd032a3e9c934808724a5393e92c808917f504c677f8e4f1dfe036c0b987031f5600f4656806f1f4e1b4c0ca924b1f7a120c0984e4f842e38d695d8faa8e07032c95b45ad879e3ee21b5c5d306d500161e182150b0e0012167c6350f321c0a01bc837081e09e406e82cf0b5a00dc01e803f1f563ed40e49260859f36ec6dc929b258208ac7d781d305920b3c31e8fb31b96061c0bf8fbd12c63e9a2d6c3bd0b5a38ae95d8dc31f5511e6075847881cf037c207879925823ebc044826f1c561bc2025c0e71f7e012c7dc40e781ce36ba099c2e302c1003e0c1800b24f24a5c94f800f0419002e004800b026538ae0bb81791f4a0b247d94e19820654126becfb9081e03ac7d480e91dfe04fc0bb80891f72034c05e80b9077a001c24188e91f7a1b4c36e929b0eee1e646e5826f1f663f043568d7d0a45377e20891489bb7066c35685cd09d614926ebc5871ba718147df4dcf80c603a40684dcb811209b493c4dc384223ec46dfc2c11f5936f6692925e9b6f3ec46d9c2c11f491b066d686c09b5f18147e046c19b5e3ef47288fb501d2037c206859122b23eec00d86c10f2e49d412093191f4936be06f840d0a6210ac3cb9275040a11dc2c88fba9b5b0ec47da8053075e453a3f0c3a90b0e3efa1bec34b1f61039e7288fb5083a1f841be8fbb272e1e2490e80e70fde45647d5801d106a3eb4139858f037a08326cfc3571f61366e1ae8fb48fc31f847158fa48fc3039c23d84831f76147c7de4767803645f22d6c0dd00e516ae2d683a880973ec46cd8fbb0ece3ed43f78fab0b56018c4eb896d1f7a0d746af840f06ae38fc0c58fa509060e9c3c1877b009516ae6cd8fbb0ece3ed41ae8d5f1f82160c92e87890fde1f842b285ab0cc64c147d84d9b8b2a039c2448d9b07b201fa6cdc05322b5357e1de83b907623bfc7dd87671f6934161608fb08b5b523c2d64ce784de4e12671c42106d5335e15d8fb099870ef44934c71831e3ef262dc4131f7100062c28ce30002002c71a4bfba5823eba5f3c40f1f712d9e5b38fbf04261fbc7d54b67a7920ebc7288fb5083a163c1ae8bfb1fe12d165a28f8b077a44425a2c3b1076e3e5a372c6810dc92cee25884ab13f527364c58991094226624c0cb6906262cba40bd0931e8e050c81e47f7828605240a58fe88b130c244e644fd89fa162239bc98114ae045452746e58d061a146384131827e04c2057c291015e2f9c324829105be1b9472b87371d961d9c05484088e6f1cdc6fb86e51cae316c6d6931508f6388239bcc5b0e6d1b9637280af05221de45f346e5833e316c14886e50c9a1fdc32482df0fde3234765854516ce39da3bcc0a92416102239ec17708f604c239bc64d0fed1b96057829117cd18d620786c084c309cc3bc415d81de494a057c64905220b7c0ae80af18b61924326829104c252c464693151c4218d45b384c11d9518d6293813b007a3b1c06e86351d96103c64546358a4e14f476684110c6a3b34077924b1c3d09860ae80af18b6193414894b11cae32340a28cc282bb205c06e815d0d3202bc01e86490522091c16f8261012e1b8c94d80730422314474c415d8c920a4439b8649075e193414883cd05be5542057cd9f1b5e05746cf829104c2205c6cf8daf0c964b440578c5b05260a2c148824708120374324864d258e1cf437282df29f232343cc813b085a38842058478902f0a44324873785be3b1a130c64905be374a057c28b052202bc06d80d51c9e47e46e140af815e205c1308736902f057439bc3bd1d0105761d78b3b081102be62d828b0522091c0578e811cc247e468292c71bb502be6af8c5b0522091c6cf8d9b015e39746eb8d05102d02be3248291080a339c325805f03f607240dd80250c9a09545a28c5b0522091c6829271258e373c6e58db904d600ec03886d30dba1cdc3cc8229103a10b466b85b91bbe02bc6df916f0992057266bc81d085a377c205819519ad36be1488d9a9abf357c6cfc29104c2366e3248db69abf0dbc2044d058c9a05149388c8c99cf0b7c72b4ce384e608547724cd78c961a641498e6323f6023496a4c5b98b6193408e4c5b98b6192414882df0c96406c73b8c8d1987192c32693771977260c0f4897e98b7316c148864905be3234149813b028a38848b38e56991f49b40384c8d8c920b7c6fb46a58a8a) (q (ReplayFast.packedGroup 6 0x3ebc17181c302060c140bf808700ee316c983858f01c22d9c77f806b13a505860808fa7026609ec7d982771f5e0b8c13c8fad038605fc067807701da00c493f91ff045a05842dc85bf0992208c7db417f8266033c0808fa7004600a40ba817f1f5248a47d943e59abe249c77f41f988423eda099c1331f660af47d8413382023e9c043810300ee03b4017830f02fe07e413483e5170604cc205842508461bc47de8fb7041e0fa20ffc001042a373c77f413387ca2e0c0fc826902023e9c0bf830f1a0a3eb408180ed006200bc5f386a907d63edc2d681ff22de3ebc264813287d707e4354826902023e9c043807702fe34147d68103020a2f9c378820f07ca4cec187802f06c20fac0ff86031f5e1a7437c43eb800236ec6dc85b907d6132435c863d0b96142235cc6a70a491aa60fc826902023e9c043807702fe34147d68031020604145f386f1041e0f945c1830f01da00bc7de86a91f6e0fa626892a105c63ebc0ff85b907d11aa67d385ad0be7139c41145ad8b721734284c6b91f5d0f9613481011f4e05fc043807717ce090a0fcc1f904d301447dc41f99f82316c7d88d051f5a163c0808fa7010e01dc0bf92d3243a0c3c0828103003600bc6dd8db9058a3cb4106863d1f5e06f49cf8fab0aa207e494441ff848a4e6c11f40ad877a36b477f407784d201dc055c02f0455029e9cd88fb060901de1348023005200bc0008fad04d63ebc03b80a71cc608fa053cfad04d63ebc1388fb3014e0be403b82731f8200040558fbd0d5a376c224852481573eb41358faf04e63f042e68fb70b7209c47d980a705f23e9c17080b101da13449508717041e0fa2053cfad000200a413480771b9e3bfc1388fb3004648a47d480d11f7209ac7d782731f8202c4053802f1b7636e412288a7051e3ba415286ad0b5a3ef408295631f4901de7d68fb904d63ebc1388fb304e63f04053826901da00bc0008dbb1b7210947de807701560c4419f8245054a3ea41a0834b0b9614c4a8382cd03fe3e92055c2731f82108c7db8361084a3ef40118fb904d63ebc1388fb3016202ac0768031003600a4170941705f20bb47d384d125421c4438b9275041e0fac1f285b91f6a20247d581bd0d7e00f477f8e511b5a1f8203bc2731f82108c7db8361084a3ef47dc826b1f5e09c47d980b1015a02ac13480ed005e1a742ff823f048a095417082f91f563e9c0de84d125421c4438b86bf0f8600f42848eff0a6201da2d6c6a90b9618f22d5c6af0c5617422b2c5bf1f5d0df60c18051027e0df42b2929b081e16166e58bfa8acb01441d5c3bd00e10df601e8e34858f000409b40e7875e0b1c2c78fad01ce2072163c35d081e0ebc030c3a924ea1e5c40e40379f6a0d742078093075e0144000842106fa3f041d58fa9006e018c0748dcf262247ec13d8fad1f5e3ecc2c781792456372a01bc09308420df47e083ab1f523ed41d780011b7636e477f83dd006e163c7d692bb04f24c4441b8fab00c24b041158faf005e35f41b582c71f4900de1ae840f00a2396c1d4813f0f163ec47d280371c763eb415e8fa704e63ecc04389148757000402580eb07b614f46cf81b686fb1084000827d1b9e499a167c2a5020a54da120c40d0855082e06d814b00e1061e105818702f63ecc7d4837d000238fa105c3bd00a21074137808904861ddc37891790da61e2c105858f1f5a4aec7d5803d00e638ac7d28483165a3b4a105c08904de107402892d3243a1bc43c583bd24ee397c7d28e2b1fe23eb2098d2c104563ebc0dd826f2a2d026e6d78fbe80a3037406f805080ef012c7d440019f7200047d6817301363e940cb81910332062c7d98fa71f7a3ea4138808701be01dc77f83bd1bbd01de0988076833b0ec46ea41319f72026c7d281911f4e021c0b980011f5a062c7d480df032e3ecc13881991f7a0ebc6ef409b9f72103c0008fad02e6026c7dd81311f52037c0ce84831f7a066c0ca8fb31f4e49a4138808724f2494c93a813f1dfe01dc0e9c3af07ae0f4c7df8d951f6906760ce8fb902623ea40e98fb303363ef4298840f01be082c1d7914b0755082e7dc81311f52103c06f800727923bfa0cecfb902623ea420780df000e3bfc04d8fbb00023eb405c819c83a73ee40988fa9081e037c0038eff01363eec0008fad017209c4007819d8b0e4e8c7df41319f72103c0008fad009606240c7818d1dfe3e9c7de8fb301ba082a04dcfb9081e00047d6847b02623ea40258189031a3bfc7d38fb301ba026a098cfb901be0b3c0a0873c80ef02e403f406fa5720912028cfa900963bfa000cd0500023e9405c804b1f520144396806e80a306747e0807701723efc2c1805080df3e9405c80cb04560074120807a800306747e08fa51dfe00040378130833b032c0ce822a80a33efc8ac807f00a2014c1d78fb50aca0d747dc840f0b55067605c801d22b23bfc0e98fa9033a31c20e9c06f1f4906760e48fab007a07447d7808900ee05cc7d4818d1f6609b43028fbf1f720f3c06e8411033904c6065822b1f5206347d981891f4e01dc0e981d10b5a3eba037ceff027e01bc7e081311ba501be77f8c5b00de00f43818faa80df04fc03b80db02e616140378009257d1616000807702e6036c65692331f4e09d40c98fb280ef032c03b8eff0be600047e092b70b091cb60a0807f07ae3eea03bc0b90196) (ReplayFast.packedGroup 6 0xb5204dc2870ba501de71d82d480e7236440b406ba76e1192030c43b035901460cd8522809708d42eb4037806a156411d801387ee175a006c6390c560b4a005c11d26f5002607d816a800b18348124003890640c2000c00100263eb2000c00d1f4a00dc77f80091f5204fc00280d300163eac72586dd0f32000c1388fb304e63f047dc80b1017a00043028fbf079e20742188fbd0a4e363a005c00304e23ecc1358faf04e63f040028fb9001600347d280371dfe00247d4813f01a64a2417c8fa70c0a3efc1e78075244a318a005c003000a02f405d80b500263eb413981ff01350026075800480072f9c005800319ae3eb2001c005001a3e9401b8eff000604fc0758fa88007000c0068fa5000a034c01b8eff01d63ea40bb86da800700347d2800501a602f405d80b5006e3bfc0ff82111f7e3eac0758fb91f5204fc0bb80090eee1b4c025800324a500260068fa5000a03ac7d48177006e3bfc09f800880970014069803707563bfa005c00d1f4a001406980371dfe3ecc0c180eb1f723ea409f80131f5a4f8c10a8e251f7e002c7d54013806e3bfc0098004801700243bb92530da6000c1d54009800a3ee40068fa501a600dc77f808900123ebc0958f0322f23ed436c8800800b002c01b8eff1f7201441de840f000a01ac7db40058096000404993111f5a00dc77f80051f7e18147e08fb904e601841088fab1b7636e434d825f03ee15e4204406b8f023a82030c0371dfe0144661404b9b7636e4030804b2275018612380050016102c7df80371dfe36ec6dc86051f823ee434d825704be3ebc7d581bf030e339c7de85bf03f1012e70d8fb08017002c7d680051f7e18142c78fc080173ee40028fbf25823ebc00086051f8209bc044827926e600dc77f92bb1f5600f411581bb081620dc0058051077a061c7de84210bae3edc1b085bf009644ec1238c5102620c2439d874124fe05a435f820f260e3e9c0aa881a809700dc77f92bb1f5600f413c822b03764b046dd8db924920a440258dc31f4a3ec438e88d109c23e9a025cb55164a2c442d886bc800b00dc77f89d7000a012c0308fad00ee4aec1348fab007a160c1e18fc100e6108c21286d31f6e3ef492182051f62120c6d940618b0e001601b8eff000a019c7d68215115d00164eb80371dfe002c0008dbb1b72001410a82171f5a3eac7d8931103920b0c20582b704d236f47da8e5b00d63b9c7d4400593ae00dc77f80051f5a01dc95d8fab04d2018203ed1e10455018601b8eff078600f42058e6b00e63edc369842124863ef472f8db6800b00147e080371dfe09cc134841d0786081a002c9d7006e3bfc000827d1f720344028840b08463edc7508789243a012c735803d1f564aec0028fac809700dc77f8215042e38d47d64005806e001477f403781d200dc7df80e11f5a161c0568fc113ae012c7d48063000209f403e8fb901a23edc20783bb084a0d840308fbc81cf014c8ac40e1815a3f040ab8286815b1784303803793ae02b401b8fc0815b3ee40258fa9000201f43608fb6806f4f247288fb51f72012c7d480e70d823ef401b8fb680fb108c13e8dce80ef0004009931080d704fc6db401381d63ea47dc8fb105820aec7d2837d1f65003e2a8857e801b0b1c005cbe71f7200347e0800b1f7a008c014800f12da3ea2007c07d001a3f040b08269002603847d6806b1f4a01dc076801b02ee001c6e692791dfe050493a817e801b09a4009806b1f4a006c7dc800d1f52001c8c68efe801b003403e800b1f7a008c7dc801300d63e940708fad04d201dc2c7800f1f6600a4025928d069e357c77f8421227649f41088fb70f123eac3e082550aca17b2006cfb901c23eb42c78269002601ac7d28077001a05dc7d4804b07c901f600980e11f5a01ac7d2807704d201f47e0858f001e09ec7d9407d802601ac7d2807701da0a241418fb31f5e060c6a8401384d201ac7d2847b1f76002c7de80ad1f4e008c014801302ee060c7d48fb30a7a01f4946834f272501f629e80bb019e0ff419693de802701ac7d2847b1f7603847d6800b1f7a04240c28fc102c210946eb806b1f4a01dc076925324f24a7c93a80e11f5a00a46f4820d03fe004c0de8fbf07523eac036807d1dfd06160708fad00ee163c0c2927924ea4a7c1068013037a0ea47d58fb9077a1fbc77f418581c24c9c7d6410981c23eb403b827d04ee3f047d7858f0112484c796400b80163eb40e1806b1f4a061424180ad1f4e0424083807701da36ec6dc8269252e02240458faf1f6e0be413f85cf059618f20e1cfb301da01ac7d28ed324b6002c7d6818504d21612005c1c31f82163c0358fa5030a120c03b80ed04d2002c94b41c380d63e940c2848300ee03b413e8269252e05860568fa7006200bc044808b1f5e05847db417f9f76074c8a741618846173412281671045003673a800d075904ce2648226815b04cc7e0806b1f4a05f4043807701da008c014800104fa09a405680d11b9e03ac77f8fa91f7204fc79e40ad82663f040358fa502fa021c03b840b084610943788fb71f7a3ee43c58361090602b41d3413384d210740358fa502fa01dc04386f10f164b4c90e80e11f5a163c07692531bd2083400981bd07523eac1d7806d0f0a3bfa070c279015501ae099806b04fa3f02035c1610e4a04cc13c8fad02023e9c13d8fb304ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c20c911a812f025c2174e2b810a022c7e64e29810e498a6f5c30905f937a62d881fa812f4aa404b4ddf896a11d24e6d12d08e504c609889cc9bb71a2c31e84478892111c01a435b86b615126ebc46b22c11b5e36b85449bab49c4a7c857e991319fc3428c889ba7156411985d29ba3050c8444da782d60c126b0c091268d30de2a481e91b4d307e61b8505183d1c5638a8d609b9b16d46954dc3a6320b6a594cb291496165c5234b298b36169457d4b15962a2ca40f281e9174136fe883858f21bd36f6358896d0d6527ce9bf8cdd092e27ca6ddd2e3043d36e62028d4981ca1c821c0c5b11a9254ec1c04daf846a045a6d6c5dd03ca085a6b9d37f141e33342568d2c8e431014390840097c32f845ee85db1ae51d4657d8daf15ea2b5c3a88ac9086a29f41848a9305361a143238dad0a5d36de330850f0d651d463a88af5149629f41848a93245e1d4c3ea81e904c6102457d836f0a92369e2cd856c8ea31a6434b83930ea2367e6d384088ea30e4c3a88ad722ae2bec31b932f1b3d36ce4be863722ad1d463a88dafa38650fa6cfc3a315711d466cf830b154e29f41848a9305362bd452581e90ea20c3c1898b03272217d457d8aff18a3166c6284dad8eae48bc5254d9f8616366e5538aed034226626cac5f50d5d363e8eb80c69a3f19d42448d1e97d71a0c3428bea889f190c2274d43832a4832591cd4310092c6658c8c090b522c8a64cc6530b3e199a61dc3131875031e3e2876f0342031c8e346cf95de128456545a38b461b3c64c4d7d95ba07a4520453789f632b2063c0c70a6d2c662cf8b189af73c540a18fee9adb05047854c3b868a30ec6f74d5f9596129455d4d499a9215ea4afc95f1595354601481189a933b6c0f9858099870f7c4854285815a0a144f241bd837e06f486849bf998626fa6a1c79d1129347e9db88949a0b3af44cc4cfb81ae025a67cd135254533c68058913208d339e31c870299af0a6c64bc1e918a12a7e1898b368b7b2a642798a9e845316f41144c95992a178c64b4cc59d0654d23f0c7e11dd5330e5428115130909b6138826d219d32e616f8702996f25645754cb5952e068455842b1a5d20ac2656c313285d1e2632b8788904b123441241d3854a074a31ac0df0c6932662798d4898e3196495e4c6387e6421a62dc5db27b5315e2d28d6c865b032c19648c5882a23120cec40f0339213e06a884e9093021442444578bb2115a628c5d929893066322944897f705dc9de4bef8bba4c025f3c5dd255d0cb61969342975704f4a8d4a038e76280a5b3c30723252d562d19478968b0274a134b258c82191c61740e189c603824fdc05b239527ae08c811d00ba480a447c17d111d279e271916e93cb18b47d049d3968a0f041dc83b31f1126861c5840092b3265c0d08aa4924f4da43168ea691b316bc9d448af8456229e95d85550af920de28b8e28904b13cc60c481ba8c6418a40bc659062628c49e091c0901312dc2384801896e04dc07c810508e11fc633091b505420cd4a3341298c82503a093c129024e48fa3f0cc3b2a251f0e4b188d083fb0f8420041b9837207f23e0c02d05dd1efe1cd8059080907be0f7836f289a201446088028f1717642ee8baa8f13153c2f1859282f705ec0bc92828b5714642d545ff81a2145c2ff85aa8f0319841698c5705ad1dfe321864519711d061c591708e7b33ec2548a108e771cec24c94e88e771cec24e84a919691cee4f2848f13cd1cb666289eb196e27ec24d8cf086a70d4c0d9472588da107238ec0892549076e11d81da8e2f526c923471188da0472385c4b702391c0e16a82d7050a01f237cd08520aa04fc7b246f383664dea378c6451dd90d661ac86b28db7190497346c583d21af2360c04506f61dfc04c46bd8c8e1fb434a87d50eae1af235fc5dd03d61f448eb86bd9f9215aa305c5470c164d042e946b9802618dc383452b86264e3c775942f101e14ac3ba95128d534c8c775461d89e6191ca3045f989563baa2f6c31312b1172e37585d6816740548418fd90166414a003c40f000d069e0bb81a68b5b18e415282a3295d161608a8a988acb05fc2ad91a3271114be2a4865b0c39142614d8f1e89c311041fb812308e50d8e0758362884f12ac2138501250111961c585808863165c329928e86b30d644b686b0830b10840c2416f82d205bc0ca84e4883b01745f7839a87d702ec6f543e9805e00cc77d839a87cb17d483243cf8b623aca1d5c41b0a5e11dc1d38feb09650df605a80bf03690b1e38681b321250a262eb83ff04cd061e0f4818705650a0e32e85b684fb0fdc7034269894235ea116c5590025085ea63856a842b08d41848266842707a414d928e841f16bc8e9805f1c210836323912883ff07fc10686f3041e14c4855420fa15e08547b0420d8d8a085c1098f6d0a623da20ffc1ff2106433429890c683ff07fc1038211211a14c487642079ea614c47d141ffa75a439a0fccc2b163e2e5c8318c2c83a721c4924832502024b0416d41c98bf237420e1c39508e506b632a8acc830f4cac2b6418586ca208a0bfc031003e04620b0c11514e9055e55f811514e504c63858131095212bc67841559d823262098c70b1a5a1c2c2518cf882134174811813b1ef103b668f84ff1a8503860ca94bc81634cdc0588fed02923ca2058c143027a3c4a056c62d0c76) (ReplayFast.packedGroup 6 0x239600b92289167005c7314839802e37123dfc017234916ae00b916481a3005c0684035802e00d2297c01722590c0e19b827d15660c0c27988e519b90c0e556860d1572195429785dd0bb22adc52a80e18bea3aec11a86390c56381c18180e10d5d14be0fa91c914d90cde19b8a6d0c9209f45568989022a4f1452a883907f222cc3df433793120cdc55c939914d90cde19b87be87f34ffc8b5427d95562acc541852f04fa1dfc1fc85ab11e623f4480c5d9156d23f651d81f50f7a469c9178a6c8b57005c32e88370a1e4c5c35992290a850fe6140852e84fb2aac2978281066e23cc541877f03ea1834559827d199a33a421a85d9197e3bb213ec8f303ea2adc2a585d90f7a2054403948d04fa2ab2140c0170bea4b341fb83f9029a16ac731427d83ea10d432a86c7053630220a6c5f507ee09f4920814d0c560a0475543f9802e033c05e80cd07f111562ee81f50f7a46c48d987d3086a11540f58c0091e713cc55848e5980a417c5a7452f95561dfc5418aaf156610dc0fa8a6d14760a6c9178ab50eae14bc55648cd802e275c28a8e62916f48bc3ab852e915b48bc9959062856313c421b81150562311200fc53f0a8a39c4071938d0e42007c8b748598bba17645db47bf89e22aba348c5f5289519f600b954b1cc5165e2d2859716a50bc6325867d0c5a0bc233ec01707ee15442eb823b0e0e18048cc82f5072e0e148224601802e1c1c0b3913107ee0be42e585d51b8a027604e840483eb07d433f8aba892308d46ac804a847b1efc8cc41f58d0207d453d823d0d0207d465e86910c2a332ca4189f083eb07d4248865d0c92180433e85ff8bea17fa178c0171b82154434d82f1233112463408491156d0bc6009839704760bc46ed4491892208f43068491047a12f40fa85f51afe180433e88590c5617fe2ff8eaa90b317d4920860089231804248850f0c6e18ac27285c91059124630081f50a1e17d435a8113105a0bb430f954c866f143c8f6423d8c0211042488473072a08f419b43698ae618f219bc681156d08f633e81f50c02193422092e1092211cc8ce93c5006e0d941b48ed909d6143c262865d066e08f4703483994da07ac5594037802e1c1c0b380368feb154408944918c0222b441c865d021a2164244846d0fea01549ab84908feb1804456883910b212240fa865d021a110408c81670e0e12463fa86910d02185464889f119b6124453d48598c0211040fa88ad10721fd442c83f709d6059c4f5485983661a044f88ccb19b6216424b8e66907312dc41c48ad8c0207d445688b38a1e5012456c601098a22b444d87f50d0206cc73383f710b122b6300844103ea3b64275850f02ce13144f546eb802e1baa42cc95919b520e6287853e905b143c35745ff87ee1754176869a87f30fe42ff46018d062aba19bc3370c021ac23fac017105a1fd4289851510711fd634188590d02334c41681f5115a18bc31586a70fea22c607085d0915b1a0c42c868119a63ab40fa489b93e635ca44cc5951a55216600b882d0a32145c41cc1f5064e48848d2482da80a07d22f8d3e70c3e0c1caa6444987ee44c4274844902d112466c782ae83eb1a1454140b7802e0234a588035225a0e0c23740a59c3204da033c35d06f5019621a86f0802f216400b940280c704543fc4025a1923e7410890e8804741f485c85312169005e052806505220194472806700c6008c00b802503ea046424880b713d212d41a888b7264a22b46f8869a8923005c0118119004a07d403288e50b6222b424888b71be2386c806449180ca23943268e33277510f625d91cc85f70cac16d40f589224f82032c06501ea4b747918545014903d607a80a4823f20b48418f530422423207ac065280638dc05b40c5881e0e9a05bc06307bd01ce2a4818680cb20e406280b700ca018c011801700e6113408f81af26f501ce17d806700ca018c0118017087a01cc08f937b033e24d4899880f0eea47f41a2407380e603d221ec0f50be224fc039c073096a0292039c0c5016e019403181af00e503d6a0388990be224bc9d9908b021a03d4033806500c601cc37c8489124610f447982d111620c3c49589310b1e44da44cc5f1125e0bec0cf93b300ca019c168830f01ea5344491484788da53e22f8c06700ca279447e8d071b4a454c2f893b301ea211c4668067278e03d4423889b002e00942d7892b03f624a40f486051215211e032806713ca23f46838da522a622cc25d88468be312ec05242fb922e0bec03385f112022264485d0a911e3163c85e4899921623c42d891f71131240600b8025121637a4478c91b0cc653bc17d85f100ce36fa2f8c06505f6019c8fe85f091971524a3d45f18bc2246c32982fb00ce01941688ce51196247c45885f50d5a23c448c89010536153c48780a50be2242c48d86411d8a243421a935e8be3246c24484950a7e17c248fc91b1026247a672d4ed1237242c48d82fb0b6a19ec94e867685f7339417d85f099cb149c0524cc3a48218dc89842fb85be242c03185b50976330a11ec63d05f608f25c4cb891c9e35bc2d38ce49c9f16842cd8ce097132d5c5c28599171122861c988a09833306415786150c36515a3fdc29b23ae28bc3fd81dd0a8e15f25bcce5923ea4492590cb791641392e56d8e35959e30a62828aee983f023ca08442f9862307c61444198826)) (q (ReplayFast.packedGroup 6 0x18dc32582fa91db16544eb857d0aaa20d431c866116a60cac9ad82db1b8604d43df4669a94e29ba17dc6610d0e0bec65c45fd8e9e102219dc33b0bfa4e422d6c3930af50f662ca85808653032c75240b19ac216544d180b0850f17fc2a140b19ac21654058860726060a1c14b8bd9059315443a042878b2a358447680b181623584331859507b20b242d6953b0522181c149807b05be19a436491df050e275c2ca88b304be0ca42be4669819a109478845ad9ac216b41ec45119c66150a1ccc5110a850b2600d8399126a0b222d6c595072619a42d6857a926b16541c3864b13ae15ec31b86310c5624d24d3c3c307763c6a2cecb630b3a32f42478cc8865300340cb83289347192c30389a308460bbc759825f230d268e148840523ce37822cec5a90b3a12645b845ad8aaa20d42a8862b0c7236ac16d834b22760bba1ecc0b10cc6130c602409ba582026a058c0b11ac2198c3a0862b0c6218dc2ca838b13ae16b432588ed197219a426083d88cd3165433488a091db1d0431586310c6e1194325829111da507a495c4670c7921ee15c866981f2046402d82c88b3f4f5c59e43e993ae16541f4857b00be245c45382da87d318e470c43298c72385a164c9d70b2a16042be839912550b1631c8dc481634dfc684866301620b7c2ca8d611c6e37a215ccf7b204a0514849428d8f0a54742c040f581ea167c2d489ee81eb268c2ce89a681632e2c2ca8d611a1238dc9bf80b101ea0d2c146951d0ec6192c70d428d9c6e4dfc2c0857b1c221e1431b85551aae23cc6518eeb100a0b1416082b90cfe190400d81f31b8636f43e586690bb62ada07ac5951ac2342471b80b105220ca45c580f50aee4dfca8e876313ae0e141cb89171c76192c08e88a71ce630f409b862d033244042739025108216744b940f593ae35842ca829106520e141cb89172a3a0dbc71b937f0afa0fa4315828d061e0b244f4887b10222d2c5a689a30f3a23cc07a428d85a60a3411543298b0215ec95d800d065239cc09b4e37872648244be40b1a6fe34246b0864b0b2a02c41a58e372a3a1d8c70d48a7914e328a71bc5810af618e43158e19a5760b6a058c2910b2a047470c951d016220444c44e198b0215ec0e68e178c5636aa6f4c1b3023a409484989730b3e21b26edc9d70b2a24362c08385121937160e6857c9b570b5c6d582d49b7f4fc42914dbd89ca139c0138e5491a309e44684b8b9716506a6d5c8a72a2936968d180fc9b1f19842f8c33d0be135d69df880e93fb27f46d58cf29ae7128467a4d6f9a421c826b0cb55148a167c5784b558cc62ca25a8c0ad00f91c5638a8d4090b31594441459796aa165c5aa885916a1048e22081229ab31c8c58f4d21817251fa684c66309893396326868b088218f2670d4591a41337e1c483d8809f013c2394cddaab2209a66dc33b01a1333e198833301a13336131937c8bd3250c2f44ccb8a4606542754cc7a0ba04fc7bc4cbf854247cc03b80a6997b2d342478b4a992302bc91a4391872229ea60fc0e51ce1250e4a18470980b275c2ca8bb78a7e24bc2a24a058ca213bc27d9196926b24d423949c58962333a4e1c9c51386127460749c5891e12a44e2473d8e7a123c24e8a04975f0f84a6d41b9888206e25cdc50512752d4e9ad842520c927f624e848f13f92d3e2788adc93f738ec16d41b98c9a1a2c0dc49f3a50a0d0a4f8c67f23dd27b633f86811ae927ae1879230935b416457346698ca22e444d68baf0cd22eca479c8f31555279627b853e8f87067c2a140638952018a348d0650c0a4ea2317c3511b450386348865d01c218bca6f8335280a3aac3e1880105420cd432e864d0d0e53342208d07234604dc16d88d105a920061508199032a029c16d47c385420cd432e864d0d0e12dc28a915310020b6c3e180a6939b0a841848deb2736257496088b7a8ca0b6a394c5dd0e5118be559862f15060a0455a8a6d14762adc2cd8cd6916317d446694928c5f190c0fa8a83156a29b45568aaf14760a6c21d88b6864717d475583230c5e18ac45882fe92db0c2c8ef4901861a1a6a0f7c5490ca619040f748cd8a262332348c691131121662cf8cde8fa7088ca6046918d222ae43e98ab28d2307d455c8ab3155a195424e8b9b0bb21a4455b47d394da417c51d47cf8f9e1f6ca60477f844639fa396c10b038600d22ffc0bd019a06ba087c10f0bfe41fc0a190388bff043c7a045f18a2a1aca13ecce113da127466341d38f96031a070c27d01c20c9c33082a124924d6c0e992c11b85115614a8454866f0cdc330887126b6074c28a816a88ab1efc48f94dc8553258c0b582a923710cde28785f081c303845554303a65630da070c3370e5a0c0c324827d066e19743bf8687156603849e284550bfe216222ac8f303ea1a543a58a5508aa0dbc20494d314750386070890111e607d43de87d314da28ec0f48ab50b36491a070c65d0bea03847559493067244ec28e4017802e27324acc0171ac124fe00b8c1e888f005c2234935802e27ea498c0171b790e0600b838086b3005c1ac492f802e385a2e5c0170b9516b600b85ac87d3005c1f441c9802e0722495c0171db524a600b8f269247005c684432f802e0cba48fc0171da9246e00b896c9233005c7fa4917802e4ab2487c017282d243600b8efa8bd3005c2f4490b802e47ea47ec0172519) (q (ReplayFast.packedGroup 6 0xa844fd82fe9117178444547f1916e3c2c3f849c5938a127424c89f4938b27145084f2d886a237a793c43b11bd3c8e78582da9e3f033c8f24f198bea4e42673c6370c62339a78ad24910e24b04a3282d09e2353cc98c82d086b30cac33083588f130f442a2476b9bde1dac3c44323860e0c9c191409781b2025a144c309046a0a2245bc8b727353c2e96094a4967f10d451f498193022cfa784d52125f537762528ddc9e0f16c42c041358cc204d2720c82107ba03820e7cd25039d336e19e8cda826b0cf409a82da849f093ca6b83428f9f1f3c3e346ab8d5619f20e7c1cf1c813c0e0f28ea29aaf355c257849d159d385e8b48e169dff1a0c3428ba29b17190c6c54efb8d061a146244eeda7624f52642c6850d02321245fc8bf24221ac21f6c40900aa028c20080bd07d93b7e2a38ede9633130458c4d6b812602d439045cb9ad648ea1fdc03507f6172a13ec6631bb609f2774c3d508dd3b9e11386a49a6319543298d309dcb15242c940f581ea2b2a6b5c6371ad513c652b84f114b53b6e1b784e09dab2a9c0d08aec90d321a47904ed38c863e4a766c389081133c6065823f19f9244e67889131e413b1e7c39097028a40aa37ec6fd1e0d3a860198ea09d8713c45664ec199f21e6a1fed39307f93a862ab8ea09acf19fc8d540ed81da359a72fce5f15913afe27694ad0be53af6279898a9d5b15247514ea5a21a0ef47c24ea38c863c62750d4510ba13a0e341868518e5353e90c8d4e9cff0fd42eb4d53a946139a076c0ed1aa613e469c4d6781da359a37ec3bd1fc905d60ba81770dfa48143894e7589a23e52735c3bd214533c66788145027e3fe2731c0310735244e4898f34941f398c7b2489b91364dfc5074587a1b6050c82a45838b0e160c8704e67822e16da731c3bd21b10d361a68f8c9cc3174c2ea80930dd534ee7af83bd218534561de90b484d709ac1398f72891b51ac69d8d15091a33a272ec25528d934b67ae83b11eb50bee17d8e60944339749e78f78941f28842568493141d2886510849b1a5939867bf83bd21f9397e2788ae29cbb0ef41d88f749cb7545416b4e4f8e62087a723cf5328a63d3a715c76b0ccd385e70b889c9c3323342a14e17a75e0e4ca99840900ae005c81b80a3017a208c8cd4dfd8a7e10041ad924486370d6c18d4de988ee1fa236bc6d708e9376e25884991415375e53984f114dd371652084f1147920b6330882c9b871f443f28e59296a44925a7cb4f1585318e1508c63122d328632986551941365e8ce8d972315185e56384f315d5118e30b84629b7b22741c9903703e6005a6d5c5db25c9304e8c891251cfe09bc7234c019802129424c8c0e980330042478bfe8e2b1c546078495182516262788a9c80130c2400442318d0219049ee4009854e08c48c285890011369e60f85aa97130e245c44d619316123c4c64d57932212544c64ce583e215fa664c3852a1d32f61a38145043d32e68b780269947227439b49dba88a16144ed4c238b6211925c7c0af0d352c1e58380f303ca2e3a134c5db04d121fe43f8a6c977f10d45e84b89a65e10046718ec490030ccc40048df8c8e237a2cbc597171108a6137822886d710841b5400781b6001a338c5b10ce11246184849086cf0d9c6eb4923817a248a476c55311d92e2e0438e2a96c7110c96546e78d2e1b9c13348c18c8e23022d2c6811d7d085e2ee821684271694109426989e609a25afc3d91d4522be13c88ae90c3487c43049298d0a45ca491c0c312511536a19892286e70dcc2a68568969b2a844c981a115cd2d2e9fe8a74967b12c424c8a0c963304c4881493593ae2eda44cc4890a8a04c243dc6830d022b823c5cac509e62ba238ac4a1291519c61c7858086ff046401a837f002d0f8e1f18714821718dc31c862b0216065e0cc81970d6513a601384e88b3f1a143408b3681db03b427d94468aef0e246fe8408889706ac1cc43e98f1644ac65843d9a5323b0a1c3d31f177e176c68741cd839a19c45af42a9832a0aa217dc3bb07863de20e6c4f3148503d62798aee816302c444c844b1ac203d41c785952966160207ac44b016219843438d610c96198c4eb859507b203d4a9d81f3070e245c01a852f0c7a20d42bb82fb01f211ca07ac3d901620cec75280b11ac2112c33085951ce6073449a80f507d2363c19a8da687d335840588661089639cc2ca81cd126a0cec34380f51b1e477c09b830d0656167a07ac0b11ac203d42258595070e1e143308663098a4dfc1f482df036621ec6d543e9a91217ec330832b26b646041f449f387261602495c64b0aee24aa49acce50aee24d21ecc44b1ac20e4c1ec49ef8caa194c61148ed870a15ea453c09f080916763308dc326b5112e6b0859d0716112a2cfd2b705b5112e4768d6101622c64453844a8b3b17f4476444b93ae02c46b0859d03ba1984343864b0cc616542fe857700be0e1448b863d08960c3c19e86070f0a247c35680eb0a8612f440889f30b3d112e44c866127221acc67189ef089600bc41a94f493df275c28c891f01ca1012453c66106564d6c4eb85950bfa017c1c28291122e229c7398dc291db35842ca8465163202c44eb833b113219844768d8f2a96034407580e52a8e4df2476c663097a358405888ed0b2a16745b1857d1bb627bc07c80f505be51524f7c663016235842aa88350c72) (ReplayFast.packedGroup 6 0x9fc3458631048e15fc1c28e5110aa1cac39c82590dfe057c02186f700421d843b2818104c105663188697048e17f4133857f07fe3944aa180790e7e1d24395815902ea0c3c30281bf063a3b842df826f0e3917f62bc85fc82eb05d43934c1985be11a21fdc6451831059e0b383fa88c71e8c23149058d1a2412445c4fb2846222c6b3424f8626093a638c647259d305675283c11e552e1601d8c8a92d713fc9168c7091a3190c60a48cb8ca6232ca26469f803a38722f7c5ef1cd517de2fb8f4d07723d3a2fbc3bd0782427a2f7c3c307763d322e8d0ff077a3e0217ec4c90a3500162638004847321c4924823905424de47e18325060e1a241f28b8505fa17342e885ef052a1efc49f81650d3e477c2a18c9b107e047405881f70d1225ac2fb900f12be2344094496b9d221a6a34fc5d124920c1c19282fd0b9a0a842f78fc3170a07dca4b868911ee1a7c2fb91df023a341480b469f9cf61a6a2fbc2e10b72107c2fb45efa6f20c1c4b587be883f09d420f93630d3e17ba2fbc6891d0e1a6a2e8c3f105fb0c1c924823b05420bf419285d10c563f9400645d185424de443885d10bee3fbc0b287be9fdf0c94183924910e20a8411d82fd28ca0b6c30f9186970b1a24482c307264923de4828b8511ee4cb45cf4bdd898a24dc2604b85970a23dc5ee4fed8d2a4a5436d4feba2ae16b40ee859529cd283621d850514190a262a88289001d3fa60d09144818f13cc08a84a3018e31168eb879d18893f9e9e985ec9fcb0c1c78545c38bb6170a622c2af0c363112785c2a11e1627ea7bbc30f1d5d258605889609a7702c409446e983c6316c3749508980f190c3238c0695f334ec1dc8af897e755145f94f258cbe0b7a735ce6b1ea53a5627f88168c4318ac31c86212a810c16487830497530c344908304971b2d2459c831317192c1e2d887851ca215fa3e0c5af0f8103ce58380f317ee078c5d4405980be0164a9c4bab9eee3df42688f3887c72eac1f18d369c5b02c432886da9af70ed46bd46cb892a1b2a3a1c22318b61d0ca60460b8c3238b4305482b891613fc279843518e23a54413882b0f3a1f24a5b92f886070c0c9174f0d84be27a270fc64727d935b625a920e84ab09540fb4491900a200c3d99135092133b66af8cec9a9f103440f4b9987622e62596d24b2486120c20d8b2d1c3d2eae1f18d4e8fef06340c793f48ed31da43fb8d6d1756051c7924d6d8fee35b47864f4b8ee22822795c3b91f0535ee1e18f4a827b35ec0a4813d1e55398e00d8e628413082403f4cf199e205ac6b24fd9a00a3d3409d90409dd3197c33c49f593ea28b41d18a109aef0a8471d8d76987b0a948d443d787ae3ba2234c62d18790d9e234836707b5213642684709c93106c86e48138162204a03dd02307624082027c07b1c92013a1a6c4b923990bf6960951505f907561a681d49e7b13ec79e434d877a0d32672c55519c93f3631b90430a5d0a16345946e815b0a140564fc187ee4c22430c65f21dd137e32586610bea3aac3fa86af22820cf419a88610842137c28e4fbf87ee212a7dec54f0b4934a632a86531a5124ae48b892a80ef0a8403b82fe9f7708aca43807c9f730e141cb8916982b19143238c149f6f07243034d79971a166c6bc4f15864a3c527d2c67f0d0a2e9a744c1e929010d6618583589ab313fc32c867f10323a243684b519f4a29724d4ca7b03d226a2391cd590e4607945cb49a994f607ac588499f8cbe19245a882d0933b267c4ce81e913513ed605291a3026d3ece0bf8b629f632d4c28e935a9f5f28242778a06987b18dc31d8c3c9f5b17747d64c818cfe320266eccdd18e13abe1508eae9f5b07ac75148e7986a239c60d4faba17e0ef46964f8b8cc23e2a7d4c2a1066a3aba009d1312482004c3838d21032a25627d3c4411aa5267e0f5899e9f4b13cc52b4fa189de536265fc661066a32fa265c4cb12752c1e2ae8b069f2b01342044f938142509a5bcc3e106de2de2056c33f01593e3675e89909f170cd48f94f8781d624fa11ec3f7047918a631494309b07360c2e9823b00693c6601994389e0717747814dbfa40e12d46df460183d63d7210ac2151e32028448744e593ae0fdc272826308090a0696685f50502490431b862b0c023aaa661c4f719853bfe5de8a7e9d8b198c2db4ddf87123b1425a932f1bbe151467192b50805229e82f8dc489cb0fdc83686250c4613942759241032a229c0e44beba32a2faa22aceff03560d3c22a4eff8a86553c28987be97d7190c3e592c317d607ac77f4f7b83d229227b9c3890dad112e22589d7052a1c841f787be9edf02841c693568923253c445935280970fdc02584910c6e18026dfc3f708820e2476c8707032a36fa7b6d2c514853d7652d84ef14b93d0641f86cc9dbf3d045f18edf09c13d6e1fb8db89e83490489885e129f93cf627f8acc8daf12d436b42a7806205aa0edc2a703b52c8e59193588cfb19846c792cd0cf93c66a428eae9cff0cd478c4e2d8442532a1fcc11507f10bc66e082f083b715640ed4135854a04d2714c64d230d0dae31b836a8aaf155c73f472d96c61cb2506c6831c5902de02a80b685e31a24178459d86822112195c32b0b3905f60be8e288b4712842d148d18e6e17749bb462191a20b6a257c621092a12bc5064f3592d6148a29cc4a50a713cbe8c1895893f7)))) (q (q (ReplayFast.packedGroup 6 0x1df41bd411b8796036c911812c81ab04ac86d8067203206ac86c853301aa2e147b240d58256436c86c80672032035486a820b0235035609590db21b200e486e80411fba023441c90e104fe099c86b836101aa437c1ea857a81ab497493a80d48257437409582870082283c0268fdc850f437486c81ab00ce40641ae8f650076036c03886dd0f32099c143435d86ba04ac01c8080825704ac1aec267080104ae1d7826721ae0d8420a8067203206ac01c83d307a243647b290df01be00ec03889d700ea1b4c921924b0752160c41c90d302f2372c8678959032a0664839905501e204aa18ecccb0a3509be2de905484cf43640d5826721aa09bc7b28f330dba1e6406e826717324352137c0410b15099e1ff826180823f72120c1012629082e3be80d58f2e18d2020c0d521b64364033901900820ee42164099881e026206ad0d900ce4064020840f01aa435404cc3b10131035606a803907a6020206ac067203201040d58f65141e03520d3cf33266a353a096c03f0415019e12090d5034e436c033852703560ecc096844d08de03fc130905508f621443d6924324962cb4102888f21ba099c86b4261825a09040d3846f01fe113486a835d21b60ecc0d59313210a0eac98c90dc825b09847ee826f025a4152137c039034e436c12090d5076611ec5568c8307b509868a38241a1b2069c86d81ab00720ee413087972536090486b83ff1fba213c1374261834e436c1dc840f00ce149c1308f6501ba10aa120c1a721b60ee493a831d0409069e01c806719063d9429381ab1d3a090486c8a0f081e03740d390d508561e5c94d8075109e23a47ee90a9249a15e41328da30b6d101e268898e8483019c25a811c834f019c29381ab080d05de1ff8240802305dc0d3847b00221c62259c71511cd035642780d518d504b607c94b08023490c92583a7002204b2120c24121ad101e79986dd0f32207a03acf6503564a6c42780751fba1d3c4f4406780ce0472016c5af283200b49ec819d884a0bba033c06721b643641dc819d063a2ab20cec06721b60c741c490d5075e019c86d90d9089a06ac0ce83db0f0e1ebc25985330a5a421486e818f13750c7623b847b21ba4c7482a4067a1b2113401c846d21aa019c137cc831ec9019e1d881ab007e3ccc36a877b00cd098601c8c82835706ac86c41b1823a046407f846e835700e41309085036209bc0d581ae84df09bc0548261210a062c82a818f21ba120c7b28a0f0b0e04ec80c811d096a2ab20d5c1b104de098484280391d323a740d5831d1eca101c95a938d2032006c09d813720a9101e74e8e990072098484281b103561ada18ec6b724a106c613780a904c2421401c81b1031641540d9826f1eca04ec80c8291256909be18e826f20aa101c86a8f650b0e04ec3889018863b101c86a803901cd09be18e8a0f04c24214989901904de3f7218ec261210a062c09b801b063909be0c58137005209bc0208098885b103c04c40d981f2211a04cc0d918aa0262203c039080e0ebc1e4807f1ec9101e7ee836f080e0984842826f01b210b43ca86e124711046382815084df104c20890e112364372130c03904de3d9413090550272320c80c431d80724562130c26f1eca00e418e9019028e098486d45bd80720986709920b21aa4c6486e857b075e436472480df0a6209842c5c0a91fb915ee01c807e863b09bc7b280390fe509be034819f0296436c0a290190df203e406d811d089a11b486a934f06ba046402a86c11fb90986a6a9238807303a4072826f017a02ec05a803911fa421201ccfdd1eca00e413086e301a60262143c58b21ad09be86e80e5050e3f72130c069033e09bc05c8260850f03a47b280eb210a09bc86c80b9103a1e5c130d29b04c109fe1dc90da84df03a450742679e2e41ca130c84f0df2051463a901884bb383c706869a84b35264831425383c61a4c402880f0e8a475c12c8252842f316c9948746839b02c45de41b78fee06da0dfc18f2a4503d664d81cd135a1a2c07a8da320d606fc33441cd99361a2c07a9324837f417c0e6410b828a389207ac6690f1603d42ca80b120d6197c33a81cd097e166c8e189ac81eb073410b8b51061244e414d81bf0f1609740ee81e9135a099c96482610eea0d0c518830f01ea4e448e185f5021623cc30b906b07462f442298abc84c309740f489ad03ba085c5a882610f15099e12e81e9135a077410b8b510f161d5c130c80f193241ac085c5af0215097610b8b51061244e40df878b193628bc927875723ae03d4407876f0cc232641a1906b061e52fc359851913ae22ca10bc1bf0f1607340f1825d135a15242cd9063042e1f643ab8259a7020acc14f825884bb1e2c0e681e3238623cc2d0825d0e62087c0368f8c84bb1e2c0e681bf238623cc2d081e30d261d148eb825327020acc14f8259101e326442e906a84b31dd439a8343068e087c0a281790dea13cc38d41bf8b7a0c2c18386692272073414d8b510f164e043a987570faa203c8318c99135a2364835418190fe2aaa0b1ce71050e4df2085c9f3023a15f431586391d66008432589d70c0e378448684052716108c45982ef02c6042a0bac0212649057e9d0844682b30fc420240218c620084476857b07165474345868902b252b4411415980f2057c15d86c880430564010857904b90086346868902b2) (q (ReplayFast.packedGroup 6 0x467c102402d805a1a243258e330aa254848d7402d8aa2192c8c3802d04c61d3c072857f072e028a016c5512a42192c6e0868902b2075c068954f040a0a5c70d802c840b192c8c385511346095c0ecc6050ba500b62a1855108120e4c3a08545005a130a0ebc40507ee150c2a28409072615443a082270bea506426141c9898615120bed289022d059e06680b90196063c49f85f2804f2bec5b983a316ad002e102800b03ee0bc40b380271b71059e0058e3102ce1a2c005820503ee4c94325936f05e247c404983ef13ce338c0be8575054218f43308d210a460ca4048417da8da2ea44bb805082cf081400581f705e247c46dc816713ce009a0b3c205001607dc17884e90a1e143417780d38af2102402b91bc8123333c90d400b81220bc400540c5842223c2005c2051b7202440e48397072633244eb816705421a2c992864b26de308c10283ef004e279c1ff84f719c6075c17787c10b2a15cc728863d03b20c3c17680c5057e0b34667801101a6389c005817d041641bc83e8fd317f64132105c2111c4a082c13985d082fb3ca479c8f7904d6103c0be41d9860a4fec91a951e83af0a8419a86610d62254418241c9812233244eb84010afe10241f7802713ce18ac40080e5199e034413b921a82cf0244345820504824b04325822f004e279c671921b0662089204ecb15170e2f7c0f18c3e8123024404e8241004e0fcc4f383ef24360cd4177816703920814048809d1ad6090401383f313ce486c198840907de333c19a81d726de07647668b4504da148a0ecc091013a09041f9802713ce338c0eb816724360cd40e484090b6e0a8434585b50cbe341c2ad801d1b92354c2b2880883930904048809d004e0fcc4f383ef040a35ac90d80e5199d059e048809d0482009c1f989e703ae4dbc102923482cb23dc73b4047933a011a04ec3f70b961ae411685d502ce059404e81c883af1a643139184812308dc18382ed0d3209041fb81d9004e338c0eb820511f60fbc048868b04ce09bc13b93fb11fa48d401792b90506148c2a284b71dad09be7668e231099099e11b8307040a48d411b869904820fdc0ec802719c6075c10283f307de09dc048868b047e007495c80d111fa0394204839b0f121984291423784820fdc0ec91b50d16477c12083f7040a076434d86271aca08dc01383ef03ae0fcc133844b0c4e359400e826d237a1022136c39b235e1e22133c6271e690766271802683af081412083f727f607640eb802719c6099c34586070d5a1a9c17f86990c79099e12083f707de0bba130c7691311090620282051a910896165807c84172d5c7018b58840b0c243458b8e838304c481241bb8cb213fc21a848b0cfe191440c806519021ffc6b386d102f2037c3d5841304ea057424341ab886e12420d3ca7b030702c48ba41778caa02c436583e12335055602a941c825f12ec602412da27648d4485412b8ca638ac2c9411b91523e02077c2dd01af197c9a440d58626204a03acdd11e85019e58e81e51729011e4da89c703c62692020cb7f1ad22f5c63c86e9186900ee6798a0b0946349a01ccafb12e605548124031937e0aca008c03b00623a6474e846900ce11c486d8011210a062c80c81ab007206bc8e68d611a0900ee00890850062099c86b81ab00724c5412081050a3e41cc86e84ed080d00c6008908500724154018848308f6437428f90da806300ec82a826721ae010410280750df6495c46284c9006243742689073002242140c483af0ece05aa018c26721ae0d8420a9055008201d437d925707ce16e446284c9040a00448428039031e011c4ac90cf01aa031486980d720e605ac6a1801b00620c1c2a640d780ce40640d582e324c9031621286ad0cc9011e13390d706c2105482a8041075a01d437d925707ce153c4628701044a08141d7803b00ce4064077808b00723a5c74d90e1269a179c2c685bb0bc6134c85480470d76070406284cd20e503560089085031e00e406b40c584ce435c0458067203203bc1b080470d7606ec0089085031e105492b83e70b72231426483af00720314869818301aa035e0da853d023503561a0831f05c217948f440c585f2546203ad05500ce40640d5812e8083019c80c81ab0f0e45e4097403b9eca283c03390190076099c86b84150356436406e8c8e8023004403a80411fba03140268a0e818b099c86b8361253649d486c80df00ce40640d580c501aa54347b240118022436429880df04ce435c3cb915c80eb0ebc0208fdd0022436429880df04ce435c1b0812b21aa01d486d8477018a49d406b412b84ce435c1b0801121b214c406f84170356069c2158f650f2e035493a80c480eb0ebc0208fdd0022436429880df07a60f4403a80d78f2e05da06ac01108ee120c13790da8023099c86b8011081a4362008c12b0236437406b90e100720354869820b025a09b44ac819920aa04ac86d81ab21b214cc008412d81aa434c09590db02f2099c86b808b0eee1c640d5883321b1035e130812b01ae046e13f90d881af035c86a80d521a609d409590db21b2099c86b808b01be14cc48a879902ed035e13390d7011604ac86d80d521a605e413a811b1eca019c80c812d050e3f7406b8e4d260d0a1e1d7804c825b04ac86d80d521a604b4105c0df21b104b613390d7011605e413a835f00ce406422c804924f2) (ReplayFast.packedGroup 6 0xdbc4eb853f00160d6c9f88dc309ee317c3df8817192902de00482bf0d2612240589207016e2b4456c8651075220143f28ad508ae060c1b7840107c2238467a40b7801a00262448009095612547d0851f1559002607a8489016214b45678655093229d455891e30712483c07f810d0cce4ed4402829b23ae2a2c15981dd081236cc05b8eb100121802296c4890cc6226c28fd20701e914569648a8a87c702c428a80f523ba3d749ac880523ae10bc4b083e30726385c08682b303ba0fb42bf45158162145479e851f1e3a176c670451f978a2f2a28aceb701622f246d58d3e8a2313e457240e38cc2038a287c0e526f9038eaa589d70a1e17c415f827b0a2614442a180e326f9144e69583d125e514462f889d704f60afc60f450f8a8a14fc1ad851313ae03ac13dc91f01a209ec358407580ea40ea286c6951b161d5c7e444fd945e2a2a276ca7b01621f1a274c8ed1e3113362a48fac893f19d4792915483630e4c0d88e16890f183c241c0b10ccd099e65d8a0a8063121c2ec8993099a149c0188267130900c626680b1093e475c24184870bb213a4331852705220b7c0d98def100644d408e803103ba308c263860d0072424c3f4853121f100c64c194e7006113a64c189b5135628bc3c681dd021a328a266c00b090e176424f84830f3a198c29385b9099a26d44c784e3135e13f439b889489c73ecc1c9826d0801133624385d9132602c46f78803226a25fca3b89830016127c8eb84cd03ba0acc4b985e3129e263a266c6630a4e308c9e484c70c1a133414882de899b198c08e80b10a4e42dc01c82010ed5121e05884e31bde200c24f87d10a9615a41b786810ca2149c4c184cd090d138e24f85270d02260c2438c7101ea264c133c9830162198c36f8266890f19043e584ef090e2612266cc71118203d224fc6510162517a241c527048e0ea4401913509061fa44ca44878016263a241c4fb131e1944058945f0fca265427f84f70162120c2ed89b08907194434088e10db60f8476c80f484b309641a1446383d20acc0c384630ea9088e2ed822288ef1764716446587ee0c7489844598fa207a4619442d947a045451a43459eee0d12133c39308ea099c262442b8b5e108e2a885ac851b0b3442e427f859a12fc25c85af051a28ec20b8393036621b46bd827e882f0b3420b44158b5e105220bc5af097e10564f988a1052239cc63b440d83423f9a203c13b11a90fce32a86ca813318ac04c414d80160532166c5b305990f9e9d78dbc85530aa46a143d58d0a1fea1e9c5150d5502663118ce6808b011404c43cb8626182a1d6c6411fd90eae8998aac875302c46f7439ba03605aa0bec17d1d6505860b08ac086b30b741ac4399999e3aba166c2cd08c90e06315874086f70c3c4434135870204d44594361867a22ca1afd4851d550d7668a8f5686ab1b6c0059194866312243318c231b66127a194c1eb042d0b963e9933f05c90c7e48982bd1d8d0c166dd8a2e85e3408c339902e85db07a435f8e4e85c72b0407a83f8859b16bc1c594b28007000c7f942bfaa8e4c5c15f88e51b6d0b2e16f8e5a857f17ec4164287a7fe1182141c9db14d509fe84e83b71ea509ce25c8ae3097212d4135827f1daa2bb469a84890d0649ac27c827284ff2f8c25c84b51a6a3a0c40a87db15f609fc1f28afe84ff09fc2f0906484ff153c5d785c084e712e456b426f817e3ec2135c4b91332099e058826b04ce264a135c5b10ce20e3ca59426784ce12d425c848904d6536c4c18fb304da09bc6cb810d20962612137c3e10cd620143d98273131909b60058cb884d709ac136864d1d9a266c73f954d04c60c32136c26b04ce122433588050f6612d433f869d29b636fc1f08a1925060c3c1368eaf04de09ce893898e84df3ebcaaa89b084db09b44e789dd0a6e281a136c803226a20143d9912713a217b44ef426b87ca266c11c8689091219ac40291df0616260c4ce86bf0d5226aa133c4b51321093e2a8893684831a0c97241b188de06c431b9382846f52442da8f250cf5089616f8cbe8393102405483da833b0604a1d897281a7176c69d4079854222da016ca7b0bc6311a006c00d005a150c2a280791c32551c06985af0b623f840c2c22f22dd034e00680792a8e553c2a189d7005a369a03cc00d0a8600b403c85af033a506203cc00d0a8600b4325807901a641b434d8631004215fc0c28db881a7003403c822501a60394611924d113a0722112c26301a701e46118409072600340e44079801a150c4eb802d00f21d3c2028e7108420e6400582250f7e0c3203cc00d0a8600b4325906d0e9e39c2006c64b001a01e42bc84091b221a6c01080d28447088c127422798b233a45dc8c0b16ae05662a785c280f3056430393030a7a00343258225235e14443a780790811089612f817482b30034325853f125e024caa18e330d36097c0604079a47a01e4211894a801b00342d791eb01d614f4325942d0c6214449819419005a0562105c657270d081608d80c50021075e005830c801b4c1400641598bfe06bc6c78602801b0564075800d0c0e16c42ff83eb035e51a449f818f040a075c3528f0109850816325800d01d6181c2d8807f0d921a6a0ebc02d199900366f286050afa1814457800c82b3056407580e706aa1b24992415986aa15fc3189324805b192c8c38551005a))) (q (ReplayFast.packedGroup 6 0x14cc2c388b511de24240f482ea8b0f075c05884d710d615ee1f2800926da2212299c1d709ae02c42998655129114ce33381d68a53135c0eb8c991109135e435880509ae14a43f2875b0a6646442bd85838a9a218a2bdc239111114ce005855a8a5320143f287b30eb615ec29b855b232214a4299455b91c64dc447f45378f661d6c043808b0a6e160c9b8855a8a5338a43f291910eb61d140428089061614a45f788628b071ecc3ad88f526e214da2bdc08701161a34183857b232208e44ab8e7d23be24f22bdc3070d1a021c04589531cfa477c49c44d7920a135a117c22f04d915d672e924889af135c433456991761ecc8eb8745010e022c042808903ba094415686930bb6186c48184db2a220fdc47c45658a9e171a26bc8050eb6135a2adce7d11f114de043808b0a6d15363ad947c8a7b0f9c47a453791a639f446d453394f64dc4481452b823a19344414529918e08e445d9371117110ae0eb80b107e7002433543598f8e47d48c842858eb228c20ebc359010a022442f81d710e6218c42d81e3049a1d1c8d385290565075e43181d706b2217c4468083010a022400683f3110221bc44285dd17de07ac2cc8549215a1d1a0ebc42b10f20a141ac81d712b910ae43e864706b2217c44680870116021404484ef0a56224477887b70f721b0c5ba8bef111210ac440452b911a1974753888510de0e8c43b44d7a6e2218a1acc88d06b22d04433435990c60d6426b88730a53045441d44d790c60d6408693710eba469c1f38881245e216a24ac65f1e15112604180d101ca212220bc58f1f8d0fce25d85b5176d0a16142888d082e0fcca37885e882f394c71c43f3a39a12dc439886310760214044811517ce04541ac8867120a2202142c87d050a223443c83f3082e022c224912710ed11263dd875f26e2125220bd1cd11a612e446b88cf074622121f9c8630116021c73e87b50f3e51d441d4359a29a4dc2142c359111a525c1f9828507ee1c8405c8d6f08910fce34583f328de2d7c43143f3882e47321acc88d10c60d641f98495a92e219a1f9d37105361d748d3938110b50d66041835910bd0d5624a84ff1c7a4a0c13a83f3074609061ce878e839b02c412081cd1dfd09061aa83a9100a1f4405884d70bba14a42208edf075220143e88961048e1574120452986aa25841d488050162135c2ee824717c62faa1aac3550ca219fc2ee80b112c20ea436d8803226a29ac53a8a690a5614a449d43558ca219fc2ee80b112c20d5226bc1cd01ea177429986cf09ae073453f853381ea1774331896109664e3a120c83f09d907360e68b550a6614dc2ee8247048214f49728681029a29ea29ec24701ea1934005830d2a9909068ca824114e514cea1e85328a6f02c45de90650bc20f9453d85370cd620143f294c10fa608849248a688a6f0f940044533839a29d200cc0191aa114b64c192c91309145628a8a7486033bb47ec42a78a9a0a9c180451f9f560edc6964511969629aa27ec8570c4112c66829002823713f453a40c5818a046a113c22715f512be2a4859b1e0512a602393770e6e0794216449d9bee37e434d44999c9613fc288448f92c6250ca0e847088f71d8c23d8712891b4cac9f54477a1820ec486144578b361c5a05bd51d26d611d2033c0b700ce308205bc1e9016d113e890858f21c9084685c82111ef90e3e08a93fe82c70c2c0d98163096e0d6c1c744439a6e31941898c9e871f1a5c32680eb0d6d058e18581b3001a0c2c0b183eb0b6e4bfc16f859705f62acc51d8f0d04024adc11590bb1ba607a42f08c0b119630221c5c8e51261058e18583eb0bfe3e1c0b192e111fa3c020b1c30b04c6058c0d9427d801a07da0e4cd17057e4c3a0d8c1dd184502de0f18bc6801300240d880b7272a4dfc1c784891b6616c4a5940b78012072413e4009836200242578b3d1ee602da0e4cb89036100260048d568307198418491b5066a45dca0281951e5e1ac2004c5d90d0206c40c18009091202c4094844f0db60dbc327846f0886072436b89c48393552c41184008363060c00480b113f233bc34181b113fa17644e186db0d8a358432a84a916b506c6331800d0261060e2448183091202c433181c9240e226c15f81b083931224331813114060afc39e845713fa0e2c0e444578d02002423b41b189121104901920712fa0dbc05b89c5128a376a0c1ccef167a481c05bc989093a2ab2004c0b7036200244538dd6801306c42ae80b70012122422b849d0caa12644cb818306de3dcc0708dfc88af002422b84b11319115e7b98aac836302dc2448457091a06c4568448d9d862af222bc0b70012122424c845703623dcc5594457801a2d3a05bc0090912198c15f80b708ae123490194eb091e147c24c83931a65147e1c98ab2891f122433180b708ae1234901836f233a043434980b10ca20ea440287d10ad218649da8a7a88af02dc2448457091e19440c1836f24061cea247c009057e1224058866319da4674901810d06de457ca14818288af002405b827d801a09f205bc489240e02dc2478009057e1a4c22b800d1a262da45548a7e88af02dc22b848f0a3e0024296800d1a1914b600486930912178c2a7853f13fa13dc4d083e12429147e004800d1a1d115e05b848f08ae1a4c5b28aa914f5115e1d48803226a20140048655091e122405881831bd2) (q (ReplayFast.packedGroup 6 0xb42155c00d0b6d0aa61ca852e854f0c249b242738246462a126c2d90ce617da122c193032a4fd2112c69d0202085656683a315bd076e3398a20834f1974aa58e19119a22c404389d70fee554c068406f80de521c122419b896e473209ac2b30d261d4c3ea808482032b940cd8101026a03846e68d4d1b9a30bc5bb81e907ca32ac3308e7f18e628bc8eb876f06bd0406572819b026a038408085950b6a30bc6aa8d4d15f62ddc2ec80850fb21d5c0ed8d35034d076e6178b7703d228bc63983370449069e7448c2e82032b940cd813501c204045928d551a9a17640d3827319bd069e6aa8d031cbe2bec69185d9185e2ddc04287d70f4645ac4cc410181de04020acc1e918a1040632e84811d4e056408085d9194a30ac6a08a15018e33fa080c65d1d4e12040808159834e29ea080c0f50d0205645fa8c9d13be324c97581011891056646880f502b229d46a08d1b1582284c17181db03d62a2c0c18bca82b311f40d0898e826b05645578381274e04d41668cab133200346a38c2f0b62031c2bb8d02834f35146548d01018e285a09ac5b12a7651c441a813482b30564148856e82b3192c66a8c030cba50646688a3b0bc217d41488cd3176605646298327060e2d9c15493e683372abc0cd91c3034e02c456e83e5052207347ae8b97161a3a245e741a793ae11520bec5f502f9066e128824d0162085446e8bf5185630b43308653289a201440787d10eea0d7c53d81a709da0dbc6e184010bc24e44357872303360f4ca5e421581620a9c6368c6f0ca6085411a42a785362b7452081e908622b7a128c6631cfe0892126d1c3155d08d6333880523ae28bc544421583d22cca0edc65d018e4bac68d41d79b66003426241c3822a3112022d0fd009a3f8ca8e804521e9070626081c0829b145c28c87be81930324159412b9ec60ef48634113909618dc2eb41018cbe0cd4a028e7f10025332045c1a115810226906816b00360a9a043c09f26f902162cd947281071d04006860c80970b7c08e81b31b3612c201bc26b241d001e28085eb105100060eb8001100a001a01ac4870559000600081d7000f221432984828003218c0a6875b0e8a0d64042808926e2000400388bb17de156c2a8856922ad001e000814d0eb60d6401a81dd000e156c1c9800e800f053400080350eb64dc400340358eb64dc40eb844d0f66475c3e88359010e022c15982ad021a186430d860f0a7a02c42ad856d227e0dbc34984e109b623e2003c1e9112d0006025814d0002001c1c981f6800f05348eb800103ba0acc08682ad0c36012c3a280850112462c003824d1179001e3d98745010e022c042808909b61a4c128885e800305341ac804b00020e540078745010a02244408bef10bd00060a6835900020fd41c184008003020c0a681d700961d6c9b887b30fa20d642dc80870116021400386190c36040411d852f006a227400b836f016200dc0898001055615b47eb8fc512a6173417c84dd1fb6107c7ea411381060d64080823b002e021c04581c307fe3fec1559070806b0404711808306b208ec01a80fb0c9a1a24043808517163f2c2e685cf1f9e03f444282c3082d040630c80830226076c095884901f6040401a41db86b2020c043808b011241d42eb80fb0dd504ae1ac808307e2040401a80fb0146480405d844882271864041811302560ffc08080168257022c04490b10556407a089c08501123f4415580008203075c0588359010600bc0ed85591b06080444285e10255001e0eb814d10161f7c3d9875b23ae0d6404182af021a22740038637088a14bc6c1823b03b6178410080b1110a194c772811309ad001e0a691d7055e043444e804b08e6001c41781008387070c1ac410186b2021c04281011f96070e17a8e288203020c1ac823b006a475c157810d0386193434481010e5a2e2c2e782ce8203020c1ac823b006a475c0e182f505f2040479181d723ae0ab43d9875b0162198426b8bbd1125001e0a691d7055e0434239804b1006001c04480851fbe0bac1a092df03ad001e1ac81d70c82020c043808b01120ffc75a90750bae43c49c685470dd6423c44281010ca6494482d86c71ee211fc00341c38c760a64157810d16c6070c487404b85d60534407877523ae0d6404182350aae08541ac83090106012c174823503ba0ab414c914319fa0e6a174c28903ba0acc08683e6829b21cc0a687b3010e022c73e887906b2020c0258582829b217c3a2808501120534469950b113d05361748359029a39fc29b42e98eb60ba4477937107e50ba6043875b05d6022417483f38116021c3d98e7d07e6002c43c43f38a9a23221acc35903ae02c444483f323210d66215808701120d644bd82eb03ae0ea4402875b05d2240c3d989710116003400589691de2255a215c1d7016210ac1f9c7e7100e0fca215c3590856221226bc2eb010e022c0448975299623fc0058953231e2522215c08b011250ac448435985d610ac4078775290a221421588050fca4e442f08889011602242b2432388aa0c8a175c4d703ae0d640eb84d7075202c4175886b0af625d2175c529001a0bac0eb8087114a22ac74988a28a67093c0044359a89a2212175c4d710d6075c04380890b1602c41d48587126623bc45a912f12de003429981e906b20bac4bd82391211162e8e1800b09ae075c04380890752) (ReplayFast.packedGroup 6 0x2d3a113c035101e1dd440280890c820d7c73f85891df62a846a58a52841f17d430385f104f60e2c2a285130555082e2619526810f275c19d86612a9619f46c782bf010e03420bec5f506da36bc1b6800502f9076e0ed882083af176c9c08a7a832b455c44e839307d90226195808881c71acc21286b081130f94071808903ae1a7410583af02021a0c3208035052220148eb819509de0f643e541959642046a071c0e3041502261488327060e082c0eb820f16ce0654044816b005e08fc071832c832b0a441078b67032a4d6a107c32724420c8a105c2911d8a198c058820b1a12226c0fb883f2195011602282fa841735ac22a41d7a6b60cac28b851903ae35ac0a641d786164ccc31481d7051e247a0ebc6b1052a0cba0e9ca910bb629420e3ca7b0bb6293a0dec29b037a4e042ed8a48837b298c52c8a57177e29820dac0b101ea1cdc6d592ee80430b3401041758cfe3bda010c175082a00820bac02103a6473201cc97f070628ea010c5af115e16bc32f8675091200841629235001a548c013864b02ea1fbc73991f1026e0b6c187926f2a06181c5ec868d0bc21544708820f007218f41b794f901ea10cc13f81b5037a082c54c8ec108b906f6386895f277106d6551859d06d105d6010913b004e16bc8e982ee82cf12647258f3d15b100860108167000a18ac166800d0fd5059e16680050522127c2d681d281db196c79640398d1237044954021800a00846d183930072160204bc0ed012e0034325906d0a3503b69b28097800a097c2be862b001a18dc04b94710526098c076851926f903b6a388d8700d5025e49182ee810706542d540798bc60352021c5ed14e100e61328408800b008400285790c96367a018c661044d00967e683d2800b0094153800d0522009414980050afe18e401c82890aa609b43158ce5106a16bc00585b10b2a01e4187919b0806013401882df0096131c30682c705724a447014031800a15fc01282890aa609b48cd811c800b0e4c018811d000900c61538024800b009418492d9072e0e144878e51072615cc2d7829105260a242d8800d00720b7c0258083098e0b1c00292ef21260ae44c585110062503201cc30922a24e4c49f81b506660bfa012c5b1004a16bc0eb800d0c1a13141cd83f1052218142aa802f1baa0b7c16381c100723e7c977402582ea10242d7817503ae16c4006860d098a20d4148839b0b2a1574123836f0ae60e141cb83f12a721814583825713ae101401283ef088e22cc0b3838114761bf457c85f7008606f40e38cfa804b183407a882322de102c9c98f1f0756009451d8b8d130214e451f4025804a2104076842f0dfa2be42fb844f03ce14c404b43f18b6216bca9783e78c0a095c73341d78b6216bc0eb43d3898a25f20bac26302e90eae8878c1510810e6e9b283ab07350eb628c93f28757198441b89d70c0a0ea61b0939087371984302825704c61abc3fa8e7087030b7c85b436b945e2a521b4c973023a4ee20d3c2bf034d0d2696b821a86570a4401342f581620bd2146c6831c0109be2ec8c7083a7003425f40c18c8e074a040d1bb0c361bc2035d47104f5009e013800d030a0a3202bc0f5158229d4545811500d5009e1d4833b00ae0304040802706da19841d588bf04c202f419d86610d0e192c30287bf25f61abc202840906d60da2060c02b005208ac19540578cc2009c06085790c9618ec1c080570811030631d863907360034047809309d609bc0604261867603445a9913a8103009c330856f030a0cec343864b017e02e419e93f30a32063c0cc8fbb05b6362431c8081075a15e41a489d304c10eb631c839b9f7215fa040c4d3010215fa013c661115e0b140138227867a39a49f94027873651c419d8dcf0ade0eac30385e1115e00340c2860d06da009c73988111476089c05890ea804f15bc1d6800d115e061416f87811632248405889d9004d0eb6a3887bf073722bc01492db073615f21d5c00d0cc20db49589405066a20049c8891f0016460a1d4c00d030a15bc25e439b8c720cae19580c084ff003413f438386020eec4894185830a0db4343839323be1004117830c830b0e4c00681852406470c1c185af09890e0e3258185231611042d685810c560d2602d8380830b0db40c285fb27f2466a0c2c687030a1ad41a491de830b0db40c2840087031a1c98d436d801a137a030c0f5155a2aec0308aae86b31e14a8e857e866f00d440280b10c821f2c094868315c900d601a80b11d3d00d601a80b1066e19aa01ac0350906194c32a80b10cd637bc00483e51a7100d624186530caa02c433580351ae634a201ac0b10cd60d649bf84830c9e02c433580091d560c3c3298655049e2dc46988ca113de07a401a91d486b302c43358def06d90cde330954b091200249668eab11ca151217ccb39166a07345824035a34e201c01a42f5875a182430a928e80030004634415d800205720ddc0010375049e000812682db00040b642eb800248fa00ac00100290b8e00086ba8487000412142d980024c1a11ec00124f10486536812103d228ea090c0b114da2ef4090864d05b220141d541218aba03840588121181a2ffc6008651227a29ec0c08b23180613941fb800b1d4208f2090c0b102420ea44028181106104862ae80e11982357c08a812085b3475c5178a83059f4f1452a42c384f2))))) (q (q (q (ReplayFast.packedGroup 6 0x36e1e084c31ddd02ae01f80250156378c0268db4815700fc012864b0c9202c447b8dc71d020134a7240a381b6091c05180ab04ee00fc32586490c9a0384959854501ea18346bf8e8504964b9447b40e182ca00fc012864d1cee3b2c2528b611801036e01f8d10815700fc32586490b2d028e01f9147004a547405183bd1d72092474040a39b3209246c9403f93ae187c313803f01460ae41ab834f05a60b5413c80ab026d028e0758c91035d00fe085803f01b6193408e864b0c3e189c32480a305be0d041a582db1c7603840388da11b1a4c346cc81211b2602bc41f40e18c9219346c280e92746226470440db8c9a047432480a30582036c4cc8d051bda36146f380e92746050470440db8402193408e8595006a202c399821d12fe10b40388d8481473674038c0e90152039c204403f8c9a04740858595075e192c324803f040201c44c1897f01464ddc0f482188147192410086991bda127464682c1068208646f3803d034901c6326811d0d3201c46f6849d027e0b046f34071827605140708e56807f193408e810b075e1a6432480a31332260c0c885270f1207d46f6849d1bfe036c01f807105be1b641a0834b0e3e06a40bc8dfa83eb1934043864b26ee257c4b080af0e6d064632686491332021c4c1811d0c96187c34c84c102623b2c704937712be0b7c4bf834b18ae27ec4c240a380d2193408e86490322028c26081311cca051470441918c3e189c324937b25ea0b7a051c10b0a861e2432481992632064400d82df015e0a5405184088323395c34c8d9d03ea051463a849c821719240859305058e0a3a085c28f058e06441478649075e187c34c82df069602c401a8e6d100a202c8eb8733021638bc16782551e1614b2085c64905be0d2c76e864b0d320b0409b8c751d52006c80d825d04e246347458db101b6042a0c8c64d051e021c1d786990c4a324415c82c7069602c401a8e6d10161ccc08e825d059e06440cc84e71df2150c0b342cf8c3e189c71782db04aa101c100821d12fd0b1e0588ed085730334065861f0c4e0d5c1a7847905a90a3e324864b0c9a02bc0fb88f7023a34146f8425b819a02f47db41f583ea388210cc99912fe086401a42558d3204fc09c8db1139209720b2c64b0c9207dc0b241f59b3a04fc72b41218c960952070c2c11c2902161898d80804b009455a405b9ec2420409f9050804b0b1c14880850cae016c163828f004a00845598c07147615242cd812103ea29ec2ec85a501c227c4110837a83eb009451d802115663a2455b4121810a016c2f18ab681c32fcc4f84085804a04840708c0d0c8e016c675828f03ea176404287ec80b7016c15c40858faa021451d4181861e27c202dc2c70522060402d8a9683030b1c0c08291152d060651d818104b629b2166c53f14e9096e012802115660d0416380e103d2096c13fc53f09ca3b9a12dcaad068226240d98cb520fe125c5584181804a0084559859b14da07a40128181068226240d98cb5210619cc83e4181804a12dc08e818104fd016e51d80250042406c166802500422acc163830904b62ab45368a8303ba152432b922f060646fc3a6836f0bc2237c0768e610866016c2398aaa859b00943448da2858f28ec1638ab3059a2e4414781f5095d0b3651d802500420a3c0fa8ab30b36133452a42c78042009215ccabb01c3009401080e0851f29b41478a83004a0084559829b14760aae349808503d2251a147c28f004a1924167428f94da00940108ab31476418c3ec87572a122a0c01280211566418c3ec875703ca0acc2cd9497152e0bb440d8145131104860108ab280c319cc8634025957200940908ab2804b00341558ab3057203d403093af206e0092030c06105562acc15c80f5157200d440291d714da295470b810d051e0aca15ccab900c20ae432081f5006a20143e58ab70bb6295215cc2ab1566018431f8ab7000a0a4415c82c5898a38da15ccab9010e2aec5418a9700f22ad2030c06115660aae55c812182422622030c06114da2ae401a880523ae28eca8493810c3605f4006855115722aec541800b155e1244558406194da295455c8035100a475c2a880050afa07745178a83000a154455c8035100a475c2be81dd055a0a640be800d05d20c240058060851f078c51d4289934e21a213fd00d0ce64052132c0ef097d084e109808715fd084e3488ac714f619845758aa5018e265a043c08704ca084c07a827f0d02089c7bd8a7a84ff021c132855d042600d440291d701ea190433087cb0bb20f6453d8a4903d248bc1568a9105320cd400583090fe10996109826504f7009c002809713ae51c41b093f284cb084c01a8803100a021c07a864115862bcc5788a770d02153c32987cb253209940058a8d01da2b42132ca7715ba10dc46f81831519084e01a880f0eea05f404482130cc20d7c5504213806a20148eb8087039a09941098a4714c248bc7d48a8e842709943308653006a203c3ba80891d5639fc18783431472084c54042658112021c3308a750bea3aac30386af061e165427b8a790ca6199c407877506862a6428888c2844f1a3c34082f514f507262528b3a810f0afc04486410cc2021c0588035100a203c3ba800d044e2a641af823f070e07243e54227801a021c15f8035100a02c43208661044e0f6411f887b0f9508fe2788dd7177a) (q (ReplayFast.packedGroup 6 0x176452c8a670483200c89a88050f664d9c282824104ea476a130ca4f04bb095401a88050fa202c42ae85dd04ba20fc2b8425d802e00940588035100a1afc4058733076e028c51a423f816208fc19b4255806a2014058800b00c61a0c12a85dd0d7e270c6eb92e484ab018c01a88050f3a2eec39b889514ad093e5338f5d00c6092c8ed882904ea2964120c3a30482116a125c063179213ec5e242499986018a11bcff714f9073e9fa82b5057a0aec19e94050d2219cc69583af0cba008400f86871c7e4f24720836f08da119c1c181cf130626140ff8a1b0606287211ac0211ab5069e005806282570a14a9a401f804204ac00f86730976009425b81a70ef207dc08e835d09524fa2095c021003e12dc08e84bb004a069c0fb877905124ddc10e84a90b4e04aa117c0651535007e11791b7034e0afc2fa801e845f069c7138544844b11dc1dc83b3217d0876216897e8433274c1ed8024842b0b8c3c141fd86361512037c2bf00c500fe01f806e83f300fc42c41f5807e36920e7c03f039d076601f846883ab00fc61e41d1807e3ed203ec03f00f9073601f8fba835b00fc83640a5807e02920d4c03f0e05069601f8874830b00fc1b140fd807e03f20bbc03f1c3505a601f917e82cf00fc6924155807e1a6a07fc03f0c7903e63218728815b2a543f48a8e81332a1408a8a6880b700fcaa64037806a201440191d7226a14540bb894f0566309a00bc03f071200dc8828ecd1f66061405483db096a09ac25c80a10802016c297801706fe055407c829105be06cc36487030cc202641f7800b1f4e05a4065953c8133146c0b3906080b700dc76680a907120f6c25a826b09720284200802f0d3e4fdc8c5863312da1a7c0178fb301520b7c0d9937b026e0334411826300ab00fc8c34037839a0e24783803723163b348cc8ddf0d16055402a92011f4d015601f80550cc2216201bc0371f663b34a6d8823017a493401f80371d9a536c7d98823017a03340468261071206940c2892708e618b431981a900b6215c37682d480b70b7c056403787123b3405483dd071200dc0d684730c6e076201bc03f1d9a02a40d68099006e1a2402a805b1cc2174c07f80f909f9016e01f8ecd01520e24882840107ea01541ed84b50b92061434483670c7a198428d826b256a48049fb81a51ce6093c41f816700b502668ec836726d100de01f81ad07123b340548689039602646b68473006e0b7c2348d770de502660d68ecd00aa0e2420080990b923c2204cce610ba603e416f8098839b15bc0fb41cb8d1200fc48041ad835a072c01f838908e64764344823910a61bb423441cb871211cc8ec91050396005c5a2812c839700fc34481d1183106b67118ecc830b18ec48b805508e505a622091d1030a3c044a08168835309b4a6d41a598ea04dc22284728327078c53741918aa21814920418580a2064c273415794420092080c6730ddd03ae256802481c307f43bf40db93ca4702031c063131d01ee1bb802480c7018c07080da80c729cc10a802501b63dcc01f807b042a04044b08a5b035a2afc9cc8063278a413a03dc215004a036c571807b046d03860068adc81b729cc07580e100f606cc1128adb131e29040d080db01ea249c9e4851b02ce00940368f5081b703840108add148207a456d80eb131e06841128ae50cfe036c9ba8e1f05662a242ec85dd23ae2b840ab8a5a81b72b6c075898f03420384520802115ba01ec0d980db124e009425685a700da4f2472341578ede0d12070c0e101d701ec54e40e195b62b8c07580e102ae2a2403d825115ca00d4401913515ba073452d8eaf242e2b320abc0e102ae093c10a802482af03840be8ae50aa21d0401285f9101a2afc4128acc81c303ac5928035100a0384544863f045e009c75b81570f962b842ed8a5a82af466c07a40e181d62a2403d8a7304a2055c34980e082af3adc01a8805164a1f2c56e85d915c103ae53980eb03ba055a0b2c757101e00d2075c0eb02af28bc3ab880f006a2b8a075c0eb15c504860c2839b13e503ae6be80ab0162021c74f8d7515c902ae0588db31786227203dc0ab15b60484075807b15c600d440291d701122b940ab896102ca54245204165801a31b20abc29114b5048601f936e8217072c7398cf081d70a44055807b15c600d440287d114ea00340fc40e7807e4f12055c2910a4e01ec5718035100644d40448ae5015600241f18ae10fd22b7a055c2390156149c03d8ae301122b9407380eb179a2e8c62b8b0c81d701ec571808915ca258456e40e7972e073461540ab847201ec571808915ca194405885512386039c52080ab046a078c99840ab80f62b8c0448035101a2b9460e80ab1821039e03d8ae3004a149c044851b07263e540738c3103a9039e03d8ae301122b947f58adf07463182070cadd15523db2057c1c30f8901ee057807b04ca4732057ca7300f60b741a680210d22146c01281671482263c56e806d03d23df43c290b880f710f401291cd096e525c9d482dd015e263c08e806d02ae01ea06dc115157d01ee7898e5100f502be6e2897f16d62c7c5ae92eb166502ae14888250ade0092051c1e5043d01c61e28024807f02ac051803f0c96192432680af03ee01c46c988f71762130c6d440ab807e0094324864d077a036a051c64b048e07dc12380a3015600fc32586490b6d) (ReplayFast.packedGroup 6 0x1f2a024c04300120a4401a8805101a02ac07a805b0c8229ec02480d3172629d48e18025104a2e52024ca7b1396342c5d0404380b6012403c8a7f14d202ac01a807914ea200c89a804314d501e602d80090156038402480450cc601e400280cf00b602ac0248035100644d406a8a8b152a2a4405684ff150d0356004805b008a03840248079000a00d440291d7145e07742be85471006035457e8acb01da2b6206ac0ab00b600240708049006a20148eb8a2f03ba308c01281c9008a01e4002858106de15f42a381df048e1a4c40180b10ca2237c06a8a99074a2a6a06ac035100a475c96487e1195a331406a8dd9099e0714190822880f300d440291d703a654245318a5314ce01e4530404981c202ac004805b008a03c431f8693006a203c3ba8803226a20143ce91d70162470c005802500c612946ee889500920dc40e381110226176c0eb8aa516022bac14e81a30686109c18a831705d5044e5318a6714ba256c53040f1801218fc07084e314ae176c56340e180b600d4402864101c20cdc3e5800b190d038600480ab006a20148eb88070c8203d470b84e3021a145414680a100c5033e00b82c48157003400440a18012005c2208d0912f9002602d80b1000202840048af707b204a46f7800114be011400b802503ee29dc41f93c906ba094c39581771541021e4019135100a1ecc04382408013028402d804507b200d440291d7001200044f680b125ca2d3c53b8a5f2a12002c54640a180b6014e0008af70522039c00080a100a62a82050c0011519021e282845b0b764d9a02dc27b00b5017e66d83ad01a1016e000808715a2005c5da8024808b01140508027149a011402d863f00bd028602f863f0089016e02f81a700b6028405584ab004a005c51e40ab8142016c27d84ef008a017c1708eeb140a50bc3c98805101a104c13a87b30f92468406f817901560f8426a84d9087e056c5c182428157466c51e40a180b613ec02286510cfe1284747879307c217848a080b1149209a4519405f8002291451a805f006a20148eb8a37145e0774055405f80be28d451b80a10ca208743fc40a1810e293202fc05b09560094299805b094228d459780b1010e016c2508b69095600940d894e680b701140068a42808b00045224015a316018a000c0e101ce016c0128001006a20143f291d70fa202c4070824700be028434983730d9a07b40228e5906de0054067918b04e604341f082af053e304a067c015008a00d440287d100b60094a4a8a84802b011401a880501421a4c070800101621b343e88e5906de016c012949503c207b41b9805f0d1613243ad91d7259204348c5808702d22a6400a92c901e254d4565401581ea149c27a801481430284022c045000200d440291d715223dec51740a1806a08c4402405f808a016c0128001006a20148eb880300c61b9402f8a2f0142033c128855f2799033e0508001006a201402f804504de2b52050c001006a20148eb805f145e07a4031804510061a4c05082511b8a00040f78ad28143152c524405f8002017c0f48a3680bf02c401a8805008a1f443e38a90808b0984022868900b6009400080e10cc604740738155279202841f38288808b198c13082df00b602c40708689004a01141f391de80b7005c070805b00be0a44043800101c2033c4ed895f022608fc18783131d5e0262089d40d1581033e08e866305be070202fc05b0d12005c0008087006a201405880e10cc601540b482df04fe017c39740a1810e276c4af8053013302644c2405f823a0dbc1e88459043a409a02dc017000200d440287d1016203843318f9301ce0a4416f805b1cb20dbc8c6872f0d92055202dd1d725de20c496481e9166d014e6ba8034800309841198a7500b602c4070855d0cc6275c00083f7001608b414080cf003602847b78fbf02264d5c01285b708664b0402f80530b460e543318715097a43ac58d40cf8d12318c22387072262004c2328e5523a218ac067824980fa0b6a000c26100b608cc070855d0cc600040bdc0870bea005ca25400180c629d401a880d0f92200c89a80b114fe08fc4a7830f04ea3abc0318a75129e092401280170e2a4684502817b01be0002119c0e100b619f413080e709ca0972116c2330459098614880e080b70384148826101c2016c0d680e704b909860588035100a1f4453d8e5906de1cbc070424984c209245f683a317d109865fc83a31535092649d8c3b09ee1f0c217423f806a200c89a80b11026476ca2185e10491038613080e1006a20143e880b10112157413185dd0d7e07dc53d823f002e00949e4883f0ae20dbc28f423f9eb608fa131c26114c6157441f8a4f01c208e401a880523ae28bc5284261816200d440287d10f8e157441f41d98c66076212acf0100c5094632a8f2681c3094418680e10aba01541ec40e184a20c3401a8803226a201412a80e103d609840d686411f4a1f2c3ad806314a20a6c5298a6709960b9a130c251061a016a070c251061a00d440287d10162038472c805514f503861288035100a1f941b7826114f629a40708a4e84c30c3402d919904bb29ac01a8803226a018c53f8a69173629c212ac251061a00d44019135100a1d6c8eb87d101621f1c2b58619055a29ec02d8a6914d60f2c53f425184a2002c12e825504c2018c058855d1e82005c01280350d26))) (q (ReplayFast.packedGroup 6 0x34400988b3032e012433a8927004a4f240ed85ef08da21b42888cb7108a2d341c185a119ae2612024c1a7006a046c594800180025202011c023034e004c0da80350322046ca408b29034d00e62cd80528047004c19d8661036a1a1c9d486750cee34ac4939235235e44ec0e880252792147472081cf08da00e2009c033067619840da8687106e008c22092e11a56010405c80130716373c3df829301ca06e403e805b05be19d449381d1004a390423680390706011c05985a70b422892009d2e10042009c14880128083198441b833b00bd008e3308d2b06761a1c4eb80230a3201ac072804100fa338c20240418c0e00cc0718d2b036a009c2f08041032605e401a800f034e06440d880d50e8601e2020c1b50066198469580e3004e275c41b80230a320cec6e78607039212240a686ad09ee0e2c07a8687097e07440e382db053239041b7804100ae012407980f7008d015e4c1891301ee2c5c5fc859b17ed01260da8027055a1d543d1804901ea2b0c9f09067141501260da82ad0ea61f547218212808329d454580571366287c1948a1a804700cc330883713ae0e2c07180271a5606d49f9802305760122011c1f70cee01040c88022809300cc19d8661106e275c9f9833d1b9e038c0138e4103ee0c3c9ad838b11a234ac45f81b501ea1a1c02d82b502ce012433a81bd0912057c75f815303ae07fc4bf818307d20e1c063839083af29d45458b210ff906f60da81c9071a12fa0c1c8d101ea25fc2cf9129037a161458b40498066009c0fb93f3061e06d49ad8179001e01040ff804880b707dc33b89e905f200d40c88053042e016a071c9d70526198441b8cdb075a22ca019c03303ae181c2fd88b306720eb40da8183006503461be838a80670784958833b0cc20cd40718d2b280a200406880e5006609b420241e18cc20cd4695833b054208ac9fd82db1c76486a0e4c3df02d72044012410782d61e4408381c883af0a9c184933282e33d0c7a28f3702e23d220e9c1f7004a1c94728937b008e0d720e4d1a301fd071e6e685b50cba008434381f5108e0f720e2c83f06b907060f58a2f0ea61d343f1929305360b920dec0f5045e2a620dac9d7057e06d4330833b1b1e552c28780d0836b4b3400f86612a96083a024d129009106c607a80898d7a24a42cd8088835700340d34001800208da0d3c00115e9012e000804a834700044cc402d800200b2020c0010081065600094368327000457d4191800223da0bec001188505ee0008d7882f3000464241658002397a0adc001191104a60008d04824300043a8411b800234d208bc00111d5044e000894c8223000448e410b80023092078c001149503b60008aec81c3000453240d580022fc2069c0011835033e0008be48163000448340ad8002311a055c001154d02860008a928113000459c408780022c0a03cc001173d016e0008b1280ab000453e405380022c9a024c001169101160008ad68087000456440378b32009201ac00115fd004e0908097000a07c40f984e91c2e19849f9891723120b2a007c001004e2f82004c44100c50006004800f0aa21d040078001000a003c00680010522011401285a90012003c21181c90cc6082a007c0090cc605ec0298000800f0c2402a40018002001c53b80b10012001c022855102fa003474f88050f3a00d400783cf22ae0cc41b7802501ea010c01b81931bba117403184330025010e0048035079e154400691570cc612f4012835915f100de0038009006a0f3c0128b9d07462e5201ac007001a29d48e180250012154473980b102fa3a7c40191351b8216e401a800b00c629fc1aa81ab129e178408b8d83181e4c2c9e540358162001c004817d001a3a7c401913514ea29fc004951107ee018c2a8894f0bc2045ca909286800f01140038035006e078c000937702ca0aca01bc0070002297a01ac0070002297c00381f7002e00d440291d70cc616dc2cb8001008a078ca8490bb006e2f8c16f4037802e009463e83a318c9001e003804503c600240be8035100a475c156861b001a00dc08d855106d6124403181911f8100de006800902fa001c02281e3006a20148eb82b3021a1544331800b2386018c012803707262f7423a4037808a078c01a880510161ccc3ce80b1006e2b2c6ee83b7043d00de02281e301ea0bd401a880523ae0ab430d80090922021c5674007800e02240048551001a00d411c880523ae1ecc01b9157072654448cc85c504960f840318f5d09a900de0038089006a20348e18025001a299c52e8a57104a2962003c00d016200242a885b90e8200940be8e9f100a200c3d99135000e0e4c8cc824e800f03d474f880f0eea00242dc800114ce29845298a5d0252001c0d1823f0bbe0c5418b82d88013012400480ab0141002601b805b00f200d440291d70092002470b8195021a07741598a7e806f010c01b8291015900de021829100c600d440291d7009202ac004805b1c2e065408681dd056600dca548a7a815b01240218009054249241838871064a3c54a55946505b618ac085915680f30a4402140498086002401a880523ae02ac07a8045009201e40f1822705660a448e18025039206d203cc04900860a4401a880523ae02ac07a80b10c82298c34080ad00f206f43e540ad80b6010c1488035100644d4055800b0226018a03cc64103a6) (q (ReplayFast.packedGroup 6 0x4b2408a81a2808300340d38001007f021c33f800b004600140b880a103d6072a011c0ab0086008c076805500020014043867f0c3a011401f80868047008c005836f282a001400681a7008201e4029806f08121a5404a874b26a101060068191034e002c0948001000a387c33f861102f633dc06740238002039c0ad805500160014050808706260832002c005034e17740708005034e176401a868902420552002c00d039a073c01180350bb601540708045000a010c000843501da028404380ab0cb217b40208826839f008c01a85db052203820e6c023006a176c0e5c0e701c1008e1648022835b07dc41f81ac8393391c07b8f4c826704cc0728baa82b3056406a81111ef105660ac8f7e838f044c0728f74838b49540c941c180be10020bdc0010cfe05ea0dec18910c906ee78d80d52065050e82e90f9028605047bc928b212106e60f4821e836f3e442688f98836343cc0798f78830733e43a64093812601da0b4c09712f104ce0c190f6820306c40db810102d206c400684a903ee04cc9e48351035904ce0aa8101836206dc006805b0d0e06c408092ff00fe04cc2a14101825208749bb91cd0d92030c08041b7887a04a20d8c19b002e00340d8801703360a4400693c9032207dc395817683630a449e4819103ee06b67ab80e5216906ae7d18e751e7d065e0cb90a301aa3d320cbc0e502223d4a09cd05d027242420c1d0fb09a241da0bcc1110ec105c6321850c82cf069c0f4805482cb025c4b5415f801211c20acc0e521f9053633f88150f62222c32b819280df19fc341806f0159048e7698192823f0ebc1d34025873e009208dc39d0049045e1d0802482270ec4012411187760092083c429004903de1dc802481e70edc01240e5877a0092071c3c1004903761e4802481ab0f0c01240d1877e0092036c06d0049031e2d080248187169c01240c1878e0092059c3b5004902c6253802481530ecc01240a7879a009204fc49b0049025e2498024811b1324292408989924832031c4e700c501de275806280d70fbc031405f87ee018a02dc68b00c5016632c8a0c80af030c12d404fa6720e62013c48b004d012678580768083191c1ea403f89e606ea01cc00105dd00c61eb804e804f13cc66e4023832a064a009c3a30049002e0c9800b002e0652005c0f1002606ac0118035001607940708165024206b2011c16507ee13946dc400b8046059400981ad0016028409080e10446112c05540238026059415f80868027008c08d80f50726466401a844122c60434009869300160284091819307c223843f391a725920152011c11b0016069c07a811b0d2602840788055002e00942d381e919ae142476d803480270004043400f804a07dca8e81c4800300040098027001e008c34885b68047004c3438155001e0004013830d0b6e501415083350026003c0118001004e0cec3308687006219cc7c580a712c601f2007c001004e004c2da8193034e003c9c89065061e0384055825901e1003e0098001004e16d40c881a7004600d433085950d0e17840aa87cf0442003c1868335280a486c400800b020d003e01180130b6a00d42ca8001004e069c0c885e10f9e1a1c0aa8193001e491c3ec8757060e05f4019ca2f014100c601281f70062394441f8224806307dc41f8af88047000473f83e503950006000868702aa19846ca92cd0bea0ea412b84211c0d000633080230062000441b8013000a069c4eb80130b2a01041d4809f0bc210245bc8404800306d401880230236004c00281a70b2a0002018c0e70046004c2da8025000a16540188985130625fc66b8a250746282a018c0130b6a009495380130b6a00940da8005006200cc00985b5004a06d414881b315024f240d0824c8067165414d80330746336464b8a3e80670a6c66c8c97148d00c62ca8a7515160a6c01883a31a4e325c5b6403196f6335c11a4023802600d42da892c802734ac00980630066008c0108027012e0a44a388193006a0a4c9f9854f061e336c08880b1022e044c1a1843b0cb6237c3b640239a56004c0318033067619840da8023006200e49d486750cee07dc24492b3052e48d4074803f00922b0c02b805b022a016468f8a8a80b726144bf86e91369016695580c70536312a02bcc7f144e4eac6ae404981ea1a0c02489a900ae2c444bf8b7d168e1774060405781ea1a0c02c8057174a313407c89d480af0a6c51787530faa015c5e092ab1371015e2ee906300ae28aa02cca8b1ac622b45ea404981ea01240f4805915162b0414d81c1056226ca02cc5d90d06015c8b9898480af1a0c0608a99071e51d2024c5d901ea1a0c4bf80490536070458492ab161d012654580c1165500fe3308d2b036a4ea446880f50026018c341833b0d0e29d41c881cd230653340ff830f22522c5a01eca9901f22e4a01cc031036a008c07a8d2b0026018c3418033032600d40d3800f0322022401c9480806306d46958013009251c46958013006202a49be403180660a4c330947113ae336c009802306761a1c0e688b300620a8c14c8245032e19d40da84bf075e34ac01f8291036e1a740e3803d1a5600cc12f81fb00b20f7201ec05710da25fc10e817120023ffc1808ffd01ba00f44aa4057823e144465b884502b22d32011cd2b002651c4011808d26f9008e6958023006619840da94710522) (ReplayFast.packedGroup 6 0x21e2b18086803f00148198145006a00ec8188149003e2b4c2cd8d36829302840a58a9b029240140d080011a5d052e0008a10829302840df41458282034406b8001028900ee0a080d101ae000401d8145949a032c050800515362d6c4bf8f2529c646b407a8b6d091202bc771403b800a034401080012066050470281450076122425d80f5158234bc69380cb03d2021c040403b800a40cc01084f7028240bc29f803b0b362b4a0a2c0a10a4e06cc05087712009050600291d901a1036669b84fb1a4d034600280d120660bc406c80e31ca23c6a06cc00501a240cc17880a9205903462ca81bb01a202cc817920b2059015602a81410009018600285950902030a02ac005157a015456080cb01ae538c51e81e90186262c04f806d01b21e1403082088283008456140558142149c0a080550142149c07a8a991c8a14ea0a0c0050cbe12244c591ad01d5032e53780050142032c06b89830946149c07a81410ce6051454d8ef512d505164c184a31dc61f343ba945a828702841fe41418142260c2518527021206840d9909e8273028454d4129814206ca065ca75000a197ca488a6f0196260c0588a3500da4f2406cc00501b2035a084c0a114d503667cd86731f2d035e00280d701b1041603180770842014207fc00501420a94017865f04560b5ca8094f681fb2c745b781eb1615036606c90f901c602a47bc951d21e5036607f80fd204603640ce40ff800a028425b81b3000a028425b80d921223d2c009884481fb3b2407f80fd26d6055a07ec84701fa1c9207fd36b02b103f6002866d0ae603f206cc005027203fc094810902861c2c05080d90366424207fc0a1000a0364848818b02523de49898137204604140a490f901fe12dc0d940ff800a197c76482a501fe04e409493c7036215cc73140d9827204a47bc814b028a331c87c902301b2055a09cc0d7000904a60949091027243e40a0814720ba31ec8114139800a053409484b902a204e408e902282a30014050814d09720544094909118f6408c0b081a105050536094814c82a300140948039097605369b5914f00fe408c00d80b9026e04e2094c0051d924bfc08c84bb00710466050800522a21e9c421818d133d00e67748004805b00e400b80a1149a005401681b30e1a04ac0cb806b800a165409489f480730014010815502be0434004894308de016c0bf811901f601dc035805f024200e4136814d02a1055600280a1096e06cc38684b9149a02740fb907d0ce6420c0618af682a300142ca836f130626f484c802114510536086814d002e00145268aef0256453c03681a1004202840028bfd149a2eb40f181f719663d7c7ab80c30ce63d8a0a6ca4d002e04ac03681510e0a1c248eb8773029a0d1c0508c4f17f905365d392c917410136204804d043104c60588f84825704ac5088097144504ae04f80eb1a5d0056a8e936b002904a60368e46824711ec090c35b030a1512080c0a10bfe063c04640efaaaa4122050c00505ba001405091cd01de040413240ef814204740778121019f033c81140ef81de0012090d51d2042044c811410ba1663d5c06e90b481e301ec23140ed8cae196456940958356044404a40e185fa25fc029821081a7030c9a540cf81ca3c4a065c005146a030c0108a76814300148e684b90196033ca8e8673014218ba067c291000a032c8e684b92a3a00840d640cb800a47340658591000a473425c80cb0ce6055a065d3a9000902b608880e502263e3a055c0f31f3502860bc86ee812b06dc79d409383d20fe2047c1a1011704540e18410810f1584a00407981fa53e2037ca1d05e628b2029c05329f6288a029c50500a501964b2815680ab2a64045898a80a713ec504404ba19203dc86240458b6a0012021d11d01c63e6201ac021000900ce0028021000a18b433a802d0066001400e80090c6e18cc31691cd036619e42958769057a273423a836f0069010627d8ad8806b00148e681b300020bf42ca8035159e03ac3b881c901ca427a01ac09f006a2a2c53a8a4315ce0c0c574403589f24e9485281451f3900ce1548218805b001425b802d02c61512016c0050042001425b819b23be18cc404869f03fa39bc3734023811e024a006c817025613dc282815304a900160c98195002e0012005c0cb239d001608e8129001603d400284c10262382c02180650089002e00680230522002c0fb8191020204746fa8176801700b4005804103ba505400080050066008c02085750472008a016c04100460a4413e80f48017002c0118291005a042c1838001015a0104a0a800503ee003453a84b31ab100b6020941500460a440008005032600d4025802c806b064c01a8001015a19fc02081dd000a069c2cb8eac8097034c0118291000202b4a0a8005001a54442a88a75029a017a01ac0230522010401a82c903ed00d60c9802305220004a0a8005005b00d40be802d1f79010602a80f100460a4402081e301c10106011829101e239e402080f5282a000400287bd0f961fb48d388270fc6012c070808727020c1c14c8239038a00d2025c0f5000a24a4050404181e200340b3802302020474806403382b61a543ab8032807f0a7c0b640238096010c0118005007e01bc005810b086a46c4244800d034e3014091403f801a069ca0a8001000a01043ab803f0d0a002c34a40418082)))) (q (q (ReplayFast.packedGroup 6 0x31c5248105008a02dc01a8a7b03ee0344036810b1352078c5ed410b8b1e3d52082c0450b2a0412081c06d0076343c5ed80b1022a078c809936b1ebd03460688103144d041601a8a7b020a289c500807b25de01ca082c06d279229ec08e92ed0a15040e12c89b882033bd402280350bc6292453d8595020203440aa806d03d20c12080ca7b01ff00d4a20924e815f068425180af207d03a6036813081c31a4c2298451091a0aba06bc5e102f1035607686a0801f0c7c00740cf8582003a063c2bb001d031615b800e81770584007403b8076003a056c2bd001d02ae02e80a182b605b202ec05d283a00d4007928b02d60584235805d0142016c03b805f03f102860008082812b06bc0f08042810704a408081ae80ff0f7400d4003800601f608880e51e41019608880d51f31018e04a81f501aa448a030c00503dd00c6007806300c200c412381cf006a05fc0328a3d0162291451a883f00f62cfc1434065801e091c01a81f7039e018c0bf806100620474036883f27923c3a031c031023a03d4094803500ca091c0e8883f00c5019612381f7107e3ff2030c031023a25fc4c181e300c203d401a80638252091c0fb8df31ffa06cc2ee8e1e80c306c4007898b12fe260c01881cf006a078c15987530faa264c030807b269500e601a814a806302844b980350062087412393770952166c83187d90eea1cd465e4031843a000401a895f26ee19fc2cd8259103612bc2a483171d7a1c6c6d6401b801e086401d80ad01550046007821900760f72007c0010072003c0b3801b02ae0044007803902ce006c01a8725019d004600781cb043a00c4007803902ce006c01a81cb0022063c0fe81368023003c01c8167003600d40e5828b12e60044032822a8023003c0e280d70c0a00e40b3801b038e0044007803902ce006c01a81cb17a60312018c10d001e00e40b3801b006a072c0e2803112e61814145815712ca2f4c1158204806300c471382c3032100c601a81f7001e00e40b3801b038a4dec02381d3021500be0ca8ace803b140c2838b6c801f056c0dd801b007212fc0ad8031001e007401782a32642055c233807c801f006c041855d02ae0a2c007401d807212fc01880d70036020c2ae815b0456018c0fd807f05ae0a8400e81c680ff08ac03181d9007212fc018801b010615740ad8e3b00fe040c0ea80ff228606b203fce3b263209540ab89190265018e01c84bf00360e540ab401d8072020c2ae872503b2004400d815b03e64dec0df80e102e20614031401b82b601fc8a780bb0172007400d822b026e4c840a482d0806318cc36480e900620712041c03502b606ec04180c70026282a063c083018e03660098138818f00e425f815b018e0bf4005805b001201f47888171020a0bdc71d81a8818f00e425f8083091204640098b6f1a4e0364063806d0342005409481d68233046484a81a10026349a08ccecf02323df4036801316dd020e01c8ad31872356c0418d71144a3fa40d084ff081a343463e81590d1a2e0403681ff0232050c7be41ffa12a3d1c690807e83fb398c0ab41f581ca02520a4c2a1029107ce16b82d105420c420f8c1f301ee07c20f9cf8301c644320f8c0e51f0907ae0f5910d0226442a0f5c0f701524422015c02f00560074375823b0ba5012e01a81f70002014c023804a800b165407280048087010c0f2c0e501ee3e720f0c4f91851048607190c2815702ac0f0401f803e000c0f2812126d60862090c00306de035c00f81cf024207940b1859526d61d8403c803503d6151c8ef835303de06cc0d3818703a107be7a680e3213d07ae00f80d7039e000c9b5876100ba14aa0f2c1210006007c06b936b007602ac9b081e08243000c0f28120815702cc05541e5804204720f0cf8901aa4452090c01f00064dac3b0812080f310742b98078834b15e40d241dd823a000a0e4c0d7218e00ec86140a181420a0a002c1c9000900f6050803c83b7249400241d79c8e00120e8c0a10a2104b6050812c839f028479241cd814221120e5c861000907169e38004837f267c00241bba69200120dbc0a10d4906ce0508b4c8363538c00241af9a3a00120d5c0a107d5069e050886c83470284290419d922200120cdc0a10e1906560508770832712040024191814246ba0c7c0a1246906360509408830b028497e417fa92200120becea7000905ee9e1800482f3471400241779a0e00120b8c0a123a105b68d6800482cf12ec00241638cea00120b0c66f0009056e32f800482b312e40024155814232c20a8c0a1154505360508a9882970284550414981420cfa0a2c0a1035d05060508986825f02844f040d18142278a065c0a1168d020e0508cae80ab02845a1403b8ce60012010c4b70009007e00280030cbe3a9c08e4003800a03442da8005206603440978001000602840d9870d2009000e0508005003e050406880d700aa10d4010803b01ea3c948d6848908be1e943ce87570f8a14d428a80830612125405080050282008401d801f01ea034406b8f25235a122402a843508be1e743e2853501060a4c3d287570a2a275c15e8ccf003e248c001408383ee2c84808403b800a028406880d71e4a120200fc00501420504068801f0196035c792848101ea015434e9033006a00ec81889d71c0a002c6908297235a248c041848900a24e7404090290886) (q (ReplayFast.packedGroup 6 0x3405e80b9000202ec002868d02be11c42a2808d0c6e029400c400d800a0a8405d800d0d3e005465381450356062c2424015801a0434005803b0b2a001400a801b00c20dbc235803503a2069c0d981770a8e061a00ac03b036d0036005803b000a057c00f8015031238ec247800d00331da400c4015800a0a8400f833327360054066812d0121007e01d8471088a057c000800b000a04dc0a287690a8a0bf400cc0e700950056005803b005202d405f8137003205143b4883c801f018404a802e801306d401d80b9017a14fc046800908de01742a2400d807611c4222815f091e06f42a0400b807602da002c001002e002c0ad800f00120054016802b15162bbc0028163003611b400684f700820164504801f025d010671d8199289e01da00fc817151500360ad8163002a006c236802b14ea095471d8059141200340974005801600b40158aef14ea2a2c00780150012016c0ad803b02be11bc08681a5003e001406f802302e24c740f88313063204e4097805500da027c0878f3103be079c08d8117024d008e004803b1286008c0af402d801e00b401d803302bd00b60ad819d0251003e041800b005638d4015801305fa4284007802d213600ec03880dd016e3d3a007c02b00260bf4850951d001e3d4401d80a72149003ea8e800b00562bbc545815b02c611b402081e100a604e45b68313001e030c01a8d268083547417e8065224603947d14013805e004c0e6402d805a448c0599112805b044408991188017149c02f800b007600b417e8043008201440e881a7008e00d40d980c303d2446486680dd0f0a3e8a020c52703c20102028d0a1214e030484d404789de149c017819b02ca001c0e6404380165474236805f005a010c01d84890a4e0bf42778197005e066c32c84f900c6054c71d8089299e49cc0b487a900b205cc13a8419020e057403e40438a4e0bf401d848907c2010ca8e8197005e066c27c843b1dfa01940728206808700ec7ca807e805b002c01d804304aa38ec00a805f00fe11b402c8985005a065c2938047005d010e004800b0076149c0218527002a002c01d805f032e00bc0cd807f08da1084291819900b22614023ce950281010e491831c8047507412a400b816e149c00580eb012e270409589850272008c0af810d005e4dd2011c52701d60bf40298042801702dc0ad816300be008c033805f001602dc0ad81630012057c086801f000a14c40218421008e01da011c0b702c6149c526897f0046057c086801f03460012011c52705fa008a005c0b70ec6149c00582fd00d62934011c4fb0085002e05b815b02c6149c004802302be11bc4a1810d003e001429881e500a2002c18e931d06ca245c124406b816e056c0b180678a4e0bf404a8043027213ec02981a100d5017e293812880b3065c77681111225011e07d816e80674dac02e801a805700842a240079dea1654003802b01ae00d401981f700b225fc4c1804700be042c10080130152086c39884591415017e0fb803b014e048202cc0d70056038c77a8007018a00ac06b8035013e01642f081f700663bcc085405980ce03f2015cef5008a001c77a803b005600d4019804703ee3d7c2ca80e5039100ae0038ef5005600cc01a81f7007601b47af801300cd00ae2f08ef5018a00cc003803b00be016400980cb0b1e0c3c0158f6a80b3017c77a80c500661a2405d803b0136016406380ad0b1e03cc82b90e3027e04ec03a80792039026e06280071dea0c3c01d85e100260394227802b80564b0404d85d5243618dc2f480311615017e02f80131661017e0038ef50d3a0b8402f831301b1032e7c2858f018e3daa02fc033031a016601d81f0800f178477a80c5000e032c0198059008a00ec32b80cf00da03442c78f6b018e017c7c240d182720c4c09c80eb006a03a406d9513033e03442a28a7481b70b843b7876d23ae44d406d851481d304e401a81472a261db489a91c109ee0b3409c80d1a49e07a4568407980ba01e2067cef5019628fa02fc3130271001e77a80450026001a019c0452791001e003803501ce3192003c5e11dea031402c804500761654067923b1d762fa4003805f18ba02dc019405f80f6017a067c5e11dea033c06240078a92001c5988be900be061c62e810d08e1033e31b8059008a00ec00380cf01ce2fa2003c36f00f611bc0038c5c819f00ec2ca805f019e11c4073810d00e62cc2067c0450b2a2d6c03684590e6206e202fc11500e6001c598405980b2039c4c24059808a260c4bf80350076033c2e985d50c6e151c02c8a0b06060dbc03d846f13ed01664c983e10536191c155805900bd033e0658221130600d409c82670e1d032e0228012818b3bd402285e3149200d406585e3018a3bd42ca80cf00da07dc53d803b17b6040c0f180b71a66027c7af40cf80da29ec1768a628197178c4cb40c58bc6265c2f18a49006a032c77a80d12792178c53d803b00da03a47c280c52582033c09e8deb12ce3d640f4815501fe31fa065c0d12792178c53d80cb00da03dc10080c52582004c6f5803500da3bd42ca85e302020c4c1a481e902a904062f18c668197032c0738a9e81ef3bd401d858f1ed603dc7b440e980da00ec080810501d22b1a082c03b2a3a07aa080c0b70b1e3d9a068cef50bc6040402280d101ce004c63340d19dea00ec2f085e3061e) (ReplayFast.packedGroup 5 0x56c0b18595000a03d40038ac500f600544b9811d025207342319007016225fa001c005000600ec0268e63000600ec2a292ff06b6001c56981370245000e0028007279225cc08e800280130544003c007001200e2003c005006a000400a800b00124ddc57b800701ce2a3418981832591002e004803514be00140184009800a002451e80050012053400580070cae00540f491bf001a00140738a84801b0024006400b801200040094009802a002c00093ef000a001c32b80150016045400481e90282003c8df80e70131002e00a8009002e00040f484570036166c0f488310a921a3c039800b05660dd41bc874d0eaa1e8c00c8a11086a117c24480a08033209c32b80070d42006400e8435246d0066323829f08721b1a00bc0150012006c0ad80010032005a00dc1e90269005e00b859b03d220c42a4801b186e1f1c1b7837506f24d7415987550f4645ac44a845f087200740e08d3c803b209c3ee80070d42164c20d8203042a047a00dc7d70fb21e8c3ab94a0802f166c2a4807b030d0026002801512fe056c08a801900121a4c07a81b1006e01ec9f587d70f46005c30d8460803312240b680b0801300544bf811502b60004526801902da12240048087000a25fc08a81dd008a05b42448001149a064c00386570a92070c00487dd104e164c06a86a3081e007400d836f0ace01fca5989c92029006e138830f0402070c38281152802527c7828299253e0b6c11e8125029d006608a80070cae152401b807b0162419c3d0879b0faa1f7c89a856d0b2607b4012949f007e1a8a00bc07b08c20384a4f4015946a005401a8a76802b005c00280150186260c0368019003e2e4c60b801b20c5007e00c8015130601b403d8a4f0186034c00dd0350145006653c80070cae042400c8313270d00660738a68802b001400c867f002a04240d8898301ea29d401e80f9173a2e54003882a803300142ae801503ee0114000809d174231042ee81b10a92166c07a8e8d1d450056022801502ce24d200ac983000a29d407a80450c8604240d0815b002e19fc076801914f61764042801515a62fa400383090302012200cc0ed14ea0014537804500ae04240d0817905261784027900910562fa200bc00114fd0056321817480270014565400f800a00c439b400d800a00c452b400b818603c2004c0810c26185497b4005801200140ed4009802e4f2400480050016004c0cb400b800a05641ef40098012002c23780ab08e1002e010812880130024002817b00fd0026002862d02c605649e44005817605f401d8001000a00cc041815e800b0034000800500123484011803b0016003a002c03b0016))) (q (ReplayFast.packedGroup 3 0x3b403789eb0091002e00580110011004e005800d0a4e001400a80090026128c0474013806a264a008c00d0a4e00142518010801b001c006400b80d2004c0038017000a002c569800d0032006e01a8d5b001a001400a809316f5006627f8015015e0022005c003002e002c05040138026000a00bc00700022bf2009c167000601141ef40118342022c00a400f801e0322005c0070006059c0058ad3143a035c001802706de0042001c0350005001600280f4801f00144af400d800a2b12005c00513fd000e0038af1000a001c562807b0006002c244803b0252001407a8007158a00544b9811d039a0fec043900a8017) (q (ReplayFast.packedGroup 1 0x2c65d800f14210016001815b000a12240b64005800a001c29381cc800b004c0058cbb00120054003815b0d3a19fc293800501de34644c289b70612) (ReplayFast.packedGroup 0 0xe000c0d8800115a6006c50e400180260004002800d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38370 : (runProg 6 (evenMask 217) (s38370,get4 s38370 0) p38370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h35 h64 h76 h78 h84 h88 h90 h91 h102 h104 h107 h110 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u99 := (R u35 Z1765 35)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s38370 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7070,(R u1 Z4 1)⟩,⟨Z917,(R Z4864 u76 76),Z917,Z917⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R Z5354 u90 90) u107 107),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨Z2866,Z6148,Z2866,Z2866⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4099 u14 14) u78 78),Z7408,(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z4966 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u35 Z2206 35),(R Z5577 u115 115),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6382 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4406,(R Z7763 u28 28),(R u65 Z424 65)⟩,⟨Z1497,(R (R Z5053 u14 14) u78 78),Z1497,Z1497⟩,⟨Z2409,Z5764,Z2409,Z2409⟩,⟨Z3428,Z6716,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4734 u14 14) u76 76) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,(R (R Z5178 u84 84) u115 115),Z1741,Z1741⟩,⟨(R Z2612 u118 118),Z5956,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3642,(R Z6847 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7129 u28 28),(R u65 Z24 65)⟩,⟨Z1023,(R Z4887 u76 76),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R Z5384 u90 90) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2950 121),(R Z6194 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4154 u84 84) u107 107),(R Z7480 u104 104),(R u102 Z292 102)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4985 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2254,(R (R Z5620 u107 107) u115 115),Z2254,Z2254⟩,⟨(R Z3232 u64 64),Z6420,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4474,(R Z7845 u104 104),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1578 u27 27),(R (R Z5081 u84 84) u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2451,(R Z5792 u107 107),Z2451,Z2451⟩,⟨Z3491,Z6746,Z3491,Z3491⟩⟩,⟨⟨Z777,(R (R Z4754 u76 76) u84 84),Z777,Z777⟩,⟨(R u35 Z1770 35),(R Z5207 u90 90),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2676,Z5994,Z2676,Z2676⟩,⟨Z3712,Z6880,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3986 u76 76) u90 90),(R Z7197 u104 104),(R u1 Z40 1)⟩,⟨Z1073,(R (R (R Z4913 u14 14) u78 78) u84 84),Z1073,Z1073⟩,⟨(R u121 Z2115 121),(R (R Z5411 u90 90) u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6264,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4226,Z7542,(R u71 Z325 71)⟩,⟨(R u91 Z1375 91),(R (R Z5014 u14 14) u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5671,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3322,Z6492,Z3322,Z3322⟩⟩,⟨⟨Z553,Z4586,Z553,Z553⟩,⟨Z1606,(R Z5119 u84 84),Z1606,Z1606⟩,⟨(R (R Z2503 u110 110) u128 128),Z5817,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3525,Z6779,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4787 u76 76) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u35 Z1827 35),Z5273,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2740,Z6040,Z2740,Z2740⟩,⟨Z3756,Z6900,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7254 u28 28),Z87⟩,⟨(R u88 Z1114 88),(R (R (R Z4932 u14 14) u78 78) u115 115),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2160,(R Z5551 u107 107),Z2160,Z2160⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6330 u104 104),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4290 u90 90),(R Z7596 u28 28),(R u71 Z361 71)⟩,⟨Z1447,(R (R Z5032 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2334,Z5696,Z2334,Z2334⟩,⟨Z3373,Z6600,Z3373,Z3373⟩⟩,⟨⟨Z625,Z4650,Z625,Z625⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5151 u84 84),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2572,Z5842,Z2572,Z2572⟩,⟨Z3608,Z6803,Z3608,Z3608⟩⟩,⟨⟨Z873,(R Z4831 u76 76),Z873,Z873⟩,⟨Z1871,Z5308,Z1871,Z1871⟩,⟨Z2825,Z6092,Z2825,Z2825⟩,⟨Z3799,(R (R Z6996 u28 28) u104 104),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,Z7079,(R u1 Z12 1)⟩,⟨(R (R Z941 u3 3) u27 27),(R (R Z4869 u76 76) u107 107),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R Z5358 u90 90) u115 115),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2938 57),Z6154,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4107 u14 14) u78 78),Z7419,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z4971 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z5586,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6392,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4419,(R Z7771 u104 104),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R Z5063 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2425,Z5772,Z2425,Z2425⟩,⟨Z3437,Z6729,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4739 u14 14) u76 76) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1749 102),(R (R Z5185 u84 84) u115 115),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u35 Z2625 35),Z5960,(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3649,(R Z6858 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R Z7140 u104 104),(R u65 Z28 65)⟩,⟨Z1046,(R Z4893 u76 76),Z1046,Z1046⟩,⟨Z2048,(R Z5390 u90 90),Z2048,Z2048⟩,⟨(R u121 Z2954 121),Z6212,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4162 u84 84),(R Z7491 u28 28),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),(R (R Z4990 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,Z5628,Z2258,Z2258⟩,⟨Z3255,Z6442,Z3255,Z3255⟩⟩,⟨⟨Z500,Z4490,Z500,Z500⟩,⟨(R u91 Z1585 91),(R (R Z5087 u84 84) u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2455,(R (R Z5797 u107 107) u115 115),Z2455,Z2455⟩,⟨Z3503,(R Z6754 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z783,(R (R Z4768 u76 76) u90 90),Z783,Z783⟩,⟨(R u35 (R Z1788 u3 3) 35),Z5241,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2686,Z6014,Z2686,Z2686⟩,⟨Z3719,Z6886,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4010 u76 76),Z7201,(R u1 Z44 1)⟩,⟨Z1082,(R (R (R Z4917 u14 14) u78 78) u84 84),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z5513,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6284,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4259 u90 90),Z7561,(R u71 Z329 71)⟩,⟨(R u91 Z1384 91),(R (R Z5019 u14 14) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2295,(R (R Z5675 u107 107) u115 115),Z2295,Z2295⟩,⟨Z3328,(R (R Z6552 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z561,(R Z4599 u107 107),Z561,Z561⟩,⟨(R u88 Z1634 88),(R Z5125 u84 84),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u57 Z2509 57),Z5822,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z6784,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4795 u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R Z5284 u107 107),Z1831,Z1831⟩,⟨Z2757,Z6048,Z2757,Z2757⟩,⟨Z3762,Z6920,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4070 u14 14) u78 78),(R Z7285 u104 104),Z141⟩,⟨Z1129,(R (R (R Z4938 u14 14) u78 78) u90 90),Z1129,Z1129⟩,⟨Z2166,(R Z5558 u107 107),Z2166,Z2166⟩,⟨(R (R Z3094 u28 28) u64 64),Z6336,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4306 u90 90),Z7627,(R u88 (R u71 Z366 71) 88)⟩,⟨(R Z1471 u30 30),(R (R (R Z5037 u14 14) u78 78) u115 115),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2345 u110 110),Z5703,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3384,(R Z6656 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z646 u78 78),Z4659,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5156 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2581,Z5848,Z2581,Z2581⟩,⟨Z3612,(R Z6813 u104 104),Z3612,Z3612⟩⟩,⟨⟨Z879,(R Z4841 u76 76),Z879,Z879⟩,⟨(R Z1895 u38 38),(R (R Z5331 u90 90) u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2840,Z6104,Z2840,Z2840⟩,⟨Z3806,Z7038,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R Z7090 u104 104),(R u1 Z16 1)⟩,⟨Z973,(R (R Z4875 u76 76) u107 107),Z973,Z973⟩,⟨(R u7 Z1986 7),(R Z5374 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2942 57),Z6168,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4119 u14 14) u78 78),(R (R Z7448 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z4975 u14 14) u78 78),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2246,Z5594,Z2246,Z2246⟩,⟨(R u62 Z3182 62),Z6398,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z450,Z4438,(R Z7808 u104 104),Z450⟩,⟨Z1555,(R Z5069 u84 84),Z1555,Z1555⟩,⟨Z2431,Z5777,Z2431,Z2431⟩,⟨Z3445,Z6735,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4744 u14 14) u76 76) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,(R Z5196 u90 90),Z1754,Z1754⟩,⟨(R u35 Z2633 35),Z5972,(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3670,(R Z6869 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3903 u84 84),(R Z7164 u104 104),(R u65 Z32 65)⟩,⟨Z1054,(R Z4900 u76 76),Z1054,Z1054⟩,⟨(R Z2055 u56 56),(R Z5396 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2958 121),Z6228,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4182 u84 84),Z7506,(R u7 Z316 7)⟩,⟨(R Z1312 u28 28),(R (R Z4995 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2262,Z5639,Z2262,Z2262⟩,⟨(R Z3259 u128 128),Z6460,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),Z4510,(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R u91 Z1590 91),(R (R Z5106 u84 84) u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2463,(R (R Z5802 u107 107) u115 115),Z2463,Z2463⟩,⟨Z3509,Z6760,Z3509,Z3509⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4775 u76 76) u107 107),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u35 Z1819 35),(R Z5249 u107 107),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u120 Z2704 120),Z6022,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3733,(R Z6891 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4030 u76 76) u115 115),Z7212,(R u65 Z64 65)⟩,⟨(R Z1101 u30 30),(R (R Z4923 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2141,Z5522,Z2141,Z2141⟩,⟨(R u57 Z3019 57),Z6296,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4274 u90 90),Z7574,(R u71 Z333 71)⟩,⟨(R u91 Z1388 91),(R (R (R Z5023 u14 14) u78 78) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2310,(R Z5682 u115 115),Z2310,Z2310⟩,⟨Z3341,(R Z6562 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z572 u28 28),Z4624,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u88 Z1643 88),(R Z5132 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u121 Z2538 121),(R Z5828 u115 115),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3566,Z6790,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R Z4818 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1858,Z5291,Z1858,Z1858⟩,⟨(R Z2766 u118 118),Z6056,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3776,Z6947,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4082 u14 14) u78 78),Z7314,(R Z163 u3 3)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u110 110),Z5562,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3107,Z6348,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z392 1),Z4370,(R Z7673 u104 104),(R u1 Z392 1)⟩,⟨Z1478,(R (R (R Z5042 u14 14) u78 78) u115 115),Z1478,Z1478⟩,⟨(R u62 Z2354 62),(R Z5754 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,(R Z6680 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z651,Z4679,Z651,Z651⟩,⟨Z1714,(R (R (R Z5160 u84 84) u107 107) u115 115),Z1714,Z1714⟩,⟨Z2586,(R Z5856 u115 115),Z2586,Z2586⟩,⟨Z3616,Z6823,Z3616,Z3616⟩⟩,⟨⟨Z897,(R Z4845 u76 76),Z897,Z897⟩,⟨(R u102 Z1900 102),(R Z5338 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2850 u56 56),Z6114,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3823,Z7045,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7097 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4882 u76 76),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u7 Z1993 7),(R Z5378 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6176,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4138 u84 84),(R Z7463 u104 104),(R (R Z269 u14 14) u38 38)⟩,⟨Z1235,(R (R Z4981 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2250,Z5615,Z2250,Z2250⟩,⟨(R u126 Z3206 126),(R Z6410 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4454,Z7815,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1568,(R (R Z5076 u84 84) u90 90),Z1568,Z1568⟩,⟨Z2443,Z5788,Z2443,Z2443⟩,⟨Z3469,Z6742,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4749 u14 14) u76 76) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z5201 u90 90),Z1758,Z1758⟩,⟨Z2669,Z5982,Z2669,Z2669⟩,⟨Z3696,(R Z6875 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3974 u14 14) u76 76) u78 78),Z7188,(R u1 Z36 1)⟩,⟨Z1064,(R (R (R Z4908 u14 14) u78 78) u84 84),Z1064,Z1064⟩,⟨(R u57 Z2093 57),(R (R Z5403 u90 90) u115 115),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2962 121),Z6244,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4191 u90 90),(R Z7528 u28 28),(R u71 Z320 71)⟩,⟨(R u91 Z1370 91),(R (R Z5000 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2282,Z5666,Z2282,Z2282⟩,⟨Z3318,(R Z6474 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z547,Z4567,Z547,Z547⟩,⟨Z1595,(R Z5113 u84 84),Z1595,Z1595⟩,⟨(R Z2479 u64 64),(R (R Z5810 u107 107) u115 115),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3519,(R Z6769 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4780 u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u35 Z1823 35),Z5256,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2719,Z6030,Z2719,Z2719⟩,⟨Z3739,(R Z6896 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4050 u14 14) u78 78) u84 84),Z7224,(R u65 Z68 65)⟩,⟨(R u88 Z1105 88),(R (R (R Z4928 u14 14) u78 78) u107 107),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2151,Z5530,Z2151,Z2151⟩,⟨(R u57 Z3030 57),(R Z6312 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4282 u90 90),(R (R Z7592 u28 28) u104 104),(R u7 Z338 7)⟩,⟨(R u91 Z1392 91),(R (R (R Z5028 u14 14) u78 78) u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2319,(R Z5688 u115 115),Z2319,Z2319⟩,⟨Z3355,(R Z6584 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z618,Z4636,Z618,Z618⟩,⟨(R Z1655 u128 128),(R Z5137 u84 84),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2551 121),Z5837,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,Z6797,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),(R Z4826 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5297,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u62 Z2777 62),Z6080,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3783,Z6957,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4091 u14 14) u78 78),(R Z7390 u104 104),(R Z189 u76 76)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2196,Z5570,Z2196,Z2196⟩,⟨(R Z3120 u128 128),(R Z6363 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4391,(R (R Z7759 u28 28) u104 104),(R u65 Z415 65)⟩,⟨Z1487,(R (R (R Z5047 u14 14) u78 78) u115 115),Z1487,Z1487⟩,⟨Z2402,(R Z5759 u107 107),Z2402,Z2402⟩,⟨Z3422,Z6702,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R Z4707 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R Z5172 u84 84),Z1732,Z1732⟩,⟨Z2602,(R Z5868 u115 115),Z2602,Z2602⟩,⟨Z3632,(R (R Z6843 u28 28) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z913 u84 84),(R Z4860 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1911,(R (R Z5347 u90 90) u115 115),Z1911,Z1911⟩,⟨(R u120 Z2855 120),(R Z6132 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3833,Z7051,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R Z7072 u28 28),(R u1 Z5 1)⟩,⟨Z921,(R Z4866 u76 76),Z921,Z921⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5355 u90 90),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2877 u115 115),(R Z6149 u104 104),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z194,(R (R (R Z4102 u14 14) u78 78) u115 115),Z7409,Z194⟩,⟨(R u71 Z1171 71),(R (R Z4967 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u35 Z2207 35),(R Z5580 u115 115),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6384 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4407,(R Z7764 u28 28),(R u65 Z427 65)⟩,⟨Z1498,(R (R Z5056 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2411,Z5766,Z2411,Z2411⟩,⟨Z3430,Z6717,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1743 102),(R Z5179 u84 84),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u35 Z2619 35),Z5957,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3644,(R Z6851 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R (R Z7132 u28 28) u104 104),(R u65 Z25 65)⟩,⟨Z1032,(R Z4888 u76 76),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),(R Z6196 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4155 u84 84) u107 107),(R Z7481 u104 104),(R Z294 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4986 u14 14) u78 78) u115 115),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2255,(R Z5621 u107 107),Z2255,Z2255⟩,⟨(R Z3233 u64 64),Z6428,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4478 u107 107),(R Z7846 u104 104),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1579 u27 27),(R (R (R Z5083 u84 84) u90 90) u115 115),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2452 u107 107),(R Z5794 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3498,Z6747,Z3498,Z3498⟩⟩,⟨⟨Z778,(R (R Z4756 u76 76) u84 84),Z778,Z778⟩,⟨(R u35 Z1773 35),Z5227,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2680,Z5996,Z2680,Z2680⟩,⟨Z3713,Z6881,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3994 u76 76),Z7198,(R u1 Z41 1)⟩,⟨Z1074,(R (R (R Z4914 u14 14) u78 78) u84 84),Z1074,Z1074⟩,⟨(R u121 Z2117 121),(R Z5413 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6272,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4227,(R Z7557 u104 104),(R u71 Z326 71)⟩,⟨(R u91 Z1376 91),(R (R Z5015 u14 14) u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5672 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3325,(R Z6536 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z555,(R Z4590 u107 107),Z555,Z555⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5120 u84 84),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z5818 u115 115),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3527,Z6780,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4789 u76 76) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u35 Z1828 35),Z5275,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2741,Z6042,Z2741,Z2741⟩,⟨Z3757,Z6902,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7267 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 Z1116 88),(R (R Z4933 u14 14) u78 78),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2161,(R Z5552 u107 107),Z2161,Z2161⟩,⟨Z3071,(R Z6332 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z362 71),(R Z4291 u90 90),Z7608,(R u71 Z362 71)⟩,⟨Z1461,(R (R Z5034 u14 14) u78 78),Z1461,Z1461⟩,⟨Z2336,Z5697,Z2336,Z2336⟩,⟨Z3375,Z6616,Z3375,Z3375⟩⟩,⟨⟨Z638,Z4651,Z638,Z638⟩,⟨(R u35 (R u1 Z1675 1) 35),(R (R Z5152 u84 84) u115 115),(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,⟨Z2573,(R Z5843 u115 115),Z2573,Z2573⟩,⟨Z3609,Z6804,Z3609,Z3609⟩⟩,⟨⟨Z875,(R Z4834 u76 76),Z875,Z875⟩,⟨Z1888,Z5309,Z1888,Z1888⟩,⟨Z2836,Z6094,Z2836,Z2836⟩,⟨Z3801,(R Z6999 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,Z7080,(R u1 Z13 1)⟩,⟨(R (R Z942 u3 3) u27 27),(R (R Z4870 u76 76) u107 107),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1977,(R Z5361 u90 90),Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6155,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4114 u14 14) u78 78),Z7420,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R Z4972 u14 14) u78 78),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2243,Z5588,Z2243,Z2243⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6394,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z436,Z4422,Z7772,Z436⟩,⟨(R u126 Z1541 126),(R (R Z5064 u84 84) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2427,Z5773,Z2427,Z2427⟩,⟨Z3439,Z6731,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4741 u14 14) u76 76) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1750 102),(R (R Z5186 u84 84) u115 115),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u35 Z2629 35),Z5964,(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3651,Z6859,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,Z7143,(R u65 Z29 65)⟩,⟨Z1047,(R (R Z4894 u76 76) u115 115),Z1047,Z1047⟩,⟨(R Z2052 u38 38),(R Z5391 u90 90),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2955 121),(R Z6216 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4163 u84 84),(R Z7496 u104 104),(R u7 Z309 7)⟩,⟨Z1296,(R (R Z4992 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2259,Z5630,Z2259,Z2259⟩,⟨Z3256,Z6444,Z3256,Z3256⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z4494 u115 115),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u91 Z1586 91),(R Z5102 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2458,(R Z5798 u107 107),Z2458,Z2458⟩,⟨Z3505,Z6755,Z3505,Z3505⟩⟩,⟨⟨Z794,(R Z4770 u76 76),Z794,Z794⟩,⟨(R u35 (R Z1790 u3 3) 35),Z5243,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R Z2687 u56 56),Z6016,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3722,Z6887,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4014 u76 76) u107 107),Z7202,(R u1 Z45 1)⟩,⟨Z1095,(R (R (R Z4919 u14 14) u78 78) u84 84),Z1095,Z1095⟩,⟨(R Z2131 u107 107),Z5515,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6288,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4262 u90 90),Z7562,(R u71 Z330 71)⟩,⟨(R u91 Z1385 91),(R (R Z5020 u14 14) u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2299,(R Z5676 u107 107),Z2299,Z2299⟩,⟨Z3331,(R Z6554 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z564,(R Z4614 u107 107),Z564,Z564⟩,⟨(R u88 Z1637 88),(R Z5128 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u57 Z2512 57),Z5824,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,Z6785,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4797 u76 76) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z5285,Z1833,Z1833⟩,⟨Z2758,Z6050,Z2758,Z2758⟩,⟨Z3763,(R Z6922 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4071 u14 14) u78 78),Z7287,Z158⟩,⟨(R u7 Z1141 7),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z5559,Z2171,Z2171⟩,⟨(R (R Z3097 u28 28) u64 64),Z6340,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4308 u90 90),Z7628,(R u88 (R u71 Z368 71) 88)⟩,⟨(R Z1472 u30 30),(R (R Z5038 u14 14) u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2346 u110 110),Z5704,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3385,Z6664,Z3385,Z3385⟩⟩,⟨⟨(R Z647 u78 78),Z4666,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1703 65),(R (R Z5157 u84 84) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z5849,Z2582,Z2582⟩,⟨Z3613,Z6814,Z3613,Z3613⟩⟩,⟨⟨Z882,(R Z4842 u76 76),Z882,Z882⟩,⟨Z1897,(R Z5332 u90 90),Z1897,Z1897⟩,⟨Z2842,Z6108,Z2842,Z2842⟩,⟨Z3809,Z7040,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,Z7091,(R u1 Z17 1)⟩,⟨Z974,(R Z4876 u76 76),Z974,Z974⟩,⟨(R u7 Z1987 7),(R Z5375 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2943 57),Z6172,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4123 u84 84),(R Z7449 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z4977 u14 14) u78 78),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2247,Z5609,Z2247,Z2247⟩,⟨(R u62 Z3191 62),Z6400,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z454,Z4442,(R Z7809 u104 104),Z454⟩,⟨Z1557,(R Z5071 u84 84),Z1557,Z1557⟩,⟨Z2435,Z5778,Z2435,Z2435⟩,⟨Z3446,(R Z6738 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4745 u14 14) u76 76) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1755 102),(R Z5198 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2635,Z5974,Z2635,Z2635⟩,⟨Z3689,Z6870,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3923,(R Z7165 u104 104),(R u65 Z33 65)⟩,⟨Z1056,(R (R (R Z4904 u14 14) u78 78) u84 84),Z1056,Z1056⟩,⟨Z2083,(R Z5397 u90 90),Z2083,Z2083⟩,⟨(R u121 Z2959 121),Z6232,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4186 u84 84),(R Z7523 u28 28),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4996 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2264,Z5642,Z2264,Z2264⟩,⟨(R Z3260 u128 128),Z6464,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4511,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u91 Z1591 91),(R Z5107 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2472,(R Z5803 u107 107),Z2472,Z2472⟩,⟨Z3512,Z6761,Z3512,Z3512⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4777 u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u35 Z1820 35),Z5250,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2706,Z6023,Z2706,Z2706⟩,⟨Z3735,Z6892,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4035 u76 76),Z7213,(R u65 Z65 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4924 u14 14) u78 78),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2143,Z5524,Z2143,Z2143⟩,⟨(R u57 Z3020 57),Z6300,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,(R Z4275 u90 90),(R Z7588 u28 28),Z334⟩,⟨(R u91 Z1389 91),(R (R (R (R Z5024 u14 14) u78 78) u107 107) u115 115),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2313,Z5683,Z2313,Z2313⟩,⟨Z3351,(R Z6568 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z599,Z4627,Z599,Z599⟩,⟨Z1644,(R (R Z5133 u84 84) u115 115),Z1644,Z1644⟩,⟨(R u121 Z2541 121),(R Z5831 u115 115),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,Z6791,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4821 u76 76) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1859,Z5292,Z1859,Z1859⟩,⟨(R Z2767 u118 118),(R Z6062 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3778,(R Z6949 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z4083 u14 14) u78 78),(R Z7322 u28 28),(R Z164 u3 3)⟩,⟨(R u7 Z1148 7),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u110 110),Z5564,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3117,Z6352,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z398 1),Z4374,(R (R Z7743 u28 28) u104 104),(R u1 Z398 1)⟩,⟨Z1479,(R (R Z5043 u14 14) u78 78),Z1479,Z1479⟩,⟨(R u62 Z2360 62),(R Z5755 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3412,(R Z6682 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z705,Z4686,Z705,Z705⟩,⟨Z1715,(R (R Z5163 u84 84) u107 107),Z1715,Z1715⟩,⟨Z2589,Z5858,Z2589,Z2589⟩,⟨Z3618,Z6828,Z3618,Z3618⟩⟩,⟨⟨Z909,(R Z4847 u76 76),Z909,Z909⟩,⟨(R u102 Z1902 102),(R Z5340 u90 90),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2851,Z6115,Z2851,Z2851⟩,⟨Z3824,(R Z7048 u104 104),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R Z7102 u104 104),(R u65 Z21 65)⟩,⟨(R Z994 u28 28),(R Z4883 u76 76),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z5380 u90 90),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u57 Z2947 57),Z6180,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4142 u84 84),Z7465,(R Z270 u38 38)⟩,⟨(R u57 Z1242 57),(R (R (R Z4982 u14 14) u78 78) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2251,Z5616,Z2251,Z2251⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z6411 u28 28),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4462,(R Z7834 u104 104),(R (R Z488 u76 76) u78 78)⟩,⟨Z1569,(R (R Z5078 u84 84) u90 90),Z1569,Z1569⟩,⟨(R Z2448 u107 107),(R Z5789 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3470,(R Z6743 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4750 u14 14) u76 76) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,(R Z5202 u90 90),Z1762,Z1762⟩,⟨Z2670,Z5984,Z2670,Z2670⟩,⟨Z3707,(R Z6876 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3975 u14 14) u76 76) u78 78),Z7189,(R u1 Z37 1)⟩,⟨Z1067,(R (R (R Z4909 u14 14) u78 78) u84 84),Z1067,Z1067⟩,⟨(R u57 Z2095 57),(R Z5404 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6248,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4199,(R Z7529 u28 28),(R u71 Z321 71)⟩,⟨(R u91 Z1372 91),(R (R Z5001 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2285,(R Z5667 u115 115),Z2285,Z2285⟩,⟨Z3319,(R Z6476 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z548,(R Z4570 u115 115),Z548,Z548⟩,⟨(R u91 Z1597 91),(R Z5114 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2480 u64 64),(R Z5812 u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3521,(R Z6774 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z811,(R Z4782 u76 76),Z811,Z811⟩,⟨(R u35 Z1824 35),(R Z5268 u107 107),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2722,Z6032,Z2722,Z2722⟩,⟨Z3741,Z6897,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4051 u14 14) u78 78) u84 84),Z7232,(R u65 Z69 65)⟩,⟨Z1107,(R (R Z4929 u14 14) u78 78),Z1107,Z1107⟩,⟨Z2154,Z5531,Z2154,Z2154⟩,⟨(R u57 Z3032 57),Z6316,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4283 u90 90),(R Z7593 u28 28),(R u7 Z339 7)⟩,⟨(R u91 Z1393 91),(R (R Z5029 u14 14) u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2320,Z5689,Z2320,Z2320⟩,⟨Z3357,Z6592,Z3357,Z3357⟩⟩,⟨⟨(R Z620 u14 14),Z4644,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1659,(R (R Z5148 u84 84) u107 107),Z1659,Z1659⟩,⟨(R Z2556 u115 115),(R Z5838 u115 115),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3591,Z6798,Z3591,Z3591⟩⟩,⟨⟨Z859,(R Z4828 u76 76),Z859,Z859⟩,⟨(R (R Z1866 u99 99) u104 104),Z5299,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u62 Z2781 62),(R Z6082 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3784,Z6958,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4094 u14 14) u78 78),Z7398,(R Z190 u84 84)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z4948 u14 14) u78 78) u90 90),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u35 Z2198 35),Z5571,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R Z3123 u128 128),Z6366,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4392,(R (R Z7760 u28 28) u104 104),(R u65 Z418 65)⟩,⟨Z1490,(R (R (R Z5049 u14 14) u78 78) u115 115),Z1490,Z1490⟩,⟨Z2404,(R Z5760 u107 107),Z2404,Z2404⟩,⟨Z3424,Z6704,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),Z4719,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u38 38),(R (R Z5173 u84 84) u115 115),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2607 u118 118),Z5871,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3633,(R Z6844 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4861 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1914,(R Z5348 u90 90),Z1914,Z1914⟩,⟨(R u120 Z2859 120),Z6134,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3835,Z7062,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R Z7077 u104 104),(R u1 Z6 1)⟩,⟨(R (R Z938 u3 3) u27 27),(R Z4867 u76 76),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z5356 u90 90),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u120 (R u88 Z2911 88) 120),(R Z6151 u104 104),(R u120 (R u88 Z2911 88) 120),(R u120 (R u88 Z2911 88) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4103 u14 14) u78 78) u115 115),(R Z7413 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z4969 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u35 Z2209 35),Z5582,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6386,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4414,(R Z7765 u28 28),(R u65 Z428 65)⟩,⟨Z1499,(R Z5059 u84 84),Z1499,Z1499⟩,⟨Z2413,Z5768,Z2413,Z2413⟩,⟨Z3433,Z6718,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4737 u14 14) u76 76) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1744 102),(R Z5181 u84 84),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2620,Z5958,Z2620,Z2620⟩,⟨Z3645,Z6852,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R Z7133 u28 28),(R u65 Z26 65)⟩,⟨Z1038,(R (R Z4889 u76 76) u115 115),Z1038,Z1038⟩,⟨(R u71 Z2023 71),(R (R Z5388 u90 90) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6200,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4159 u84 84),Z7483,(R u7 Z302 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4987 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2256,Z5626,Z2256,Z2256⟩,⟨(R Z3234 u64 64),(R Z6432 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z493,Z4482,Z493,Z493⟩,⟨(R u91 Z1580 91),(R (R Z5084 u84 84) u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2453 u107 107),(R Z5795 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3500,Z6749,Z3500,Z3500⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4762 u76 76) u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u35 Z1779 35),Z5231,(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨Z2681,Z6008,Z2681,Z2681⟩,⟨Z3715,Z6884,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3998 u76 76),Z7199,(R u1 Z42 1)⟩,⟨Z1075,(R (R (R Z4915 u14 14) u78 78) u84 84),Z1075,Z1075⟩,⟨(R u121 Z2119 121),(R Z5414 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6276 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4230,(R Z7558 u104 104),(R u71 Z327 71)⟩,⟨(R u91 Z1377 91),(R (R (R Z5016 u14 14) u78 78) u115 115),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5673 u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3326,(R Z6548 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z557,(R Z4594 u107 107),Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5121 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z5819,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3528,Z6781,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,(R Z5278 u107 107),Z1829,Z1829⟩,⟨Z2744,Z6044,Z2744,Z2744⟩,⟨Z3759,Z6918,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4066 u14 14) u78 78),(R Z7283 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,(R (R Z4935 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2162,(R Z5553 u107 107),Z2162,Z2162⟩,⟨(R Z3092 u64 64),Z6334,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z4294 u90 90) u115 115),(R Z7623 u104 104),(R u88 (R u71 Z363 71) 88)⟩,⟨(R Z1469 u30 30),(R (R Z5035 u14 14) u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2342 u110 110),(R Z5700 u115 115),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3380,Z6620,Z3380,Z3380⟩⟩,⟨⟨Z641,(R Z4654 u115 115),Z641,Z641⟩,⟨(R u65 Z1692 65),(R Z5153 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z5845 u115 115),Z2576,Z2576⟩,⟨Z3610,(R Z6808 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z877,(R Z4839 u76 76),Z877,Z877⟩,⟨(R Z1893 u38 38),Z5312,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2837,Z6100,Z2837,Z2837⟩,⟨Z3803,(R Z7027 u104 104),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R Z7085 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z943 u3 3) u27 27),(R (R Z4872 u76 76) u107 107),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u7 Z1981 7),(R Z5362 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z6162,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4115 u14 14) u78 78),Z7421,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R Z4973 u14 14) u78 78),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2244,Z5590,Z2244,Z2244⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6395,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z440,Z4430,(R Z7787 u104 104),Z440⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5065 u84 84),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2429,(R Z5774 u115 115),Z2429,Z2429⟩,⟨Z3441,Z6733,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1751 102),(R Z5192 u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u35 Z2630 35),Z5966,(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3663,Z6860,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R Z7147 u104 104),(R u65 Z30 65)⟩,⟨Z1049,(R (R Z4897 u76 76) u115 115),Z1049,Z1049⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5392 u90 90) u115 115),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2956 121),Z6224,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4166 u84 84),Z7497,(R u7 Z314 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z4993 u14 14) u78 78) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2260,Z5634,Z2260,Z2260⟩,⟨Z3257,Z6448,Z3257,Z3257⟩⟩,⟨⟨(R Z515 u3 3),Z4498,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1588,(R Z5103 u84 84),Z1588,Z1588⟩,⟨Z2459,(R Z5800 u107 107),Z2459,Z2459⟩,⟨Z3506,Z6756,Z3506,Z3506⟩⟩,⟨⟨Z804,(R Z4772 u76 76),Z804,Z804⟩,⟨(R u35 (R Z1791 u3 3) 35),Z5246,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R Z2689 u56 56),Z6020,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3725,Z6888,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4022 u76 76),(R Z7205 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z4920 u14 14) u78 78) u84 84),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2136,Z5517,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6292,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4266 u90 90),Z7564,(R u71 Z331 71)⟩,⟨(R u91 Z1386 91),(R (R (R Z5021 u14 14) u78 78) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2304,(R Z5678 u107 107),Z2304,Z2304⟩,⟨Z3333,(R Z6558 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z569 u28 28),(R Z4616 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1638,(R (R Z5129 u84 84) u107 107),Z1638,Z1638⟩,⟨(R u57 Z2515 57),Z5826,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,(R Z6788 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R Z4814 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z5286,Z1836,Z1836⟩,⟨Z2761,Z6052,Z2761,Z2761⟩,⟨Z3764,Z6926,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4074 u14 14) u78 78),Z7290,Z161⟩,⟨(R u7 Z1143 7),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z5560,Z2177,Z2177⟩,⟨Z3105,Z6342,Z3105,Z3105⟩⟩,⟨⟨Z387,(R Z4310 u90 90),Z7630,Z387⟩,⟨Z1475,(R (R Z5040 u14 14) u78 78),Z1475,Z1475⟩,⟨Z2347,Z5707,Z2347,Z2347⟩,⟨Z3386,Z6672,Z3386,Z3386⟩⟩,⟨⟨(R Z649 u78 78),Z4670,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1704 65),(R (R Z5158 u84 84) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2584,Z5852,Z2584,Z2584⟩,⟨Z3614,Z6815,Z3614,Z3614⟩⟩,⟨⟨Z884,(R Z4843 u76 76),Z884,Z884⟩,⟨(R u102 Z1898 102),(R (R Z5335 u90 90) u115 115),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2848 u56 56),Z6110,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3811,(R Z7043 u28 28),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3873,Z7093,(R (R u1 Z18 1) u3 3)⟩,⟨Z980,(R Z4877 u76 76),Z980,Z980⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z5376 u90 90),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u57 Z2944 57),Z6174,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z247,(R (R Z4126 u84 84) u90 90),(R Z7450 u28 28),Z247⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z4978 u14 14) u78 78),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2248,(R Z5612 u115 115),Z2248,Z2248⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6404,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z456,Z4446,(R Z7810 u104 104),Z456⟩,⟨Z1562,(R Z5072 u84 84),Z1562,Z1562⟩,⟨Z2437,Z5784,Z2437,Z2437⟩,⟨Z3447,Z6739,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4746 u14 14) u76 76) u78 78) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1756 102),(R (R Z5199 u90 90) u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2666,Z5976,Z2666,Z2666⟩,⟨Z3690,Z6872,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3939 u107 107),(R Z7166 u104 104),(R u65 Z34 65)⟩,⟨Z1058,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z1058,Z1058⟩,⟨(R u57 Z2086 57),(R Z5401 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),Z6236,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4187 u84 84),(R (R Z7526 u28 28) u104 104),(R u71 Z318 71)⟩,⟨(R u91 Z1368 91),(R (R (R Z4997 u14 14) u78 78) u115 115),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2279,(R Z5663 u107 107),Z2279,Z2279⟩,⟨(R Z3261 u128 128),Z6471,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4554 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1592 91),(R Z5109 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2475 u64 64),(R Z5805 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3515,Z6762,Z3515,Z3515⟩⟩,⟨⟨(R Z808 u78 78),(R Z4778 u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u35 Z1821 35),Z5251,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u120 Z2709 120),Z6024,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3737,Z6893,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4042 u76 76),(R Z7217 u28 28),(R u65 Z66 65)⟩,⟨(R u88 Z1103 88),(R (R Z4925 u14 14) u78 78),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2145,(R Z5527 u115 115),Z2145,Z2145⟩,⟨(R u57 Z3021 57),Z6304,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4278 u90 90) u107 107),(R Z7589 u28 28),(R u7 Z335 7)⟩,⟨(R u91 Z1390 91),(R (R (R Z5025 u14 14) u78 78) u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2316,Z5685,Z2316,Z2316⟩,⟨Z3352,Z6572,Z3352,Z3352⟩⟩,⟨⟨Z612,(R Z4630 u115 115),Z612,Z612⟩,⟨(R u88 Z1646 88),(R Z5134 u84 84),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u121 Z2542 121),Z5833,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,Z6793,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z853 65),(R Z4822 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1860,Z5294,Z1860,Z1860⟩,⟨(R Z2769 u118 118),Z6068,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3780,Z6950,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),(R (R (R Z4086 u14 14) u78 78) u107 107),Z7337,(R Z166 u3 3)⟩,⟨(R u7 Z1149 7),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u110 110),Z5565,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3118 u128 128),Z6356,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z401 1),Z4383,(R Z7746 u28 28),(R u1 Z401 1)⟩,⟨Z1481,(R (R Z5045 u14 14) u78 78),Z1481,Z1481⟩,⟨(R (R Z2370 u14 14) u38 38),(R (R Z5756 u107 107) u115 115),(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨Z3415,(R Z6684 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),Z4691,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,(R Z5165 u84 84),Z1720,Z1720⟩,⟨Z2590,Z5859,Z2590,Z2590⟩,⟨Z3619,(R Z6840 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4848 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1903 102),(R Z5344 u90 90),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 Z2853 120),Z6116,(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3825,Z7049,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,Z7103,(R u65 Z22 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z4884 u76 76) u115 115),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R (R Z5382 u90 90) u107 107),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u57 Z2948 57),Z6184,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4150 u84 84),Z7466,(R u102 Z286 102)⟩,⟨(R u57 Z1244 57),(R (R Z4983 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2252,(R Z5617 u107 107),Z2252,Z2252⟩,⟨Z3211,(R Z6412 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4464,(R Z7843 u104 104),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R Z1574 u27 27),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2449 u107 107),(R Z5790 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3471,Z6744,Z3471,Z3471⟩⟩,⟨⟨Z754,(R (R Z4751 u76 76) u84 84),Z754,Z754⟩,⟨(R u35 Z1767 35),(R (R Z5203 u90 90) u115 115),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2674,(R Z5990 u28 28),Z2674,Z2674⟩,⟨Z3708,Z6878,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3976 u14 14) u76 76) u78 78),(R Z7192 u28 28),(R u1 Z38 1)⟩,⟨Z1070,(R (R (R Z4911 u14 14) u78 78) u84 84),Z1070,Z1070⟩,⟨(R u57 Z2099 57),(R Z5406 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2964 121),(R Z6256 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4223,(R Z7530 u28 28),(R u71 Z322 71)⟩,⟨(R u91 Z1373 91),(R (R (R Z5012 u14 14) u78 78) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2289 u107 107),Z5668,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3320,Z6484,Z3320,Z3320⟩⟩,⟨⟨Z550,Z4575,Z550,Z550⟩,⟨(R u91 Z1598 91),(R Z5115 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2487,(R Z5813 u107 107),Z2487,Z2487⟩,⟨Z3522,Z6775,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R Z4783 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 Z1825 35),Z5270,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2723,Z6036,Z2723,Z2723⟩,⟨Z3749,Z6898,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4054 u14 14) u78 78),(R (R Z7252 u28 28) u104 104),(R u65 Z70 65)⟩,⟨Z1108,(R (R Z4930 u14 14) u78 78),Z1108,Z1108⟩,⟨Z2157,(R Z5542 u107 107),Z2157,Z2157⟩,⟨(R u121 Z3045 121),Z6318,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4284 u90 90),(R Z7594 u28 28),(R u7 Z341 7)⟩,⟨(R u91 Z1427 91),(R (R Z5030 u14 14) u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2321,Z5691,Z2321,Z2321⟩,⟨Z3359,Z6594,Z3359,Z3359⟩⟩,⟨⟨(R Z621 u14 14),Z4646,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5149 u84 84),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2560,Z5839,Z2560,Z2560⟩,⟨Z3593,(R Z6801 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z864,(R (R Z4829 u76 76) u107 107),Z864,Z864⟩,⟨(R (R Z1867 u99 99) u104 104),Z5301,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u62 Z2790 62),(R Z6084 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3786,(R Z6961 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4095 u14 14) u78 78),(R Z7401 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u35 Z2200 35),(R Z5572 u115 115),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3124,Z6368,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z421 65),Z4394,(R (R Z7761 u28 28) u104 104),(R u65 Z421 65)⟩,⟨Z1495,(R (R (R Z5050 u14 14) u78 78) u115 115),Z1495,Z1495⟩,⟨Z2406,Z5761,Z2406,Z2406⟩,⟨Z3425,Z6708,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),Z4730,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u38 38),(R Z5174 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2608 u118 118),Z5890,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3635,(R Z6845 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z915 u90 90),(R Z4862 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1923,(R Z5351 u90 90),Z1923,Z1923⟩,⟨(R u120 Z2860 120),Z6136,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3837,Z7068,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,Z7078,(R u1 Z7 1)⟩,⟨(R Z940 u3 3),(R (R Z4868 u76 76) u107 107),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5357 u90 90),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6152 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4106 u14 14) u78 78),(R Z7418 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z4970 u14 14) u78 78) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z5583,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6390,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4416,(R Z7768 u28 28),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R Z5060 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2420,(R Z5769 u115 115),Z2420,Z2420⟩,⟨Z3434,Z6727,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4738 u14 14) u76 76) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z5182 u84 84),Z1746,Z1746⟩,⟨(R u35 Z2623 35),Z5959,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3647,Z6854,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R Z7135 u28 28),(R u65 Z27 65)⟩,⟨Z1044,(R Z4890 u76 76),Z1044,Z1044⟩,⟨Z2035,(R (R Z5389 u90 90) u107 107),Z2035,Z2035⟩,⟨(R u121 Z2953 121),Z6204,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4160 u84 84),Z7486,(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),(R (R Z4989 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2257,(R Z5627 u115 115),Z2257,Z2257⟩,⟨Z3254,Z6440,Z3254,Z3254⟩⟩,⟨⟨Z497,Z4486,Z497,Z497⟩,⟨Z1583,(R (R Z5086 u84 84) u90 90),Z1583,Z1583⟩,⟨Z2454,(R Z5796 u107 107),Z2454,Z2454⟩,⟨Z3501,Z6750,Z3501,Z3501⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4763 u76 76) u84 84) u115 115),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u35 (R Z1787 u3 3) 35),Z5234,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2682,(R Z6012 u104 104),Z2682,Z2682⟩,⟨Z3716,Z6885,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u76 76),Z7200,(R u1 Z43 1)⟩,⟨Z1076,(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115),Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R Z5417 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6280,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4239,(R Z7559 u104 104),(R u71 Z328 71)⟩,⟨(R u91 Z1381 91),(R (R Z5017 u14 14) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2294 u76 76),(R Z5674 u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3327,(R (R Z6550 u28 28) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z559,(R Z4598 u107 107),Z559,Z559⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5123 u84 84),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2507,Z5821,Z2507,Z2507⟩,⟨Z3530,(R Z6783 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4793 u76 76) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1830,(R Z5279 u107 107),Z1830,Z1830⟩,⟨Z2745,Z6046,Z2745,Z2745⟩,⟨Z3760,Z6919,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4067 u14 14) u78 78),(R Z7284 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z4936 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2164,(R Z5555 u107 107),Z2164,Z2164⟩,⟨(R (R Z3093 u28 28) u64 64),Z6335,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4298 u90 90),(R Z7625 u104 104),(R u71 Z365 71)⟩,⟨(R Z1470 u30 30),(R (R Z5036 u14 14) u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2344 u110 110),(R Z5701 u115 115),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3382,Z6628,Z3382,Z3382⟩⟩,⟨⟨Z644,Z4658,Z644,Z644⟩,⟨(R u65 Z1694 65),(R Z5155 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,(R Z5846 u115 115),Z2579,Z2579⟩,⟨Z3611,Z6809,Z3611,Z3611⟩⟩,⟨⟨Z878,(R (R Z4840 u76 76) u107 107),Z878,Z878⟩,⟨(R Z1894 u38 38),(R Z5328 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2838,Z6102,Z2838,Z2838⟩,⟨Z3805,(R Z7029 u104 104),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,Z7086,(R u1 Z15 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z4874 u76 76) u107 107),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R (R Z5373 u90 90) u107 107),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u57 Z2941 57),Z6164,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4118 u14 14) u78 78),Z7428,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1222 88),(R (R (R Z4974 u14 14) u78 78) u115 115),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2245,(R Z5593 u115 115),Z2245,Z2245⟩,⟨(R u62 Z3181 62),Z6396,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z443,(R Z4434 u107 107),Z7791,Z443⟩,⟨Z1553,(R Z5066 u84 84),Z1553,Z1553⟩,⟨Z2430,Z5775,Z2430,Z2430⟩,⟨Z3443,Z6734,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4743 u14 14) u76 76) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,(R Z5195 u90 90),Z1752,Z1752⟩,⟨(R u35 Z2632 35),Z5968,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3668,Z6861,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3895 u76 76),(R Z7163 u104 104),(R u65 Z31 65)⟩,⟨Z1051,(R Z4899 u76 76),Z1051,Z1051⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5395 u90 90),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2957 121),Z6226,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4170 u84 84) u115 115),Z7498,(R u7 Z315 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4994 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2261,(R Z5638 u115 115),Z2261,Z2261⟩,⟨(R Z3258 u128 128),(R Z6456 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z517 u3 3) u27 27),Z4506,(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨Z1589,(R Z5105 u84 84),Z1589,Z1589⟩,⟨Z2461,(R Z5801 u107 107),Z2461,Z2461⟩,⟨Z3508,(R Z6759 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4774 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1818,Z5248,Z1818,Z1818⟩,⟨(R u120 Z2703 120),Z6021,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3729,Z6889,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4026 u76 76),Z7211,(R u65 Z63 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R (R Z4921 u14 14) u78 78) u90 90),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2140,Z5520,Z2140,Z2140⟩,⟨Z3018,Z6294,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),(R Z4267 u90 90),(R Z7568 u28 28),(R u71 Z332 71)⟩,⟨(R u91 Z1387 91),(R (R (R Z5022 u14 14) u78 78) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2308,(R Z5679 u107 107),Z2308,Z2308⟩,⟨Z3337,(R Z6560 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z571 u28 28),(R Z4618 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u88 Z1640 88),(R Z5131 u84 84),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u57 Z2518 57),Z5827,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,Z6789,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4817 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,Z5288,Z1837,Z1837⟩,⟨Z2764,Z6054,Z2764,Z2764⟩,⟨Z3775,Z6931,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z4075 u14 14) u78 78),(R Z7310 u28 28),(R Z162 u3 3)⟩,⟨(R u7 Z1145 7),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u110 110),(R Z5561 u115 115),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3106,Z6344,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z389 1),(R Z4311 u90 90),(R (R Z7647 u28 28) u104 104),(R u1 Z389 1)⟩,⟨Z1476,(R (R Z5041 u14 14) u78 78),Z1476,Z1476⟩,⟨(R u62 Z2351 62),(R Z5753 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,(R Z6674 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z650 u78 78),Z4671,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1712,(R (R Z5159 u84 84) u107 107),Z1712,Z1712⟩,⟨Z2585,(R Z5855 u115 115),Z2585,Z2585⟩,⟨Z3615,Z6816,Z3615,Z3615⟩⟩,⟨⟨Z887,(R (R Z4844 u76 76) u115 115),Z887,Z887⟩,⟨(R u102 Z1899 102),(R Z5336 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2849 u56 56),Z6112,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3818,Z7044,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,Z7094,(R u65 Z19 65)⟩,⟨Z986,(R Z4879 u76 76),Z986,Z986⟩,⟨(R u7 Z1992 7),(R (R Z5377 u90 90) u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6175,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4135 u84 84),Z7459,(R Z268 u14 14)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z4979 u14 14) u78 78),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2249,Z5613,Z2249,Z2249⟩,⟨(R u126 Z3199 126),(R Z6409 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4450 u115 115),Z7813,(R Z462 u14 14)⟩,⟨Z1563,(R (R Z5075 u84 84) u90 90),Z1563,Z1563⟩,⟨Z2441,Z5785,Z2441,Z2441⟩,⟨Z3449,Z6740,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4747 u14 14) u76 76) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1757 102),(R Z5200 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2668,Z5980,Z2668,Z2668⟩,⟨Z3691,(R Z6874 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,(R Z3955 u115 115),Z7167,Z35⟩,⟨Z1060,(R (R (R Z4907 u14 14) u78 78) u84 84),Z1060,Z1060⟩,⟨(R u57 Z2089 57),(R Z5402 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6240,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4190 u90 90),(R Z7527 u28 28),(R u71 Z319 71)⟩,⟨(R u91 Z1369 91),(R (R Z4998 u14 14) u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2280,Z5665,Z2280,Z2280⟩,⟨Z3317,Z6472,Z3317,Z3317⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4562,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1594,(R Z5111 u84 84),Z1594,Z1594⟩,⟨(R Z2477 u64 64),(R Z5806 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3517,Z6764,Z3517,Z3517⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4779 u76 76) u115 115),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u35 Z1822 35),Z5254,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R (R Z2716 u84 84) u115 115),Z6028,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,⟨Z3738,Z6895,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4046 u76 76),Z7223,(R u65 Z67 65)⟩,⟨(R u88 Z1104 88),(R (R Z4927 u14 14) u78 78),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2147,Z5528,Z2147,Z2147⟩,⟨(R u57 Z3029 57),(R Z6310 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4279 u90 90) u107 107),(R Z7591 u28 28),(R u7 Z336 7)⟩,⟨(R u91 Z1391 91),(R (R (R Z5027 u14 14) u78 78) u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2318,Z5686,Z2318,Z2318⟩,⟨Z3353,Z6580,Z3353,Z3353⟩⟩,⟨⟨Z615,Z4635,Z615,Z615⟩,⟨(R u88 Z1649 88),(R Z5136 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u121 Z2550 121),Z5834,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,(R Z6796 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z854 65),(R Z4825 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1864,Z5296,Z1864,Z1864⟩,⟨(R Z2770 u118 118),Z6070,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3782,Z6953,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4087 u14 14) u78 78) u107 107),(R (R Z7357 u28 28) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u35 Z2194 35),Z5568,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R Z3119 u128 128),(R Z6362 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4386 u107 107),(R (R Z7754 u28 28) u104 104),(R u1 Z402 1)⟩,⟨Z1485,(R (R Z5046 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2401,(R Z5757 u107 107),Z2401,Z2401⟩,⟨Z3417,(R Z6688 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z710 7),(R Z4702 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R Z5170 u84 84),Z1726,Z1726⟩,⟨Z2596,(R Z5864 u115 115),Z2596,Z2596⟩,⟨Z3620,(R Z6842 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4859 u76 76) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1905 102),(R Z5346 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u120 Z2854 120),(R Z6130 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3830,Z7050,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,Z7112,(R u65 Z23 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z4885 u76 76),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u7 Z1997 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6188,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4151 u84 84),(R Z7479 u104 104),(R u102 Z289 102)⟩,⟨(R u57 Z1245 57),(R (R Z4984 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2253,(R Z5619 u107 107),Z2253,Z2253⟩,⟨Z3231,Z6416,Z3231,Z3231⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4466,(R Z7844 u104 104),(R (R Z490 u76 76) u90 90)⟩,⟨Z1577,(R (R Z5080 u84 84) u90 90),Z1577,Z1577⟩,⟨(R Z2450 u107 107),(R (R Z5791 u107 107) u115 115),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3472,Z6745,Z3472,Z3472⟩⟩,⟨⟨Z758,(R (R (R Z4752 u76 76) u84 84) u90 90),Z758,Z758⟩,⟨(R u35 Z1768 35),(R Z5206 u90 90),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨Z2675,(R Z5992 u28 28),Z2675,Z2675⟩,⟨Z3710,Z6879,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3978 u76 76) u84 84),Z7193,(R u1 Z39 1)⟩,⟨Z1072,(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107),Z1072,Z1072⟩,⟨(R u57 Z2102 57),(R Z5407 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2965,Z6260,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z324 71),Z4224,(R Z7541 u104 104),(R u71 Z324 71)⟩,⟨(R u91 Z1374 91),(R (R Z5013 u14 14) u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5670,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3321,Z6488,Z3321,Z3321⟩⟩,⟨⟨Z551,Z4582,Z551,Z551⟩,⟨Z1603,(R Z5117 u84 84),Z1603,Z1603⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5816 u107 107),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3524,Z6777,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4785 u76 76) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 Z1826 35),Z5271,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2735,Z6038,Z2735,Z2735⟩,⟨Z3754,Z6899,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4055 u14 14) u78 78),(R Z7253 u28 28),(R u65 Z71 65)⟩,⟨(R u88 Z1113 88),(R (R Z4931 u14 14) u78 78),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2159,(R Z5546 u115 115),Z2159,Z2159⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6328,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4286 u90 90),(R Z7595 u28 28),(R u7 Z343 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5031 u14 14) u78 78) u115 115),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2332,(R Z5693 u115 115),Z2332,Z2332⟩,⟨Z3372,Z6596,Z3372,Z3372⟩⟩,⟨⟨(R Z623 u14 14),Z4648,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5150 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2567,Z5841,Z2567,Z2567⟩,⟨Z3596,Z6802,Z3596,Z3596⟩⟩,⟨⟨Z866,(R Z4830 u76 76),Z866,Z866⟩,⟨(R (R Z1869 u99 99) u104 104),Z5302,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6090,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3789,(R Z6972 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4098 u14 14) u78 78),Z7407,(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u35 Z2204 35),Z5573,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6380,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4399,(R (R Z7762 u28 28) u104 104),(R u65 Z422 65)⟩,⟨Z1496,(R (R Z5052 u14 14) u78 78),Z1496,Z1496⟩,⟨Z2407,Z5762,Z2407,Z2407⟩,⟨Z3427,Z6713,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,(R Z5176 u84 84),Z1740,Z1740⟩,⟨(R Z2611 u118 118),Z5939,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3641,(R Z6846 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4863 u76 76) u115 115),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1957 102),(R Z5353 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2865,Z6138,Z2865,Z2865⟩,⟨Z3841,Z7069,Z3841,Z3841⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38370 ok38370)
