import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s19220 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 100059450884136) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 8412697198885266473044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564384919) (lf 720658409120333846) (lf 14564384919) (lf 14564384919)) (lf 3522869)) (node (node (lf 112711552835717) (lf 1035922479140782124) (lf 112711552835717) (lf 112711552835717)) (node (lf 100067571941522) (lf 1130488178931875862) (lf 100067571941522) (lf 100067571941522)) (node (lf 193520556769360) (lf 118753162035270) (lf 193520556769360) (lf 193520556769360)) (lf 1035913685531148316)) (node (node (lf 12282224791) (lf 1035951066443415604) (lf 12282224791) (lf 12282224791)) (node (lf 106115624272032) (lf 1130507971886301232) (lf 106115624272032) (lf 106115624272032)) (lf 139654084813006) (lf 117657073008698)) (node (node (lf 4228128799) (lf 981896874993221690) (lf 4228128799) (lf 4228128799)) (node (lf 44535388921869) (lf 747672309632122888) (lf 44535388921869) (lf 44535388921869)) (lf 2007261) (lf 774704901304713244))) (node (node (node (lf 1597587) (lf 1116998268757737512) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 8855473108646722584676) (lf 1400875) (lf 1400875)) (node (lf 14564384981) (lf 7969903251635556663322) (lf 14564384981) (lf 14564384981)) (lf 3359063)) (node (node (lf 1695879) (lf 9150611975841031946284) (lf 1695879) (lf 1695879)) (node (lf 135802505322647) (lf 1130496975293464602) (lf 135802505322647) (lf 135802505322647)) (lf 134155788370084) (lf 126453166161960)) (node (node (lf 12416458901) (lf 1144050653250650164) (lf 12416458901) (lf 12416458901)) (node (lf 125907840311491) (lf 138001460625470) (lf 125907840311491) (lf 125907840311491)) (lf 2023669) (lf 1008911878976176192)) (node (node (lf 10625612834976808796176) (lf 1035951066443415610) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7449747535) (lf 7453340364479616499720) (lf 7449747535) (lf 7449747535)) (lf 3318163) (lf 1116978477548339228))) (node (node (node (lf 13221601413) (lf 1117010363385823272) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 134702523547656) (lf 97318390243469) (lf 97318390243469)) (node (lf 9224362949183415074970) (lf 101166210482214) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457387)) (node (node (lf 10805715081) (lf 136347495383092) (lf 10805715081) (lf 10805715081)) (node (lf 483357) (lf 137999447277600) (lf 483357) (lf 483357)) (lf 7584145509) (lf 116553870114827)) (node (node (lf 50031738724379) (lf 9371810780636921724982) (lf 50031738724379) (lf 50031738724379)) (node (lf 5973270597) (lf 6124949611188743929864) (lf 5973270597) (lf 5973270597)) (lf 2040053) (lf 1026938372113596502)) (node (node (lf 123708011454609) (lf 1117024657037197370) (lf 123708011454609) (lf 123708011454609)) (node (lf 6107603027) (lf 7010429357724455305228) (lf 6107603027) (lf 6107603027)) (lf 3293455) (lf 864776897476165660))) (node (node (node (lf 221195) (lf 1117019159478976552) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 1103472078054785036) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101255839) (lf 972881985465417790) (lf 15101255839) (lf 15101255839)) (lf 3359103)) (node (node (lf 1220629) (lf 112157300195380) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 1130507971215212582) (lf 140200686117023) (lf 140200686117023)) (lf 991345) (lf 954863185621057590)) (node (node (lf 18143888187405) (lf 8855473083357955145782) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973352457) (lf 6125012661583527231496) (lf 5973352457) (lf 5973352457)) (lf 17114783975) (lf 1144040758518464614)) (node (node (lf 29140078370853) (lf 8855473088855513284672) (lf 29140078370853) (lf 29140078370853)) (node (lf 1531272257522515988) (lf 101164465651724) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244321) (lf 1080958476085461032)))) (node (node (node (node (lf 1138821) (lf 125351036928040) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 9150611997831264501844) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53332287348821) (lf 909828289865531414) (lf 53332287348821) (lf 53332287348821)) (lf 3277119)) (node (node (lf 7527046280383705464964) (lf 1144008871808286764) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638307581975) (lf 1130496975025029142) (lf 34638307581975) (lf 34638307581975)) (lf 15101272225) (lf 100064886702120)) (node (node (lf 7896026205551422750854) (lf 1035953265466703924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 138000521101360) (lf 5033730115) (lf 5033730115)) (lf 7584210993) (lf 125351036928007)) (node (node (lf 10805829787) (lf 1144026463994478650) (lf 10805829787) (lf 10805829787)) (node (lf 1495239061920055308) (lf 8781397851398063046664) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1720444884563640382) (lf 9150359765465805717532))) (node (node (node (lf 872488965) (lf 1035940071326973992) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1103458883646619656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 136904298930389) (lf 87966299504672) (lf 136904298930389) (lf 136904298930389)) (lf 3391835)) (node (node (lf 2214731789) (lf 100062672109620) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 137999044624410) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449927751) (lf 136348770959400)) (node (node (lf 14564139157) (lf 1008906378532044854) (lf 14564139157) (lf 14564139157)) (node (lf 125908377182341) (lf 1103500669115629636) (lf 125908377182341) (lf 125908377182341)) (lf 2007219) (lf 1116998270033264704)) (node (node (lf 10805829789) (lf 1144037459110920250) (lf 10805829789) (lf 10805829789)) (node (lf 1695947) (lf 7453367386077380771848) (lf 1695947) (lf 1695947)) (lf 3211529) (lf 864776894657544220))) (node (node (node (lf 1105927) (lf 1080983764853276712) (lf 1105927) (lf 1105927)) (node (lf 96768634421388) (lf 1130511267736879112) (lf 96768634421388) (lf 96768634421388)) (node (lf 14832853149) (lf 91264834388006) (lf 14832853149) (lf 14832853149)) (lf 3359091)) (node (node (lf 1204243) (lf 963875879145439284) (lf 1204243) (lf 1204243)) (node (lf 434221) (lf 1130494776941264932) (lf 434221) (lf 434221)) (lf 8121098343) (lf 119856096297012)) (node (node (lf 87421711769747) (lf 8855355989767643299894) (lf 87421711769747) (lf 87421711769747)) (node (lf 663623) (lf 5682263782215928414216) (lf 663623) (lf 663623)) (lf 8523817079) (lf 1026943869403299936)) (node (node (lf 2885984291) (lf 9150503900445091135552) (lf 2885984291) (lf 2885984291)) (node (lf 14698586323) (lf 5682272791614206427148) (lf 14698586323) (lf 14698586323)) (lf 3227925) (lf 8486511165991677591580))) (node (node (node (lf 1269899) (lf 864785690750517292) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 137998105100300) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602655) (lf 107764488208452) (lf 14698602655) (lf 14698602655)) (lf 3506559)) (node (node (lf 14295408787) (lf 1026937269984591924) (lf 14295408787) (lf 14295408787)) (node (lf 139650863194270) (lf 1130522264866586662) (lf 139650863194270) (lf 139650863194270)) (lf 61030076604459) (lf 1008906381418037302)) (node (node (lf 86322065875085) (lf 9372062982216054931510) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979623499) (lf 720650711867850760) (lf 58829979623499) (lf 58829979623499)) (lf 16577781943) (lf 1117024658312331376)) (node (node (lf 125905692565667) (lf 9372026958916594040896) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510599237829) (lf 6124994653782087483412) (lf 121510599237829) (lf 121510599237829)) (lf 3211559) (lf 105557411659816)))) (node (node (node (node (lf 1138823) (lf 136347495383080) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 8855446081551400173658) (lf 2751782949) (lf 2751782949)) (node (lf 66526963769431) (lf 6272613645666841002010) (lf 66526963769431) (lf 66526963769431)) (lf 3391821)) (node (node (lf 81605370723245044590002182) (lf 864785693569187884) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 137998776188950) (lf 101717107957911) (lf 101717107957911)) (lf 15369789635) (lf 112159246352424)) (node (node (lf 14563860629) (lf 1144039658134208564) (lf 14563860629) (lf 14563860629)) (node (lf 15235326147) (lf 16845832262) (lf 15235326147) (lf 15235326147)) (lf 16175186096) (lf 7114014727)) (node (node (lf 10671579287) (lf 1117009263874179130) (lf 10671579287) (lf 10671579287)) (node (lf 120960038027460) (lf 792708305905909768) (lf 120960038027460) (lf 120960038027460)) (lf 1148555360443678910) (lf 954848888547082268))) (node (node (node (lf 2483134469) (lf 1026937269984591912) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1130488177992351752) (lf 1417261) (lf 1417261)) (node (lf 1117015867454570708) (lf 101166076264484) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3318163)) (node (node (lf 3288473609) (lf 116553870164020) (lf 3288473609) (lf 3288473609)) (node (lf 16711688377) (lf 1130534358689366042) (lf 16711688377) (lf 16711688377)) (lf 61029808136231) (lf 94567328596012)) (node (node (lf 14564139145) (lf 1116992771199549494) (lf 14564139145) (lf 14564139145)) (node (lf 1026937276495052932) (lf 138004682096710) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023603) (lf 1117004867103031372)) (node (node (lf 12953329821) (lf 1117018059967332410) (lf 12953329821) (lf 12953329821)) (node (lf 7583965263) (lf 74772159971336) (lf 7583965263) (lf 7583965263)) (lf 3178765) (lf 981870486714007580))) (node (node (node (lf 581639) (lf 1117015860944044072) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 134699301863432) (lf 7449485359) (lf 7449485359)) (node (lf 14832804045) (lf 972878685991010346) (lf 14832804045) (lf 14832804045)) (lf 3408249)) (node (node (lf 10403094675) (lf 1035933474257109044) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 1130507971080994852) (lf 35738356244535) (lf 35738356244535)) (lf 8121016361) (lf 126450682724363)) (node (node (lf 8043492070650799079562) (lf 8265123229802647207990) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 581641) (lf 666607517010395144) (lf 581641) (lf 581641)) (lf 8523800663) (lf 1117015862219309152)) (node (node (lf 12013838499) (lf 9150539929242110165056) (lf 12013838499) (lf 12013838499)) (node (lf 14430134467) (lf 6125039685380314759180) (lf 14430134467) (lf 14430134467)) (lf 3277079) (lf 94561490010152))) (node (node (node (lf 80999653353768227677749252) (lf 1035922479140732972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 1130534357749841932) (lf 105564995944592) (lf 105564995944592)) (node (lf 1144037465285902542) (lf 111063023091786) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 123154362793995)) (node (node (lf 14295408773) (lf 1026938369496236084) (lf 14295408773) (lf 14295408773)) (node (lf 4362592289) (lf 1130507971483648042) (lf 4362592289) (lf 4362592289)) (lf 69826572574823) (lf 1080963975456096310)) (node (node (lf 720662262378037388) (lf 981890277923356730) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410416455883) (lf 828752500516749320) (lf 120410416455883) (lf 120410416455883)) (lf 136905775325369) (lf 85765396955164)) (node (node (lf 125355399856260) (lf 9150611993433217990732) (lf 125355399856260) (lf 125355399856260)) (node (lf 9003002018649834406036) (lf 6125039689778361270292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195179) (lf 119852807651368)))) (node (node (node (node (lf 1204363) (lf 1026926274868150312) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 1080983764853407834) (lf 26940786647049) (lf 26940786647049)) (node (lf 8120901717) (lf 747682205907861530) (lf 8120901717) (lf 8120901717)) (lf 3391829)) (node (node (lf 1695889) (lf 9150539918246993887276) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 1130534358420930582) (lf 135802102669479) (lf 135802102669479)) (lf 1035953273856082082) (lf 123154362794024)) (node (node (lf 12416376969) (lf 131948912394292) (lf 12416376969) (lf 12416376969)) (node (lf 5704884293) (lf 138003206307928) (lf 5704884293) (lf 5704884293)) (lf 974947) (lf 136347495383051)) (node (node (lf 1302679) (lf 1026940568519524410) (lf 1302679) (lf 1302679)) (node (lf 120960037978252) (lf 101164197216264) (lf 120960037978252) (lf 120960037978252)) (lf 3227907) (lf 1026906483658752028))) (node (node (node (lf 11074084997) (lf 1008923970718318632) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 1130494775062216712) (lf 26941055082509) (lf 26941055082509)) (node (lf 1558295504352788506) (lf 792724799251415078) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490145)) (node (node (lf 5436219409) (lf 125351036928052) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 1130496975696117792) (lf 34638576050203) (lf 34638576050203)) (lf 130857387704486) (lf 9328607284)) (node (node (lf 972878684649324680) (lf 8486367065097252634678) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5839052867) (lf 138004682096720) (lf 5839052867) (lf 5839052867)) (lf 1859795) (lf 1035944471588290644)) (node (node (lf 123708011454621) (lf 1144040757645852730) (lf 123708011454621) (lf 123708011454621)) (node (lf 7584096337) (lf 972852292208951304) (lf 7584096337) (lf 7584096337)) (lf 3162383) (lf 85769020981276))) (node (node (node (lf 9740061023700435124228) (lf 1117018059967332392) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243495) (lf 1130484879725854732) (lf 4228243495) (lf 4228243495)) (node (lf 15101288663) (lf 96762392526896) (lf 15101288663) (lf 15101288663)) (lf 3539321)) (node (node (lf 12013723795) (lf 1144019866924613684) (lf 12013723795) (lf 12013723795)) (node (lf 96111964126363120197550110) (lf 1130534359360454692) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7584129065) (lf 136348502523956)) (node (node (lf 1286173) (lf 8412724203990356328502) (lf 1286173) (lf 1286173)) (node (lf 729157) (lf 7453160220494521352200) (lf 729157) (lf 729157)) (lf 17114800375) (lf 126453166194790)) (node (node (lf 15235080355) (lf 8855446067257749012544) (lf 15235080355) (lf 15235080355)) (node (lf 8043744303020015894674) (lf 765688907835981836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244315) (lf 981879282806915112))) (node (node (node (lf 112710479126669) (lf 864785690750566444) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 1103478675661520916) (lf 3691421747) (lf 3691421747)) (node (lf 1144037465017401502) (lf 972885277557702724) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 85765799510027)) (node (node (lf 10256632915856606773254) (lf 1026940568519524404) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389089) (lf 1130522265135022122) (lf 106115691389089) (lf 106115691389089)) (lf 110621361578709332299202606) (lf 105562444922938)) (node (node (lf 990879889489035404) (lf 105560230330426) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 981896882577490058) (lf 6272640657369000624136) (lf 981896882577490058) (lf 981896882577490058)) (lf 136905573990584) (lf 1026906483658653724)) (node (node (lf 30239724199971) (lf 8043744303011894837332) (lf 30239724199971) (lf 30239724199971)) (node (lf 1761367) (lf 101165002522644) (lf 1761367) (lf 1761367)) (lf 3178801) (lf 7113965608))))) (node (node (node (node (node (lf 286739) (lf 864791188308672552) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 8486484175180238897236) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134423) (lf 6272640665065582018582) (lf 14430134423) (lf 14430134423)) (lf 3359031)) (node (node (lf 112711552966797) (lf 94565114003500) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387137825643986964) (lf 1130491477466808342) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 193520556769312) (lf 1116978478555529244)) (node (node (lf 14429708439) (lf 123152416636980) (lf 14429708439) (lf 14429708439)) (node (lf 106115624206496) (lf 138000521019440) (lf 106115624206496) (lf 106115624206496)) (lf 1144046262788341966) (lf 119852807700491)) (node (node (lf 2080595991) (lf 1035940071326974010) (lf 2080595991) (lf 2080595991)) (node (lf 42336231399437) (lf 7453232278088559411208) (lf 42336231399437) (lf 42336231399437)) (lf 16779215068) (lf 774704901707366428))) (node (node (node (lf 1597603) (lf 954875276826345512) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 9150621013826612281444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 136904298930391) (lf 6272640670563140157472) (lf 136904298930391) (lf 136904298930391)) (lf 3408215)) (node (node (lf 1695903) (lf 9150620983040286703660) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 1130500273828397082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1099004218327990436) (lf 9329000488)) (node (node (lf 14563942549) (lf 864791188308705334) (lf 14563942549) (lf 14563942549)) (node (lf 125908377182403) (lf 1130522266477199422) (lf 125908377182403) (lf 125908377182403)) (lf 2056437) (lf 1026926277485690944)) (node (node (lf 10625756950164884652048) (lf 123152416636986) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5302214727) (lf 855758701360300040) (lf 5302214727) (lf 5302214727)) (lf 3514795) (lf 1144000075715215388))) (node (node (node (lf 11074183301) (lf 1008926169741606952) (lf 11074183301) (lf 11074183301)) (node (lf 96768634470564) (lf 138001058430984) (lf 96768634470564) (lf 96768634470564)) (node (lf 15101305051) (lf 972878685722574886) (lf 15101305051) (lf 15101305051)) (lf 3285391)) (node (node (lf 11879456905) (lf 139646432919604) (lf 11879456905) (lf 11879456905)) (node (lf 532533) (lf 1130514567882424352) (lf 532533) (lf 532533)) (lf 8121016421) (lf 116557561364532)) (node (node (lf 50031738740763) (lf 8265060179407863906358) (lf 50031738740763) (lf 50031738740763)) (node (lf 581701) (lf 6272523563778688778248) (lf 581701) (lf 581701)) (lf 2007269) (lf 1035945571099918422)) (node (node (lf 8265006124671624773776) (lf 1144050653250650170) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6107619411) (lf 666609715362562060) (lf 6107619411) (lf 6107619411)) (lf 3326223) (lf 8265060165114212745244))) (node (node (node (lf 352267) (lf 1144040757645852712) (lf 352267) (lf 352267)) (node (lf 91882494582086001678942224) (lf 1130494775330652172) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 17114603727) (lf 1071961177267748926) (lf 17114603727) (lf 17114603727)) (lf 3383707)) (node (node (lf 46732801187861) (lf 1080976068271767604) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551833759) (lf 137999849930790) (lf 140200551833759) (lf 140200551833759)) (lf 8121098281) (lf 954863185889493046)) (node (node (lf 2214830101) (lf 9371981917422762115126) (lf 2214830101) (lf 2214830101)) (node (lf 663561) (lf 693629114103578632) (lf 663561) (lf 663561)) (lf 17114783959) (lf 131950724382826)) (node (node (lf 55528357437477) (lf 1080969471202246720) (lf 55528357437477) (lf 55528357437477)) (node (lf 1531272257522401300) (lf 7969876222341210996748) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3277089) (lf 1116987273641295912)))) (node (node (node (node (lf 1204357) (lf 126450682773544) (lf 1204357) (lf 1204357)) (node (lf 126456052375686) (lf 8412724221582542372950) (lf 126456052375686) (lf 126456052375686)) (node (lf 5973401685) (lf 101165136740374) (lf 5973401685) (lf 5973401685)) (lf 3350935)) (node (node (lf 253969) (lf 7527136367765052981292) (lf 253969) (lf 253969)) (node (lf 11437512784544503578662) (lf 1130500273559961622) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123709823844512) (lf 3892641799)) (node (node (lf 10805764245) (lf 125351439925300) (lf 10805764245) (lf 10805764245)) (node (lf 5033746499) (lf 1130534360165761072) (lf 5033746499) (lf 5033746499)) (lf 62129856716849) (lf 125353654517818)) (node (node (lf 10805829783) (lf 1008922871206674490) (lf 10805829783) (lf 10805829783)) (node (lf 121509793849541) (lf 828755799051681800) (lf 121509793849541) (lf 121509793849541)) (lf 210015244697662) (lf 819740897712701468))) (node (node (node (lf 1409359877) (lf 1080976068271767592) (lf 1409359877) (lf 1409359877)) (node (lf 11544125578) (lf 1130480481410842632) (lf 11544125578) (lf 11544125578)) (node (lf 15101272277) (lf 828753601907441700) (lf 15101272277) (lf 15101272277)) (lf 3440987)) (node (node (lf 3288473613) (lf 1116992771199516724) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 1130514567479771162) (lf 12953526455) (lf 12953526455)) (lf 7449927719) (lf 139647305891880)) (node (node (lf 12416458889) (lf 1035927976698921014) (lf 12416458889) (lf 12416458889)) (node (lf 1026937276964839618) (lf 138002265882694) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2056439) (lf 1035940073541779532)) (node (node (lf 123705863954589) (lf 1035953265466703930) (lf 123705863954589) (lf 123705863954589)) (node (lf 16040714443) (lf 882780299124572168) (lf 16040714443) (lf 16040714443)) (lf 3227913) (lf 918820090991296540))) (node (node (node (lf 73735) (lf 1026943867054456872) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 134699301781512) (lf 3288719403) (lf 3288719403)) (node (lf 15101305045) (lf 8781559997477323096102) (lf 15101305045) (lf 15101305045)) (lf 3506547)) (node (node (lf 1543675923) (lf 981890277923356724) (lf 1543675923) (lf 1543675923)) (node (lf 434205) (lf 1130500274499485732) (lf 434205) (lf 434205)) (lf 925799) (lf 123154362794036)) (node (node (lf 120407194837147) (lf 9150503894947532996662) (lf 120407194837147) (lf 120407194837147)) (node (lf 5436399625) (lf 5903624711100845686792) (lf 5436399625) (lf 5436399625)) (lf 8121147479) (lf 1035951068658057312)) (node (node (lf 2886000675) (lf 9371864829330008408128) (lf 2886000675) (lf 2886000675)) (node (lf 14295916739) (lf 6125012663782550487052) (lf 14295916739) (lf 14295916739)) (lf 3162391) (lf 9150611967044938924060))) (node (node (node (lf 1400971) (lf 981879282806980652) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 1130514566540247052) (lf 132504104607917) (lf 132504104607917)) (node (lf 17114554527) (lf 12348686406) (lf 17114554527) (lf 17114554527)) (lf 3539327)) (node (node (lf 117108525670547) (lf 116555346772020) (lf 117108525670547) (lf 117108525670547)) (node (lf 139650796011678) (lf 1130534359494672422) (lf 139650796011678) (lf 139650796011678)) (lf 1630363545429098570) (lf 1035927978913873974)) (node (node (lf 88521223348365) (lf 918839882200645690) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979639883) (lf 720650712538939400) (lf 58829979639883) (lf 58829979639883)) (lf 16577650871) (lf 1144046256076603504)) (node (node (lf 125905692565637) (lf 9372062987713613070400) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311307415701) (lf 6125012668180596998164) (lf 119311307415701) (lf 119311307415701)) (lf 3227943) (lf 112155286732840)))) (node (node (node (node (lf 1204359) (lf 139646432919592) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 8486529214475047567450) (lf 26940786663433) (lf 26940786663433)) (node (lf 8120901719) (lf 7010483408616565243930) (lf 8120901719) (lf 8120901719)) (lf 3457357)) (node (node (lf 1187979) (lf 9150449846254446313516) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 1130514567211335702) (lf 105015777091751) (lf 105015777091751)) (lf 15369789603) (lf 116557292929064)) (node (node (lf 10805764233) (lf 126450951569460) (lf 10805764233) (lf 10805764233)) (node (lf 14161633475) (lf 138002266783818) (lf 14161633475) (lf 14161633475)) (lf 16175186096) (lf 9060565050)) (node (node (lf 12819095707) (lf 1035945568885194810) (lf 12819095707) (lf 12819095707)) (node (lf 112713499443340) (lf 882806691161735176) (lf 112713499443340) (lf 112713499443340)) (lf 3162371) (lf 963856087936040988))) (node (node (node (lf 4630683653) (lf 1035944469373550632) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1130491476527284232) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794139) (lf 90165322760228) (lf 1794139) (lf 1794139)) (lf 3375457)) (node (node (lf 5435957257) (lf 117653516009524) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 1103472079396962336) (lf 136352328261814) (lf 136352328261814)) (lf 108203214782563297027211302) (lf 94567328989228)) (node (node (lf 828750302433935496) (lf 7527136373262611120182) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8412670172895966150788) (lf 138002265931850) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056419) (lf 963886877550231636)) (node (node (lf 15100813469) (lf 126450951569466) (lf 15100813469) (lf 15100813469)) (node (lf 6510223437) (lf 972852292208869384) (lf 6510223437) (lf 6510223437)) (lf 3195149) (lf 1008892084880883740))) (node (node (node (lf 1122439) (lf 1035953265466703912) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 137997836746760) (lf 3154468903) (lf 3154468903)) (node (lf 14832803997) (lf 93463857643562) (lf 14832803997) (lf 14832803997)) (lf 3424633)) (node (node (lf 12013707411) (lf 105560230330420) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 137999715713060) (lf 69823350956091) (lf 69823350956091)) (lf 843817) (lf 9060565044)) (node (node (lf 981871590655615114) (lf 8412697182392592056374) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5973352517) (lf 6124994647185017716744) (lf 5973352517) (lf 5973352517)) (lf 8523800631) (lf 1035953267949748324)) (node (node (lf 15235063971) (lf 9371900858127027437632) (lf 15235063971) (lf 15235063971)) (node (lf 14430134419) (lf 6272613637970259607564) (lf 14430134419) (lf 14430134419)) (lf 3293463) (lf 94561892663336))) (node (node (node (lf 81000833945388945089052676) (lf 94565113954348) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131954281685164) (lf 1130488178797658132) (lf 131954281685164) (lf 131954281685164)) (node (lf 1008926177661403294) (lf 118759604551760) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 85771235426332)) (node (node (lf 117108525670533) (lf 1035945568885194804) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 138000118366250) (lf 35738356162593) (lf 35738356162593)) (lf 69826438324327) (lf 1116992772206690358)) (node (node (lf 990879889489084564) (lf 1008911876090232890) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120410282221763) (lf 7010501413119470108680) (lf 120410282221763) (lf 120410282221763)) (lf 136905708437720) (lf 85765799608348)) (node (node (lf 125355869642884) (lf 8855473095452583051340) (lf 125355869642884) (lf 125355869642884)) (node (lf 9002984002601856041108) (lf 6272613642368306118676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244331) (lf 123151745187880)))) (node (node (node (node (lf 1335435) (lf 1035933474257109032) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 8486529217773582450784) (lf 3288670245) (lf 3288670245)) (node (lf 8120967257) (lf 855785094605422618) (lf 8120967257) (lf 8120967257)) (lf 3424597)) (node (node (lf 1302667) (lf 9150548925446248644652) (lf 1302667) (lf 1302667)) (node (lf 105015642841239) (lf 1130491477735243802) (lf 105015642841239) (lf 105015642841239)) (lf 1876069) (lf 125353386082344)) (node (node (lf 14563860617) (lf 136347495776308) (lf 14563860617) (lf 14563860617)) (node (lf 6778626117) (lf 138004682702958) (lf 6778626117) (lf 6778626117)) (lf 974931) (lf 136348770959418)) (node (node (lf 1564831) (lf 119853881704506) (lf 1564831) (lf 1564831)) (node (lf 1695823) (lf 972878683709308936) (lf 1695823) (lf 1695823)) (lf 3252619) (lf 1035913683047710748))) (node (node (node (lf 13221568645) (lf 1026938369496236072) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 1130496974085505032) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832853195) (lf 855785095410728998) (lf 14832853195) (lf 14832853195)) (lf 3514795)) (node (node (lf 9731940489) (lf 126450682773556) (lf 9731940489) (lf 9731940489)) (node (lf 532539) (lf 1130500274231050272) (lf 532539) (lf 532539)) (lf 135255434215590) (lf 105557411659787)) (node (node (lf 972878685320429704) (lf 864791191127326774) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 5839118407) (lf 5460866824533992112136) (lf 5839118407) (lf 5839118407)) (lf 1859763) (lf 1117009264881107028)) (node (node (lf 12953329809) (lf 131948912394298) (lf 12953329809) (lf 12953329809)) (node (lf 6510223377) (lf 6124985642184786214924) (lf 6510223377) (lf 6510223377)) (lf 3211535) (lf 1080949679992553500))) (node (node (node (lf 79174032212100) (lf 1144039658134208552) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 1130485979237498892) (lf 7449468967) (lf 7449468967)) (node (lf 17114603739) (lf 882809992917844030) (lf 17114603739) (lf 17114603739)) (lf 3187075)) (node (node (lf 14161207443) (lf 954875276826345524) (lf 14161207443) (lf 14161207443)) (node (lf 96114251522628260181950494) (lf 1130496976098770982) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 991333) (lf 136347495333899)) (node (node (lf 18143888236565) (lf 8855446061760190873654) (lf 18143888236565) (lf 18143888236565)) (node (lf 5973254153) (lf 675614716265152520) (lf 5973254153) (lf 5973254153)) (lf 16712130791) (lf 1080990363735162982)) (node (node (lf 12013887651) (lf 9150593972437638709312) (lf 12013887651) (lf 12013887651)) (node (lf 1744981) (lf 828759097855049740) (lf 1744981) (lf 1744981)) (lf 3277083) (lf 1008900880973791272))) (node (node (node (lf 112711552868493) (lf 918828887084318764) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 1130507970007253012) (lf 3959873587) (lf 3959873587)) (node (lf 1144034166482518174) (lf 7969903274725300846660) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 85771235573788)) (node (node (lf 10256777031044682629126) (lf 1117012562409111604) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691323553) (lf 1130534359763107882) (lf 106115691323553) (lf 106115691323553)) (lf 140203907735783) (lf 116553870163979)) (node (node (lf 1302559) (lf 1080969471201902650) (lf 1302559) (lf 1302559)) (node (lf 981897982089117834) (lf 828753600028393480) (lf 981897982089117834) (lf 981897982089117834)) (lf 2089211) (lf 1035913683047612444)) (node (node (lf 56628540137507) (lf 8265105231896812109908) (lf 56628540137507) (lf 56628540137507)) (node (lf 48934106488855) (lf 81369229738004) (lf 48934106488855) (lf 48934106488855)) (lf 3211569) (lf 131948911951912))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144014369366392872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100066766635142) (lf 8855419056655101018196) (lf 100066766635142) (lf 100066766635142)) (node (lf 1108004270019068054) (lf 747680006884605974) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3522871)) (node (node (lf 6346382602072256233604) (lf 1080958476085575724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 1130493676490096662) (lf 1499191) (lf 1499191)) (lf 15101305049) (lf 94567328481320)) (node (node (lf 14429905047) (lf 1080987063388209204) (lf 14429905047) (lf 14429905047)) (node (lf 106115221553312) (lf 1130514568956166192) (lf 106115221553312) (lf 106115221553312)) (lf 139654017630414) (lf 119856096297018)) (node (node (lf 4228112411) (lf 112157300195386) (lf 4228112411) (lf 4228112411)) (node (lf 44535388872717) (lf 747672310303211528) (lf 44535388872717) (lf 44535388872717)) (lf 2089087) (lf 7084324429206577840156))) (node (node (node (lf 7158066364012550996100) (lf 1008918473160097832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 9150666049822886068324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101272279) (lf 882806692772347936) (lf 15101272279) (lf 15101272279)) (lf 3424599)) (node (node (lf 927828394321723526) (lf 100059450884148) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9076653869361651925142) (lf 138001058578458) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 134155788124324) (lf 131950724382760)) (node (node (lf 12416360585) (lf 918834384642457654) (lf 12416360585) (lf 12416360585)) (node (lf 125908377247941) (lf 1130534361105285182) (lf 125908377247941) (lf 125908377247941)) (lf 2007267) (lf 1035933476472012864)) (node (node (lf 87046201075363972919820304) (lf 1080987063388209210) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7449731147) (lf 8781505937789120135176) (lf 7449731147) (lf 7449731147)) (lf 3383707) (lf 819740897981153308))) (node (node (node (lf 13221666949) (lf 1026940568519524392) (lf 13221666949) (lf 13221666949)) (node (lf 96768634470540) (lf 1130507969201946632) (lf 96768634470540) (lf 96768634470540)) (node (lf 14832853205) (lf 1071957877524906022) (lf 14832853205) (lf 14832853205)) (lf 3342703)) (node (node (lf 11879587985) (lf 918839882200645684) (lf 11879587985) (lf 11879587985)) (node (lf 532525) (lf 137999447359520) (lf 532525) (lf 532525)) (lf 843877) (lf 117653515960331)) (node (node (lf 85231410240267290920763402) (lf 8486421108292781178934) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294601) (lf 630578719320277000) (lf 4765294601) (lf 4765294601)) (lf 2007253) (lf 1117010364392734806)) (node (node (lf 1335331) (lf 8265060184905422045248) (lf 1335331) (lf 1335331)) (node (lf 5839151171) (lf 666609716033650700) (lf 5839151171) (lf 5839151171)) (lf 3178773) (lf 8486421093999130017820))) (node (node (node (lf 614411) (lf 1117024657037197352) (lf 614411) (lf 614411)) (node (lf 91882494649641645491191824) (lf 138001058463756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 17114603679) (lf 107764488126532) (lf 17114603679) (lf 17114603679)) (lf 3408255)) (node (node (lf 10182981046450943836164) (lf 1117004865827602484) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565935550622) (lf 1130514568285077542) (lf 105565935550622) (lf 105565935550622)) (lf 925737) (lf 963870384875814966)) (node (node (lf 88521223397525) (lf 1144014369366818870) (lf 88521223397525) (lf 88521223397525)) (node (lf 729097) (lf 6125039683181291503624) (lf 729097) (lf 729097)) (lf 17114783927) (lf 136348770959466)) (node (node (lf 55528894308389) (lf 1116998268758081600) (lf 55528894308389) (lf 55528894308389)) (node (lf 119311307530437) (lf 76971183226892) (lf 119311307530437) (lf 119311307530437)) (lf 3293473) (lf 100059182432296)))) (node (node (node (node (lf 1335429) (lf 7114014760) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 9150593984532266614870) (lf 26940786663461) (lf 26940786663461)) (node (lf 66526426882133) (lf 82468741365782) (lf 66526426882133) (lf 66526426882133)) (lf 3547567)) (node (node (lf 385055) (lf 7822284272944942678060) (lf 385055) (lf 385055)) (node (lf 11437512780695877238806) (lf 138001058545686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7181492323) (lf 9328607272)) (node (node (lf 10134659209) (lf 1080989262411497524) (lf 10134659209) (lf 10134659209)) (node (lf 13624713411) (lf 138001461477438) (lf 13624713411) (lf 13624713411)) (lf 7583965233) (lf 126450682773515)) (node (node (lf 12819112095) (lf 1035944469373550650) (lf 12819112095) (lf 12819112095)) (node (lf 112713566560397) (lf 7010528434717234380808) (lf 112713566560397) (lf 112713566560397)) (lf 17114783983) (lf 85765799706652))) (node (node (node (lf 2483101701) (lf 1117004865827602472) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 1130484879457419272) (lf 94569476931722) (lf 94569476931722)) (node (lf 16711885013) (lf 792723699739787300) (lf 16711885013) (lf 16711885013)) (lf 3473755)) (node (node (lf 5435957261) (lf 105557411708980) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 137999044706330) (lf 136902151184567) (lf 136902151184567)) (lf 6912794663) (lf 94567328546860)) (node (node (lf 14563942537) (lf 100062672142390) (lf 14563942537) (lf 14563942537)) (node (lf 954875284410613892) (lf 16442327110) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023651) (lf 1080976069815566412)) (node (node (lf 12953329823) (lf 125351439925306) (lf 12953329823) (lf 12953329823)) (node (lf 1958095) (lf 7969876220142187741192) (lf 1958095) (lf 1958095)) (lf 3260681) (lf 954848888547131420))) (node (node (node (lf 188423) (lf 1035951066443415592) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 137997836664840) (lf 3288719399) (lf 3288719399)) (node (lf 15101305037) (lf 855785095679164458) (lf 15101305037) (lf 15101305037)) (lf 3252619)) (node (node (lf 1812111379) (lf 1008911876090232884) (lf 1812111379) (lf 1812111379)) (node (lf 368669) (lf 134702523777060) (lf 368669) (lf 368669)) (lf 7584145449) (lf 123154631229492)) (node (node (lf 120407060603027) (lf 9371864823832450269238) (lf 120407060603027) (lf 120407060603027)) (node (lf 729159) (lf 6272559592575707807752) (lf 729159) (lf 729159)) (lf 8121147447) (lf 1080987064931844192)) (node (node (lf 11208532131) (lf 8265096213702441074752) (lf 11208532131) (lf 11208532131)) (node (lf 14295916691) (lf 6272586616372495335436) (lf 14295916691) (lf 14295916691)) (lf 3211543) (lf 1035913683316555804))) (node (node (node (lf 1663115) (lf 1008900880973856812) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 137998105182220) (lf 132503030833297) (lf 132503030833297)) (node (lf 17114521807) (lf 118759604551750) (lf 17114521807) (lf 17114521807)) (lf 9328607239)) (node (node (lf 10537312389) (lf 1080980466318344244) (lf 10537312389) (lf 10537312389)) (node (lf 1581121) (lf 1130500274902138922) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 1035927979182309430)) (node (node (lf 121506840682637) (lf 954868679756480570) (lf 121506840682637) (lf 121506840682637)) (node (lf 99739700883462732043010058) (lf 6125057697579801018376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2039929) (lf 1144050654123114616)) (node (node (lf 94569074278532) (lf 9150539935839179931724) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510330671253) (lf 6272586620770541846548) (lf 121510330671253) (lf 121510330671253)) (lf 3260711) (lf 116553870114856)))) (node (node (node (node (lf 1335431) (lf 954868679756480552) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 1035947768177016922) (lf 3288670247) (lf 3288670247)) (node (lf 6510288981) (lf 6272640667264605274138) (lf 6510288981) (lf 6510288981)) (lf 3178833)) (node (node (lf 1187975) (lf 9371810775139363586092) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 137998776270870) (lf 105015777091735) (lf 105015777091735)) (lf 15504007363) (lf 117656804573224)) (node (node (lf 12416458903) (lf 1080990361923141684) (lf 12416458903) (lf 12416458903)) (node (lf 15235375299) (lf 16443179088) (lf 15235375299) (lf 15235375299)) (lf 16175186096) (lf 9329000506)) (node (node (lf 1302683) (lf 117654858416186) (lf 1302683) (lf 1302683)) (node (lf 120960038027404) (lf 101164197134344) (lf 120960038027404) (lf 120960038027404)) (lf 3187075) (lf 981870486713958428))) (node (node (node (lf 9463472261) (lf 1117009263874179112) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1103472077786349576) (lf 26941055131661) (lf 26941055131661)) (node (lf 190221619183690) (lf 7453250308979743342630) (lf 190221619183690) (lf 190221619183690)) (lf 3408225)) (node (node (lf 3288604689) (lf 119852807700532) (lf 3288604689) (lf 3288604689)) (node (lf 4228341787) (lf 1130493677161185312) (lf 4228341787) (lf 4228341787)) (lf 135255904018658) (lf 100064886702132)) (node (node (lf 972865490509791368) (lf 8043645207327418089526) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1026937276964839556) (lf 1130534361910591562) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2056403) (lf 963886874261880843)) (node (node (lf 106113677893777) (lf 1080990361923141690) (lf 106113677893777) (lf 106113677893777)) (node (lf 7583965261) (lf 1071931485487415304) (lf 7583965261) (lf 7583965261)) (lf 3244301) (lf 1026906483658801180))) (node (node (node (lf 1237127) (lf 125351439925288) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1130522262853320712) (lf 4228243499) (lf 4228243499)) (node (lf 14832738461) (lf 7969903260431649685546) (lf 14832738461) (lf 14832738461)) (lf 3449251)) (node (node (lf 14161191059) (lf 1080969471201902644) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956087) (lf 137999715794980) (lf 69823350956087) (lf 69823350956087)) (lf 8121098341) (lf 9329000500)) (node (node (lf 981870491076804746) (lf 8486484158687564480566) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 663621) (lf 6272568599774962565128) (lf 663621) (lf 663621)) (lf 7986798679) (lf 1117018061242564708)) (node (node (lf 11476983971) (lf 9150566950839874437184) (lf 11476983971) (lf 11476983971)) (node (lf 14698569923) (lf 7010483400919983849484) (lf 14698569923) (lf 14698569923)) (lf 3162395) (lf 864785690750451752))) (node (node (node (lf 81000834017446539126980612) (lf 1116987273641361452) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953275011216) (lf 1130491477332590612) (lf 131953275011216) (lf 131953275011216)) (node (lf 1144037465285902494) (lf 104458973921342) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 85765396856843)) (node (node (lf 954848892909928580) (lf 117654858416180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362477601) (lf 1130514568553513002) (lf 4362477601) (lf 4362477601)) (lf 69826438324303) (lf 1116992772475125814)) (node (node (lf 990879889489084556) (lf 1026926274868150330) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 927853687049044106) (lf 738665110377365512) (lf 927853687049044106) (lf 927853687049044106)) (lf 136905708437688) (lf 864776894657396764)) (node (node (lf 30239321546787) (lf 9371981929517390020684) (lf 30239321546787) (lf 30239321546787)) (node (lf 9003002017000365523092) (lf 7010483405318030360596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260715) (lf 125351036878888)))) (node (node (node (node (lf 1597579) (lf 105560230330408) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 9150612004428334268512) (lf 2751766537) (lf 2751766537)) (node (lf 123709622509781) (lf 972878684917268506) (lf 123709622509781) (lf 123709622509781)) (lf 3473749)) (node (node (lf 1695883) (lf 8412724198492798189612) (lf 1695883) (lf 1695883)) (node (lf 100617327796375) (lf 1130493676758532122) (lf 100617327796375) (lf 100617327796375)) (lf 125909316706469) (lf 125353654517800)) (node (node (lf 14564139159) (lf 139646433312820) (lf 14564139159) (lf 14564139159)) (node (lf 6778691653) (lf 138001460543550) (lf 6778691653) (lf 6778691653)) (lf 811091) (lf 139647305891898)) (node (node (lf 1318945) (lf 1117012562409111610) (lf 1318945) (lf 1318945)) (node (lf 5436465227) (lf 1071957875511640072) (lf 5436465227) (lf 5436465227)) (lf 3260675) (lf 85769020932124))) (node (node (node (lf 10000375941) (lf 1035945568885194792) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 1103478674856214536) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569931) (lf 101166210400294) (lf 14698569931) (lf 14698569931)) (lf 3457383)) (node (node (lf 10805715085) (lf 7114014772) (lf 10805715085) (lf 10805715085)) (node (lf 483381) (lf 138001058627616) (lf 483381) (lf 483381)) (lf 135255904018598) (lf 105562444922932)) (node (node (lf 972878685320413320) (lf 8855301946572114755638) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 6912925767) (lf 5682227753418909384712) (lf 6912925767) (lf 6912925767)) (lf 1728691) (lf 1117009265149542484)) (node (node (lf 15100813457) (lf 136347495776314) (lf 15100813457) (lf 15100813457)) (node (lf 101553901350691461298487312) (lf 6272559594774731063308) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3244303) (lf 1116978477548388380))) (node (node (node (lf 1138699) (lf 126450951569448) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 1130488178260787212) (lf 7449600047) (lf 7449600047)) (node (lf 15101255887) (lf 104465953243198) (lf 15101255887) (lf 15101255887)) (lf 3219847)) (node (node (lf 12013756563) (lf 981896874993221684) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372703) (lf 1130500274633703462) (lf 106115691372703) (lf 106115691372703)) (lf 8120999977) (lf 136348770959412)) (node (node (lf 18143888236557) (lf 9371954895824997842998) (lf 18143888236557) (lf 18143888236557)) (node (lf 565257) (lf 5903651732698609958920) (lf 565257) (lf 565257)) (lf 16712130775) (lf 1117019160485757030)) (node (node (lf 15235113123) (lf 9371954901322555981888) (lf 15235113123) (lf 15235113123)) (node (lf 48933972254741) (lf 882806691430170636) (lf 48933972254741) (lf 48933972254741)) (lf 3178785) (lf 1026915279751708712))) (node (node (node (lf 95118293049477) (lf 981879282807029804) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 1103500665894404116) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 972885277557784644) (lf 1843297) (lf 1843297)) (lf 864776899690758172)) (node (node (lf 84023517546408279781031942) (lf 1144034160575987764) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288670369) (lf 134702523875376) (lf 106115288670369) (lf 106115288670369)) (lf 132507192058063) (lf 116557561364538)) (node (node (lf 2214846491) (lf 1116998268757737530) (lf 2214846491) (lf 2214846491)) (node (lf 1679437) (lf 7010510420318724866056) (lf 1679437) (lf 1679437)) (lf 2056411) (lf 1116978477548240924)) (node (node (lf 88858040197222780681601030) (lf 8412679184486756958292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12618104419557713788998) (lf 5903651740395191353366) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3260721) (lf 136347495333928))))) (node (node (node (node (node (lf 1106053) (lf 105557411708968) (lf 1106053) (lf 1106053)) (node (lf 126455045701766) (lf 9150593983432754987092) (lf 126455045701766) (lf 126455045701766)) (node (lf 1777753) (lf 882806692101259286) (lf 1777753) (lf 1777753)) (lf 3211583)) (node (node (lf 7526974222789667537028) (lf 1116987273641410604) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 30239992635415) (lf 1130494776001740822) (lf 30239992635415) (lf 30239992635415)) (lf 15101304993) (lf 9328558120)) (node (node (lf 118209782145171) (lf 1117015860944044084) (lf 118209782145171) (lf 118209782145171)) (node (lf 4765294659) (lf 134701986218032) (lf 4765294659) (lf 4765294659)) (lf 1974385) (lf 123154631229498)) (node (node (lf 4228112407) (lf 1117004865827602490) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104516) (lf 7969741112153366380552) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 210015244697710) (lf 8412490002516081475612))) (node (node (node (lf 1089541) (lf 1026932871938015272) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 9150666050922397696102) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16711885015) (lf 101165807829024) (lf 16711885015) (lf 16711885015)) (lf 3490135)) (node (node (lf 1140957193) (lf 864791188308672564) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 1130507970409906202) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892455) (lf 136348502523944)) (node (node (lf 14563844233) (lf 981884780365168694) (lf 14563844233) (lf 14563844233)) (node (lf 125907840311429) (lf 134703328395332) (lf 125907840311429) (lf 125907840311429)) (lf 2007251) (lf 1035933476740448320)) (node (node (lf 10625756967207516225552) (lf 1117015860944044090) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7449731143) (lf 882780298453483528) (lf 7449731143) (lf 7449731143)) (lf 3178761) (lf 8486322014807327686684))) (node (node (node (lf 13221798021) (lf 1035947767908483112) (lf 13221798021) (lf 13221798021)) (node (lf 95119165653132) (lf 1103489669972656136) (lf 95119165653132) (lf 95119165653132)) (node (lf 14832853197) (lf 909818389160575014) (lf 14832853197) (lf 14832853197)) (lf 3482023)) (node (node (lf 792721505079361672) (lf 954868679756480564) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 532509) (lf 1130534359092019232) (lf 532509) (lf 532509)) (lf 6913040425) (lf 119852807651339)) (node (node (lf 85232590957989897410068490) (lf 918834386655871030) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5973352519) (lf 630578719991365640) (lf 5973352519) (lf 5973352519)) (lf 2023543) (lf 1117012563684425818)) (node (node (lf 2617548835) (lf 8855355995265201438784) (lf 2617548835) (lf 2617548835)) (node (lf 14430150867) (lf 7969660049559096819724) (lf 14430150867) (lf 14430150867)) (lf 3195157) (lf 9150539909450900865052))) (node (node (node (lf 1155211) (lf 94561892728876) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491159056) (lf 1130507969470382092) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 17114554583) (lf 909834889216999492) (lf 17114554583) (lf 17114554583)) (lf 3441023)) (node (node (lf 10537312403) (lf 1008922871206674484) (lf 10537312403) (lf 10537312403)) (node (lf 139650863194294) (lf 137999850012710) (lf 139650863194294) (lf 139650863194294)) (lf 991273) (lf 1008906381149601846)) (node (node (lf 88521223397517) (lf 9372026953419035902006) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663051) (lf 6272613635771236352008) (lf 1663051) (lf 1663051)) (lf 16577781975) (lf 139647305891946)) (node (node (lf 55528894341157) (lf 1144019866924957760) (lf 55528894341157) (lf 55528894341157)) (node (lf 117112149942421) (lf 5682272796012252938260) (lf 117112149942421) (lf 117112149942421)) (lf 3162407) (lf 3892740136)))) (node (node (node (node (lf 1597573) (lf 131948912001064) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 8855464093750886432854) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510288983) (lf 6125039693076896153626) (lf 6510288983) (lf 6510288983)) (lf 3195211)) (node (node (lf 647215) (lf 8412580083304722071596) (lf 647215) (lf 647215)) (node (lf 101717107957927) (lf 1130507970141470742) (lf 101717107957927) (lf 101717107957927)) (lf 15504023779) (lf 105562444922920)) (node (node (lf 12416376981) (lf 1117018059967332404) (lf 12416376981) (lf 12416376981)) (node (lf 14161584323) (lf 134703329247300) (lf 14161584323) (lf 14161584323)) (lf 1974510) (lf 126453166161978)) (node (node (lf 1319071) (lf 116555346772026) (lf 1319071) (lf 1319071)) (node (lf 121509793800333) (lf 765686708141637640) (lf 121509793800333) (lf 121509793800333)) (lf 17114718399) (lf 864776894657495068))) (node (node (node (lf 1409392645) (lf 963886874261880872) (lf 1409392645) (lf 1409392645)) (node (lf 11476942986) (lf 1130485978969063432) (lf 11476942986) (lf 11476942986)) (node (lf 16711950553) (lf 882806693040783396) (lf 16711950553) (lf 16711950553)) (lf 3490139)) (node (node (lf 2214731785) (lf 112155286782004) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 1130522264061280282) (lf 16711622839) (lf 16711622839)) (lf 61029808365639) (lf 94561892663303)) (node (node (lf 14564139169) (lf 1080963973643714614) (lf 14564139169) (lf 14564139169)) (node (lf 1026932878448541828) (lf 16844980294) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023635) (lf 1117004866834595916)) (node (node (lf 10805813393) (lf 1080989262411497530) (lf 10805813393) (lf 10805813393)) (node (lf 6510223439) (lf 909801896486158344) (lf 6510223439) (lf 6510223439)) (lf 3293449) (lf 963856087936090140))) (node (node (node (lf 319495) (lf 1080987063388209192) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1130514566271811592) (lf 4228259887) (lf 4228259887)) (node (lf 15101304989) (lf 101166478917674) (lf 15101304989) (lf 15101304989)) (lf 3375481)) (node (node (lf 1812127763) (lf 1026926274868150324) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 138001058660388) (lf 1564735) (lf 1564735)) (lf 991335) (lf 126452897726516)) (node (node (lf 711654513434574986) (lf 8043744286519220420662) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5973270537) (lf 666607516339306504) (lf 5973270537) (lf 5973270537)) (lf 8523800679) (lf 1117015861950873696)) (node (node (lf 11476967587) (lf 954868681233039424) (lf 11476967587) (lf 11476967587)) (node (lf 14698602707) (lf 7010456379322219577356) (lf 14698602707) (lf 14698602707)) (lf 3227927) (lf 1080949679992946716))) (node (node (node (lf 1155085) (lf 1026915279751774252) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 1130522263121756172) (lf 132504104607889) (lf 132504104607889)) (node (lf 17114521759) (lf 130854232637510) (lf 17114521759) (lf 17114521759)) (lf 112159246352395)) (node (node (lf 14295474325) (lf 1117009263874179124) (lf 14295474325) (lf 14295474325)) (node (lf 4362592305) (lf 138001058709546) (lf 4362592305) (lf 4362592305)) (lf 69826572574827) (lf 100064887128118)) (node (node (lf 121506572181645) (lf 963875879145439290) (lf 121506572181645) (lf 121506572181645)) (node (lf 113813212455107) (lf 6272631650169745866760) (lf 113813212455107) (lf 113813212455107)) (lf 206716307161176) (lf 774704900767809564)) (node (node (lf 125355869642914) (lf 8486511192379956658252) (lf 125355869642914) (lf 125355869642914)) (node (lf 9003002018649834406084) (lf 7010456383720266088468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3309863) (lf 117653515960360)))) (node (node (node (node (lf 1597575) (lf 1008911876090232872) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 8855473103149164445786) (lf 2751782921) (lf 2751782921)) (node (lf 66526963769429) (lf 747682205236772890) (lf 66526963769429) (lf 66526963769429)) (lf 3375445)) (node (node (lf 1302673) (lf 8412634126500250615852) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 1130522263792844822) (lf 101717107859607) (lf 101717107859607)) (lf 15504007331) (lf 117657073008680)) (node (node (lf 14563942551) (lf 1117019159478976564) (lf 14563942551) (lf 14563942551)) (node (lf 1613893) (lf 16845832272) (lf 1613893) (lf 1613893)) (lf 1974448) (lf 131950724382778)) (node (node (lf 12819095703) (lf 1117010363385823290) (lf 12819095703) (lf 12819095703)) (node (lf 990904631520952460) (lf 909828288926007304) (lf 990904631520952460) (lf 990904631520952460)) (lf 3195139) (lf 1008892084880834588))) (node (node (node (lf 10000343173) (lf 981902372551442472) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 1130493675550572552) (lf 24741897609229) (lf 24741897609229)) (node (lf 190221619183642) (lf 765703201487142950) (lf 190221619183642) (lf 190221619183642)) (lf 3440993)) (node (node (lf 5436088337) (lf 123151745237044) (lf 5436088337) (lf 5436088337)) (node (lf 3959775259) (lf 1130494776672829472) (lf 3959775259) (lf 3959775259)) (lf 1108016365720846502) (lf 3892740107)) (node (node (lf 972878685320429716) (lf 8265006136212335362102) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 5302181955) (lf 134704670638160) (lf 5302181955) (lf 5302181955)) (lf 2056371) (lf 1008922873824018516)) (node (node (lf 123705863938193) (lf 1117019159478976570) (lf 123705863938193) (lf 123705863938193)) (node (lf 62128917192781) (lf 909801896888844296) (lf 62128917192781) (lf 62128917192781)) (lf 3260685) (lf 1035913683047759900))) (node (node (node (lf 1368199) (lf 1080989262411497512) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 1130534357481406472) (lf 7449468971) (lf 7449468971)) (node (lf 8265136760400524181660) (lf 101166881570864) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3506553)) (node (node (lf 10403111059) (lf 1116998268757737524) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705591) (lf 1103500666968145956) (lf 69823216705591) (lf 69823216705591)) (lf 925797) (lf 131950724382772)) (node (node (lf 981871590588432522) (lf 9371927874227233570870) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5436383241) (lf 675614715594063880) (lf 5436383241) (lf 5436383241)) (lf 7986667575) (lf 1144039659006836836)) (node (node (lf 12013854883) (lf 9371927879724791709760) (lf 12013854883) (lf 12013854883)) (node (lf 14698569875) (lf 6272640659568023879692) (lf 14698569875) (lf 14698569875)) (lf 3195163) (lf 954857684640038952))) (node (node (node (lf 95118293082253) (lf 1144008871808237612) (lf 95118293082253) (lf 95118293082253)) (node (lf 131954281685136) (lf 1103472078591655956) (lf 131954281685136) (lf 131954281685136)) (node (lf 1144037465285836958) (lf 107757508804676) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 85771235524636)) (node (node (lf 1237015) (lf 1117010363385823284) (lf 1237015) (lf 1237015)) (node (lf 106115691389105) (lf 138000118448170) (lf 106115691389105) (lf 106115691389105)) (lf 110621361578709332567638062) (lf 105557411708939)) (node (node (lf 990878240020267148) (lf 1035933474257109050) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 981897982156300426) (lf 738665111048454152) (lf 981897982156300426) (lf 981897982156300426)) (lf 1121531563521802424) (lf 963856087935942684)) (node (node (lf 56628540153895) (lf 9150666036628746534988) (lf 56628540153895) (lf 56628540153895)) (node (lf 9003002018649834291348) (lf 6272640663966070390804) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3309867) (lf 126450682724392)))) (node (node (node (node (lf 1335443) (lf 1080969471201902632) (lf 1335443) (lf 1335443)) (node (lf 3288670217) (lf 8855473106447699329120) (lf 3288670217) (lf 3288670217)) (node (lf 136903762043093) (lf 84667764621338) (lf 136903762043093) (lf 136903762043093)) (lf 3490133)) (node (node (lf 1302663) (lf 8486529189186280128556) (lf 1302663) (lf 1302663)) (node (lf 105015642742935) (lf 1130494776270176282) (lf 105015642742935) (lf 105015642742935)) (lf 134155788370116) (lf 126452897726504)) (node (node (lf 10805747849) (lf 1117024657037197364) (lf 10805747849) (lf 10805747849)) (node (lf 55531042086981) (lf 1130514569895690302) (lf 55531042086981) (lf 55531042086981)) (lf 1666396739890462770) (lf 954868683447631936)) (node (node (lf 53330676293661) (lf 1144034160575987770) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436465223) (lf 855758700689211400) (lf 5436465223) (lf 5436465223)) (lf 3285391) (lf 1080949679992504348))) (node (node (node (lf 11074117765) (lf 1080981565829988392) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1130500272620437512) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504347) (lf 909828290939273254) (lf 14698504347) (lf 14698504347)) (lf 3391851)) (node (node (lf 11879456909) (lf 131948912001076) (lf 11879456909) (lf 11879456909)) (node (lf 483373) (lf 1130507970812559392) (lf 483373) (lf 483373)) (lf 1108016365720846502) (lf 112159514787892)) (node (node (lf 1269787) (lf 9150449851752004452406) (lf 1269787) (lf 1269787)) (node (lf 5436399685) (lf 5903588682303826657288) (lf 5436399685) (lf 5436399685)) (lf 9224480056518695862450) (lf 1026938371845161046)) (node (node (lf 15101075617) (lf 139646433312826) (lf 15101075617) (lf 15101075617)) (node (lf 5839167571) (lf 828743704692031500) (lf 5839167571) (lf 5839167571)) (lf 3260687) (lf 1144000075715264540))) (node (node (node (lf 106507) (lf 1080990361923141672) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 1130491476795719692) (lf 1450033) (lf 1450033)) (node (lf 17114603735) (lf 909831590682116158) (lf 17114603735) (lf 17114603735)) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 1026932871938015284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117047) (lf 138001058676774) (lf 140200686117047) (lf 140200686117047)) (lf 827433) (lf 100064886734902)) (node (node (lf 15944730714125) (lf 1035927976967716918) (lf 15944730714125) (lf 15944730714125)) (node (lf 729169) (lf 6051225685288554807304) (lf 729169) (lf 729169)) (lf 16712130743) (lf 1117019160754192486)) (node (node (lf 1351717) (lf 8486529200181396406336) (lf 1351717) (lf 1351717)) (node (lf 1531272257522516036) (lf 909828289194442764) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211553) (lf 1035922479140667432))) (node (node (node (lf 112710479093893) (lf 1008900880973905964) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 1130534358286712852) (lf 12282388627) (lf 12282388627)) (node (lf 53332287299617) (lf 1071967769371164742) (lf 53332287299617) (lf 53332287299617)) (lf 1008892087498440732)) (node (node (lf 12282159251) (lf 1026943867054456884) (lf 12282159251) (lf 12282159251)) (node (lf 106115624272048) (lf 138001058758704) (lf 106115624272048) (lf 106115624272048)) (lf 140203907735759) (lf 117653516009483)) (node (node (lf 2214846487) (lf 1144019866924613690) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921925) (lf 7231871349203642138632) (lf 44535388921925) (lf 44535388921925)) (lf 2056413) (lf 1144000075715117084)) (node (node (lf 88859811084653856798556166) (lf 9150548947436481200212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103367511405016791359471638) (lf 6125012669280108625942) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3309873) (lf 139646432870440))))))
set_option maxRecDepth 524288 in
private def p19220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ec29b852b031a17f415382ea9a472b942588b2a9a4319742d94ced99da098a68fc03f010934662f48d178cba17c20f9c04f03e5344e0be815d012201cc67dc5b90cb616c267cc067006a021267ac57b137213bc4d94cf38afe044c086817299d715fc01a803702ed33661d283a71655334e2de809094cb013c0288ae283e7072c0ff41c180d207ca0b5c16b1a2233dc6758aef19d615ec0e083051a29070667981fd02d633ac688857b031a0ba4175829f03822992359c0b90742334a2ffc5ff01210706546805719ea060c0e0459599b20e8452941c1809a02ac11a82ed04ae018c35981c1014a0e6c04885b90b2a17e46528264838315f42bd8099038211da359c06d0d6613a45894cf5954a06c46824cf395fe33ae2bd829319c5339e66680908b3f167c0484ce18c9a173a4f0c57b13d2278c27989e0999b173c32685bc8b3f167c2df416b999a05aa66cc25104c2294c669c0910a1617fe2e082650b4316842ff4ccd839a015c299852b096a081a2cdc06100c62a82130c0b90162294a0b5c067011a015c0fe857b03360ba417582ed05260a7c1308305014a346c2cd816b15de2a3457f8aa504ae060c030839b009a33bc05c8b1682d72bfc6668ace807b019c0b5803c999b08cc57745e78cb6172a2cdc57b05d60a4c2f380350b3532962858b168bdb015c14982048bb7190c2ed45e780ce0234121857b05d20bac1498261060a06c4042459b959e2bfc10c8a4284c315ec04b80bd19b107f62f68d1300ce09840458cf9048602360ea822e8117098456c8aeb0422098456c8aeb038e013c2f682310af607f4045808d02f633d45638d0716160bac174828505da32920fec26115b22bac0e3804f1a26019c67085ed0af6166c585823d15f6018c12985e703360bac174828505ee07f42f5864d19ce16f4052839b0121179e2cd8b0b1a0e33ac563459f8b3e174407c459b84c22b6457581c71a26019c2f6823104be090c117801f19fa2ac403085e70b3602d456385fd1635179e6898067045e0054670839b033602922cdc24d009e15ec0488cef0b7a0bb42cd82e70bd60a140fe42618336344c2f682411616346452b8cfb04c2084c6668aea84c3344c68b8ac71a362ac467d82851a32295c02585ed04822c2c11f8afb049609842ca85cb0bce33cc575829f1532334c68ec18301f1098668985ed04822c2c68c8a57016208fc57d824b046215ec2fc826105da0ba268dc1671a0933ee68b8ac70af633ec1734d199a2e2b1c0958b1a994b098465281fc9a2f067468985ed048215ec17582e905560c1267cc57b033633e41744d138af6344c68ac19b05d1344e2f68cf91a2309141248d0d80d63432670c5ed0af6024c04b82e904d233841228d0f849234360e7822e99c317b404b857b05d209a458582ed19c2026404982310afa01ec05e80bb06ee2ce4563830514ae2cd467a829300960194575824d04260e7a685c5d71a1319742dd4d07831a15ec17d82e88bdb17b458d4d058afa340e034815299d333a40ae806714e134062bd82ea99cf14dc295805500ae0a9c67345ed8af617f42f68b0b05ee33fe17487e1812e09c22fec57b031a0be417445ed99ee2bec3f0823315b208d4538803f00ce092c2be8ac719ea33fc52b85fd02b2021404b8ce102a60a1414a829315622a6457580cf039617b22fec19b0496018c2bd82eb05d20a4c17685fd15d533fe01f80670afe02ec0f68085003e04940b98cfd832633422fec213016a33d402781a10bba178c2ca859f0b7217f4048826707622ce22f6c04f042603e40fe85d10c8617b22e3c65d0b8d33ee17c8b1a99f30bdc58d4cf780d608aa669c0c9019e334a678c12b14ad18fe332865f0c7d17be2f780910b4217020f9c57d19e107be0f7800d03e533d60bd857d02fa05fc5588a9900d233c2679c1cb03f933c606b815699df0984676c0910bf2196c2dc439f817209842fc85950b7202441cf8b3099d702dc59c4ce982b2056c0ae8a7f14e200f601e808499cf15ec04f82ea8fc31f84672c57b19c7066c1754ce18af6337e04b82ea99bb015c66dc1cd04091f863f0852b0a460abc2ba4cd9860a0ba23f0ccd909c2139c28787e099b314cc29587e309a6228c66684b699af003c66ac02303d9334e5588cd18afa333e0348156999b0a4c58d46578af6141405182e883b313ec2c841d783ae076429f407988aa01e22d1c3e10c3e15bc2d186568b4b16943304ccb820a0a9a664c0e10269331e2a4858a8b4b1694327856e998b155419e83fc998715242b74cc1993e009265fc4810c32197c31a4cbd835e03bc0b94cbb8a8a0f1c210845301de0fc265cc3c107c132de2238582996b157421385728c37195430d4cb3818a09c22b9c5410ae532c61fe86170c43198c3104caf84de029203cc1b500f205d224fc543093d32b62058cab877e0f7a654c00b00420cb2653cca717720d245d94ca786be0d345d84ca58bce196c2fc4ca38af6160a650c6430ba1327e0e881d30a7d327603683a906f5326e2878c99875a029264bc44d072932560c78472877b0e741de4c93804203d2648c44d073115e62a08578991f15ec4df447580a6030c02d447188ea028c2384c8d8a6a149c645c4550b05322622685828b1316243278c878cc61982642c5390a5e081425d43cd8a9a15ba1e5c3cb079a0092641c3c30869) (ReplayFast.packedGroup 6 0xb4c4004d09831e2a6a4abc57d0af6255c16882d5133d24d62be857b126a275c16b89709a03012c107802d00b10b6615c82d899f7026c0e281cb1aa9323e25d8504955f2bec11d8ad89543097457d4a9785e6099a4abc57d0af6255c169892694e72c041448a8a8bb3033c0c1806305720a240a2862919c217624f2c93b12f1273e00280911a12165a4d7c9af156108ee0e7823a935f0ae457d49ad839e09124d1c067047a08aa4cdccfb0121265601f823f039e07b24c7c65d12cb16ec04848a9857202446858144901b2bb415c8b00811b01ac046423b80d608ec1164713839a17b2335c2bd135d19862d585b48c53033c07c46198572088a2fac0c503123344009801f038201a429b852b1a0e17d4154460387820f7a2fac277014a081c2e8c4fd0a1d172e66880d102f110de21b88bc8aa70afc45e44378576234a149c04b015e05fc0d080f9044b33842f0411f844a29cc29585350526049c08f810d0787101414bc57f0afa15ec2458470852728c4149822514e604a45524225954a089414ac12b025e28c4149c365155d08965528153153608940c08d27052a2a9a112c3c3154615fc0708173154a054c155843714b20a3454e80bf00ce0a141498aa70aa60a5c540808d04e2013469c8aa10b3608c42e882550392190c112455382a62a94155880d153e2594107811914610a4e1e18aa30afe03840b98aa502a60aac21b8a59051a2a7405f828505260a5454f8a8104e2013c0e38d39046208f42e88aa10b36190c12982258bea089221bc7c105761ee21e1c57f01c205cc1e1879d057a1ee21e1ca9b0afe03840a98aa5055620342918535086e0fc41e182f3154e0a4c10a8a9e87870f0c469443781c2296454d80b502a62a9415782ab050a203408e81311502349c518804d1a72086410985cb153a2a7c32d803f052607342fc8aa703da093c179823104ca13844f243c381c6273a146c067017e090468f427b836205ca12fc00b006a05e40aa415382a609ec0a9825f0af60b5c6b0415384be24ec4f382cf086e054c540828d021e042c180428d886e054c540825f1276279c2bf85230afa14ac2bd853514e60a344d1847108020fc45578aad131e11fc20b8a9b137a04542bb428d8afe148c29a828d131e10ac1f8428d8afe06fc0b987b901c622f20a9c7150afa054c680892d191e154c2bf85230a6a0a341f88603078626f2301c57d0af6107c2148470851b070421b825f1276279c167880d0afe263c1468d5b117a06c4158830302f226f43018407082e122c4d14603952e04c4517820f150a09041648882851b263c45e8437125a323c2a9825f1276279c13c828d1ab6180c1588663137a193c454856e886f24b464785530e2a15f44cd825f1276279c16786190cc20ac44de86290cd60f0c4c783c1115210dc2b743c38afa266c2bf85230a6a0fc465d8407132a15bc1e184378ca20a2c21b466b8e2a15f40a9c19502a518a612f893b13ce0b3c30c8715125a19843148303117a0a24389880d0afe148c29a8a9f14e605cc66d87b9040a2a7452c80e3001a079405f898f135a021c19283f48c530ac44de87150afe148c2be8535035a06c40df812f02a6268c1f88629155d19862be8aa50cd60c0230cc25f0e2a24ec4f382cf0afa18644de82b1154a34fc180461984be24b464785531276279c30c88a90cc2263a454c4070afe105c4d181bf09151866070857d133615bc328865f0c32198465c898e8cc303bc45e82cb0f71097e406825f0cc222a45534d3d8366122a454c57d0e2a06540ab801f125a1c4c10288a89a030344567c19519a122a6299852b15c207dc25d89b28cc3097c45e857b05ce19846a688a8959712dc4d948a98afa15fc291857b0a6a2a9453982f902e61ee4071898f07e210ac21084708cc3350469e8aa48c53105c4c746058cc2193a12fc25f04f70af4454425f8576181412f8b0d1a02064c552425f8af6097c175819b04bf09ec553825f16020bf40ca80690afa055c0a9857f003e002c068862903d9097e034857d04be0c0c335c1890362054a314c24102f109ee15d827b0c0b0af4469428b8cbe18a213dcd630aa609ec4068605051608541088acf15a20bdc56546058aa61814306866b0b15358e2bd8d61857a2472329c6550ca5357e55381c1151d35766838d109ab72a340e08aa49ab3197c30c480d901a0af43fc4d55845e2bc249dc2ed127635546474d578a1626ea4f3c93b12f1259654f8aa70a6e14ac54082a9051224b449dc57b12760b4416b89e6927715ec4b282d31275355616a892c9aa715442c54d51963e0e945924d4f80d208aa6a6c19305d534fe0c480d102ad07060c881c0807b02f401e46618cc61984663416b82d634fa6a4caa109d22aaa0b5c25f1a9205ac69e821515bd352e1d685049a93097c6a24d478af6350a6a2c57b075a350e28b85009a83034467e4d3f8fa60af43e84a75857a1e0a52cca751a7e29640ad8a5c9a7f05840ae8a7294eb29d454d815f14bd34ee2bd8d3a9a7b15ec0cd8d3b85d60aac1744d279a4e2a040be8a829a7303e406780cb14e534de1d383a1165d34d60e584b1040134ce05880ab145534c61068213146d34be2f085ab8c9a16aa692c04f0426349207ec04d0122333407e4d2d825628e2695c0b9012134a605a80b11465349e0bf81831535349601580588bfb)) (q (ReplayFast.packedGroup 6 0x1f0c08f8ab10476268c11583a5153a297411880310f8a0f0c0548d088f8b0e0455647c38146323a3d3caa10bb329140958b0c896313a44f2425d809e17620ffc57d125a249c1b4892481ef018403a817b014629946478cd904ba07fc58f8ae103fa2c7467d830b01ee2a3c06784b109d22bc4533823b15a200c400285970cba16ec04880a9100912c62958ae10146323c0fe8b1d09622a845228533097e15fc4ab89b302821f34586818f044304940b940f781ee349a0ffc52b00ea028c6478533097e026c29b857b03fe2b9459a8d2303321f220ffc0750146323c12e852b0a6612fc66c8a6500c205ec04d857f0a6e24e4154818f12761f0c110823b134608ac1178175046207143d381ff15c62a1c55b8a6315920c2c067815d006202a4002898f00e107fe1448a9115062a1452d84b1015208440ff47a78f4e2c9425587a78afa24ac4aa81410f4d1f0e2958533097e1f0c3e28ae315b60ae42748d66927714ac29984bf0afe15f45758a9916620a24256892b12aa26bc0a089a302ea1e9a49cc19900e91f261548a93051224ac4af896305720b4c2778af5127235f44b047c585122b2c15c8a888f8734fc0a1c2b91aed01d60a1807513362ac454f8aab154e268c2bf85370a6614ac25f8aa909621f0c1548a8105120e5449d47c380ea2a845188119154901d60a1822100ea299c11d8ad100622b84027899b1aa22c7c030825d00d608bc0e28b1d06161f0c54780cf030600142cb865d0b7602440568b208f872b844cd81fd163a12c42958533097e2a8452281430442299c58f89a30afe0e54590810d02260e040bb8a590f8901d60c28061133609740a185370a6614ac25f87c3055201d45728a93166a348c1448cf280eb15fc4d1839500d608ec1158231045e01840c287c90a5614cc25f8cd914ca07141108075128a251c5318ae715920e04056803115be344c0958ab6928f15fc1ca857b05122a5452d8a910702260c25882d713e925164d182210af624ec4a38a63128a2b9a49dc57d127625524a3c57b09622cbc53489458702251c279894c9277257c1b4894480eb018454c8b3914e22abc59880cf00e91f2666c8a6512751f0e295899b0a6612fc66c8a65028601ac117801f002a08ac11889a3047608842bf8537072a24ec0618119014a0a8c084810d0236044c22e817714b22c6c3e48a6315d22b9c55b847f0f860e0458947c996222af458b8b19096211fc3e4499b82860eb4035822f002a15ec6bd850080eb0c2c0188381015a01d4002898f9a9a16d249dcaa1149e2a8451c8a53146e28ac12c8031070202b41e1c99b00e9050e299852b078635ac08f8185163e2b8457881fd09d212fc58e89570962050c4d943c38a5629fc550853512762914586813102560f0a49dc52b1ad614cc25f8d65023e14dc53f82a9057224ec5728a93166a348c144892a927735946b5811f0a6e14ac53f82a91afe166c15c898f1b0214ac29984bf15962bac274893b15be0bf44bc4acb85122a4454c8d831ac5263e15c8cd914ca36045658aeb15ce263c55b4acb85122a4454c8d8309622b2a6c0c52b0a6612fc496892b09d22bac2568b309acb35ac08f85370a5629fc1548af115b62a241448d3f8a6614ac57984bf1b0233ce15a892a94ff36246b5811f14fe363c089857f0afa15ec23b847b0802122a08fcd3f023d29fe6b58d891b1e044c6c48d6b1b1e29fc08c8b1294ff14ac6b585330b3636246c784bf1afe29fc5708b1d03fa12c427489571366050467987cc94ff0ae453f8ce99aca2cba53fc2b90a5614cc25f8a65073629fc2748d37136619742dd8091016e2adc2588ac094ff0e6c04c8aeb158e072c05b80910b7619742eb85f1044608c46748145019a043453f498f816e263c69b4d8f954214cc2958a39148a293c52b82b909d212fc6b18a4c9b1b2c8405b8abe9b172a8451980b714a536265508a3b15e62bdc1a3811b15f135fe6bf825504a62b826bfcd7f15e1361e1ce8aac9b07360c54c4d85960a2bb42748b0a9b0713a45444d8195f612c456d4d7f84b22b6a50ac0a5017e03140bc495795c207f42be85330a5612fc58e84b1142924d64ab89349a8f0e6c6a34251875a1402045c25d04a2022a6bec26b0455183e32e860e86ef01b41bb4d7b80d608ac6bcc26d0149298e56d89a314c5299e53389a315e133360488ccd01f533d62be837b80da0dea4c2c5070af626fc2788cf513690946128825b15b9260e2bf806f07020e542bd8985131213cc4c14d7789d224b26bac057014935965998b3909d23592538cafb134629c269bc5d70be234da6b2c5330a5635945734d7385e625e2647c5330a5615ec6474d69830a01846b44d37857209540c280611a6d35c61d68b389adf0e745974d6d849e096456e4d6b8af60eb4299852b191d35a6067828901f9359e25489b29acb12fc6b1c4b113652c962548ae283fb07f45924d61805201d26adc23302d5170e2e180909aab0e7459c4d4d8c9a1662550c35106c62cba12bcaa115e2095c5924d49809603ea69fcd49156134e616881a0954309545504d3789d208a41138003059a051266cccd916620e8c59a4d2783322a3a2f7c5b9012109762f7825b04ba2b822f7caeb04b22c920ffc5ef03fd2b2e299852b1595347e69b8090874f0e9c5604d0b846208aa402c18f03362afa400c57b100a) (q (ReplayFast.packedGroup 6 0x2bdc179850b056a25ea10ac57f0afa00dc01a8ceb007629641cb87b10f720da43d5414380023512001c08d154228fc6a284248003000c0008aa102862912001c0031542293c00081428007000401e808d0b36000c0a1c50f018615fc2be852b0af614d413b8301023204c42458075880a11c2001c185011a095c5508a5714760e9427482b90e2234dc32e85bb1b160242000c00116420d2458e400180022ccc1a48b2a800300f42bd83ad0a0202342cd81a7018601d41388215057208a400082670186015c16c803500b5000615c825504620a540c280910b7619742eb85f1044e186400180010392051c1b483c30456050c130422b95aa09045364229875a0134028866d152206646ba41438572095414a81850a0e08a404885b90b76196c32e86150bae17c411386190006051c0a28369033e0ef203ac03d052a02342cd857b075a14040d385230a660bb4180826b00ea128410a82b9045608a40a182d9158a02b452f42d9816e02a45364143818615fc0a14295874635ba133cac504c30d24560422b80a21a2c38486af03c62b4a114c2550186061402b80910b7e190c30482d9050a0814006805a842b023457b834915e5069e5508a530692293203ac0570556336a01ec075007a0a545524075807a2aac03a8aa71ada2a8c54d8aa7153e361c03281a70a1a2ab20d3c0b50302013c04885b90cb617e410a8a96807b00f43d381a684472a840958a44834f00f403a8303157e35140fe8b010a6614ac28884b70a120bd44f04143844233e208fc0530072016a01ecaa10286088c01e80750286144c29b852b0456069c114811f05460bbc652857b12f627a416b893c823f050c5508d2d00c2061403a8d6d007a050c28981a7074a047c1148261025615ec55085370a56294c2858115055228bc144892f05a6259a114c22915fd07fe2bd81ff05a6253208fc075007a050c11581a70a6e14ac08f826705462bbc1b5c2b90961099e289836b034f069c58d422b9ada061403082ed05fe069c1d2822b04520986095806b154228e41308a53009e024428585950b7208c432d822d0bf2073c698826684570bfc0d3851304560dae09582f1954228ec52982b909d2355a115c5130a6614ac6c2880d137612fc4c24229954204ac51f41a7954233c20a1c03d00ea35b40c280610a6e14ac2bd8303034e026c0a18ae5160a2cd4561804f05e602d40cc82a91526279c144892312820ae427a84ef15ea342c2ff4143834e026c03a8303007a14dc29581990552050c11585e9047e08a455b8abb15062ad4144820d10021702114c2310a6e14ac15489351ada0614030857b04520bcc05a89e706d60bc41cd8a87009a17fc27782b512fd0e6e4f3857b009e17fc67784ef041a25041448a8485e32bac56c804f041a33ba114c5370a560aa456e8a7305e217020a1c5370a560aa41818d6d04520e6c55b8ab9158e2a0c1448142873724d40c2806105e602d44f3836b1b06013404885bf0c8618241cd84e915b60a242e0439b830a2bac57d828905b108a66c2880d13c9069e03a803d1ada0614030857d0af608a45728b05166a2b0c02782f3016a0e9c2f4839b08ee069c2f186430b7e347a1cdc39b0d650e9e5828ac305e62cd4181857b15ea0ae44bc897f073f13bc289897a845301d4181803d1ada061403082290c6217a41cf8ab7158e013c1d3806b04562b14118823f0172142c55a820d19d9170615a8922873f35b4179839f15d614cc295851315ce12fc2e0439f816a0bcc0c28061073e0e94359c04f00d608ac118823f0d6633bc1068ad4873f013c05a82f3030a01842be857b073e11dc0d385e30c8616fc6aa8090834f11f40d3439f809e01ac6b8822b046208fc1cf820d15b118c65508a3f0bd200d405d8aa1147e17de029805a8bd301ac687822a845301d4181803d1ada061403085330a56047c2898a65097e17a415c8ce90f9216ec32e85f10452072c69b8aea845308a42748ac705e614344bd45e995f62ae457b82f30b83142c4f044259542295c51d8a3309d20ae46b9411f9ada15ec6c28add15da20345858711137e25e416a8d370cba17a469a8b02807b047c01e42238446293a01ec075007a01ac115822f039e092421280bd002a3262212c075007a15ec21280a31a851096035822b045e073c1248015046235b40c280611542351c1d680a5017628fc5508a39146634a4698804f05e633ba01ec03d023f028c2bd850100ea145a01ecaa1007a293c08f822382562c4a0bdc5bf012100f603a803d02f6047c0958ade82f701d401e8d6d030a01842be857b009e047c1d68477091210940bd82b903961f1411887c3044604ac2fb86310b822c5c3e4c39d1a551f1606081b319f11f0e0958afe884b0eb42be857b08f60fe423b84891ada15fc122839502f60ae42128b0914da08d4441887d06d221ea212c42514de0d1c5344425873a0ae405683811ad221ec11a8113151505ee57b8af9068e2bca08fc57f0afa15ec1d680f788ee11ec212848a807b35b40c28061154228e45298a3b147e013c05c839d0572072c04885bb0b7e197432185d70be218241118231046a08cc5158a3700ce00fc07b803d017a28b404280cd02b2051207bc185154215fc2be857b14660bcc1d6847708f60b642458289080228ba03ac075013605ec07b8aa715562a7c032804f04b2) (ReplayFast.packedGroup 6 0x15ac08282a48c1b18d4240460b89260092304c4470c0f150c2c146018926124401241b7836e06ac05245ff84d6145a2fcc6d1057a1c322fac3bd0c5917ce13585128be3194c2b74439878210e205ec067017a02922f7c00b03d901e622a8079014a019c0ba45ab888e0a5a0d0c1a10b5601c22f5c041010d0b6e15c82da8bd30ddc1bd830d1921178e017804d0152177404685df8bce16c22eec16100e1176622781788baf110c22681510016021a2eac56305b1173e03885ab0345172622885c18a8a160a2dfc4530b0516f603182551151016e02d8c5e8b770f0421a45b9833632622d9c047065916ae69085de85370a8414d853e88eb11d42da459d8b8e03922cccd2f0345165e01480588b2b008c0f8400581f63284002459380460cba2c8c5410b0515de07d85e70b8903f614280fc87e70fcc1d04575819e05f42da85b719c20e9407c81a1050a0bb4172452380e2148c2da416d82da160a188c311061e14fa291c5ab00b1147e1fb84808a17345c3034509808a324a27ac0630c3102360bf808c897f05fc6a444b780be3582258c04303d912962be8c9c80b3012c02c414580c205120a3c061028d01c602f807081f7013407d40f9809a03e21b6c06506d901ce02f80728947195431244a18cbe18421cec64d073911d632685c88883196c2f743798cb60de2212c60d0c010fde31d863887eb18ec31743f38c76189a1f8c63b0c3d0fbe32386408787191c31e43bd8c8e184a1cfc663073d0e9e3058644874b190c2f1439b8cba0e6a1d0c64b0a3d0e7e324851e800b1674002439d8b3200121cdc59700090de62c9800486eb033c0268d1c86d7114c65e41d98af60762044c06701110bce2a184a0840b015c10242f180da0dd2177c06d06f1082602b8208840f015c103420b80ae082a116c06b04590b662bd8590856b15141f842978afa1102084c0550211021e0338086810b019c04242958a861292133c543094509862a283f684bf15141f942578a8a0fba127c54507e908be2a08574845715042bb415180d205420a7c069029d00de1b38036845301ac11742278ab615ca112c03908e9088e5508a5484432a84527421595422932100caa1149107fe5508a3e83832a8451d418b954228e20c3caa1146d06065508a3282cb2a845174163954228b20abcaa1145505565508a3082a702c46924091830a024411281a0827f17cc32685cf0123061402782890c5101d623b8479079e110202dcc3f0512302201bc03719ca000201bc0011a0e14dc2958037054e016c08d8105052d016e0a08037800215ec17b8d148007196c2ea400180ea2c4c00080751619000600081c100ea00dc0c485370a560a94001857d00d2055c009805a8007000409f85370a56070403a82a502a6000c17f80370312346c2bf8155072a058a01bc075006e050202dc01f040900de000803700a6024404b805a8123000401b805300d215fc2be8d0502ae03440bc80bb00b501d60018001154201d40958a4f148a01940c48d0502ca056468d81c1154228fc5178d33145628b4127804d030e00bc04880710b6619742dd87c914a502465508231046a353c51d408d819603e2001c00300ae00040e080690afa14dc295808d0312055c00f8205054a0bf42fa408d8006015c00081c10a6e14ac03a82a5007a081203ac1a7000204c42bf848b0a6a07042be852b0af601d2001c00100d215f4001818902ae007c11780010006070429b852b05522a846bf85d90afa01a40c48157019234140628d1b027e054c0e08091036205540c0808d0afe0e540ff8af5166a2a4c5998a6b00c6061c07c83a1015a339a0c0c57d00d2055c0098c9882c7062c49a415583022a320a0caa11485024617e812b126a2a842bf8a39149e28bc1448369072a0502001c00100062c7c5508a4500d215fc2be8091134608bc00f815502f20494586409180ca2afc09f8d5f02fe07040468d7f164236341ce80910b72196c2ee8b0d02fe2a845228125026229ec591847f02c6068a001c001000611d401bc03700d215fc2be825e83ff24d46c1836902820a2456d84e915d5062e1b4814083030a2456f414183fe24ca089c1951a090236026804f150d000e0e08069154228e45278a33145e09640c08289000500f600f8ace800701940278aa114a6362c1ce80910b7a19342f58003040207140e5822f1475000e55084ad149900060008aa906922ab2000c003161a000c11180008007000c0a080010a6e14ac01e808d0256044c1528d45042a2c6a046c001031600f60a0803d011a35145508a3f149e295c28982f0842b0dac589418b8226062a0a0c03d0002031402b85370a56069c0a08067022604ac152820b031609dc2e881fd831e02920c5c52b0a6a000409684050afa15ec0df8470828304ac062808d00ae14dc2958141048e09d40fe800d0012081410382a50ba2062c05241fd818a08a20a0c0570a6e14ac66d81130549000e01e80011542023451d812b15dd00060018b1f007a023457880011a8a07f42748b01154229142bf857d0a262c8428589bb1432050458682210f9d000e0008303007a02342bd8003160a2b0c57a82f3057225fc4bc8d45073e2cd20a1c1cd03e103de07f80de800700f40008303000602340a1822705720854114857f0afa15ec04b809901ed08a602b805a844f144c5768afb1572)))) (q (q (ReplayFast.packedGroup 6 0x2390c44f037205d238fc41f0e2315742b946e380da01a422286e28dd31acc38d46e387920a5a368c06700d6091a366c009003607b235fc67705122f9c5fe816117911a2e26c86a88cef019c0348c0f17d605845e5465580ce01ac0348bcd182205845f6464b80ce01a432a864b17ea057c5ea46558caa304a2d1c2bd0d9901e603c85a3056f0b04088c2bd0ced01e62d180190136042408886d10d161b8c3458019013604440848cbb0b460274008806700d20b940d880790dd205d422482b68d6b0af435a42b7857a1b0c35f86cd0d92105c36a806d00d601a41b48c55056e3082386c417057a1b0a371c6e30e1306c418046e38e1232ec03580690dd21b8c62682b718351ba60338069089e06cc0ba46e38dd2105c38f82d10dc51ba639082d10dd11c260358069183a314415c8c608da3019c0348115021e05c2345c0190136044408485a30da206c408a868b0e0b0aec39446d18032026c088810900ce01a40b8810f0d161ace15e86dc8b47006404d81090cb619ec08886b3021e168c345871a8b47196c33d801901361acc08580e1021232ec37e86df00ce01a42a681750892113c38287070782105c2d146b38cb619ec033806902e206c4357c6f905861ae2345c55d0455044603380690222045c0b8466d81c61ae2331c55d084e08aa32dc2cb0d7119565f78161179d192e0ad815d178119260ea82068c8f0104044464390620c6c41141db83b6077429f4641839a081a0e3c04f038e0de2316c0c505fa09c20fec0c503f91466014838100e5120e0268ccc87ef011c01241918ad214fa06bc19101ae04221fac4810c6a35641a183e287df0fd4334862d07de13bc27585190b0d0e7e22a808302f1065e0cb819d833a1ff426c890e833b138c26a87f4832f247c3fd84dd121901f62ac855f073e067416082bd057e0fdc24181970f2e01f44364483857a0b0415d85210a561e3c1f088cc87ef15642af839f033a0aec16082bd057e120c2ae855b0a4214ac32188c90f1e229c16b8d530cca19a46ac828b07ee160c22984550892231c46286411195190e15f82bd05820ac432386430f01191e15882c1057a01f43cd8647060a192417f464784d61e7c26687708907236443b807d0f4506761cf855f0ab2120c32582cb0592191c0ce87bf00fa2222325c5590abe0e7c24181971186067445b4197856210bc0df81370602065c175464789060e7c2af85590596191c03e868b0f65191e16482cb0cda1e0c2a3c42f0c89067624182b1073e157c2ac854705960b240ce87830c8706c418082eb012e064c0cb817302e204cc22a8035011106762a382cb09060ac42ad839f0c86157c2ae855900fa1ebc323830505fe067416786550cc5191e3d2826b0f761dcc10584f103ee31141d685028a8f120c158855b073e190c2af855d0ab222cc27985470f1a0b34433864b0c8e0bfa325c78d059a219c32383050c9306b4175464784d622fc26687e68a8f06c418082cf1aa619943348d5905160fdc2a344f38a4218c2241c55f0aba1564290852b0c92120c16382c30f1a22cc45282d509e622dc6a986650cd2356414583f70b06151e2298455089222c44578641116913ce24182c3058e192c3c644838ab20e7c32488ad09e6120c4b944f385961ea42ae896f0ab6190c2a385210a5613cc2c386650cd2356414583f70c8e160a279c4f312f1191e2298455089225b44b589710c830efc20483df19060dfc2404483890622b2257cc870b0d120e165864b0f510f862278582873f156432d84830c9203842af855d0a4214ac1cf88b3114a22b416a82c70f1a03bc2c188b1089e191c45b439f8ab2196c24186490c8203842af855d0a8e148429582cb05861ea4491896f01de09e44b68583077e113c4b983e10812185c6438621073e161c25783fc8c9325fc16188c28907157c2ac82b10c92120a336c8b7059221fa241c2b10cb603842ae85590cda0b2c3d787bf0d161ecc24186638cc61eb2345c2b10cbd19b6158865b01c215742ac88c31166197445884830cbe22da32ec2b10cc5196e32d82b10cba198e21685788cbb196c15882bd058203842af855d0ab219743d187930f161e4416b86470f2e197e21785788cbb196c158855f0ab2192232dc2bd05820aec070855f0aba1564453878f11b2232416b80ef118e191c466864b885e113c69e44838c8e10241f082cf1ab20c0431a819d09050f861df840907c1191e1df86468c83157c2ac855b0c96190232ac4091aa6120c326c3f70cd1192e15e82c1057623443cd82b10c9306c467183008c8f10246a983e10c36199a320c55b11760b2c16187b712ee0ac4320855b0aba264c2ac89b901c2151c0d880ef0602263416783bf07c2185c643858a8c83156c20386411176268416582c30f6e25dc322c1b1089e122a321c55f0ab222ec16582c905861edc440897700fb06c41588301060a09a41758193032e05c4099807d0bed190632189b7082e10444c6899319761902321c4070aba264c204898d0c8603bc32046438a5e0ad4229864191760b2c3db463d8896160a31dc44b04ad18e62af822e8c6314ac2c1462f8a72127a19ac2b104550cae195800f066918a6020838d0c4f0c341964625888a0f2415a461f877e35641ef46198792093a30ac0c5031e326a187c53905e6127c023830f0659184e1e382b48c23) (ReplayFast.packedGroup 6 0x2eac307c59f0b870484245459f802e001c1f6844d065913e60298b9517360d1c5cc447f85ca2e7a1f9c59f17650e36029838d03fd0f1600b80070a8a150c198436d87ea09641b68053090a04a40a08a410b050eee6ad81c0871b028402b8053002e33d401bc03704410db61fa836d06ae0c5c1dd436d954209641fa8017000e1214094842b078a181c1984259871a0ff43a78259099e1d2a12cc4f906da0e341fa825907fa014c1f9812906862e4a1f9c74f07d611fc218425987fa005c003812907e60fac21882590661083e1078c30877704a41dd459f86862eb227cc053194e0d441b6447f899e11fa1b6c38d07ea170c2cf83fd0e9e014c39b841909f2014c094836c8b870e341fe874f07ea167c39b8419190204a4635459f871a0fd4077867f05961b2a2b1c28918e913e65d984b986c60d9464043f580a60fd45a7836317f50fd61a883f488471574211857288ff136c3a582590e910fd6029869116a10e36029847d02a20e345a8847f08fa0e3402983f5172a04a45d9447f88fa0ff41c680a1013e015c029840708361054207847f0e761d143ae85630d9e11dc2b586250de60fd45c081f70d4d0fd61fe84b907e913de1a18baa87eb0fd41c6815100a604a45dc43f580a60e340a88b9b00ae2dec1fe8017000e0d0c2568b9307d610c4198825907ea1ce225ec48f05e512e620d84150e7603bc36c82cb0d0511fe20d8415081e1d1439d85670d9d0e3623f838d02a20d441b28129190111fe1a8815117f511d625e852d09710fce1ae83c586a231921ddcc6b074f0d14634438d82a20d44635415180a60d240a8836d86c62e5212dc16108e909662b3869a82a30d8c1a483b307fa014c0a884070836105423f840f0e5e1d1439d8b6908a2048430941518de20ee41d9834900a6054402b8b8100aa2d5c1d783bb07fa028404f8049002e2ecc094812f169e2da4065817f0cde0fe4218847308f210cc1e484450b0a093c12c859f19a625942e182870512183c1d38b9f0b1e2ed427b84f9091a07ec1f983c5073a0db40178baf168a0e34178425980ae014c5c0825b04b22ed42c78b9e8cdf014c02a8b5702fe032c02b8b81013e120c12d8259049a2ed45cf8b910b1e0bdc174415180a6292c03280610cde2ebc5b1843f02a11c1e04183988e03163c28746b58ac21ad20a8c09f0026322c0a845638ac61b3a378c0a1013e15ec2be84768daf1b5c5a58b3b02ba2d2236bc6d7167e057c5ae46d782c2056c59e447580e611d407246c38dc22e5234cc05306922e52348c05306922d3a32cc05500a60d245ab43fd87fa028404f86d7084e11cc36186590d221a64378869b09be1d22378c69909a61d2a348c3b907661bc439686910d6a134c39546f18af6150465b46c38d861b5a375c559045d1b9e1df8cc48dcb09ac18246e186960d5c63242ad8abe0ab411743fd87fa1b5e32c85728d9f01541e384048cb3028404f855d0cb11b262ac857287fb0ff4361c09f01421afe21384788d73162c28f86688d6b015c27d84bc8d3f015c1a8821718911a4e224858287fb15641178427085a1564203809500ae014c15882af0d261a7c1fe84bd09f609dc5c2821f18710ff6269874b0e721d0c37583bf0aae120431a86371ab2128c1ef834307f91a7e34986b90d3e07dc37386e50d6a1b8235cc09500ae014c0038015097a1a6c27d81f104ee0844616821f16ed1a7e39282c30d9d1a6e02b85548d27015c34c86950d260efc24086350c6e35642518cad198a0c7434f869b0aab123c25d43f38aaa0fcc66246b5877e331424086210c651ace22481788d47159416c463f862a14fa28ec045065d146e05d85f689d70b0c45f44358ad614fa1f7c3ef0a3a146c275863f0b0d0fbe1f784348d13123c24f462785e6127c02386268cab020c122405b80b60f3414186550d4a134c3ad465580b6139426586a080b71ad41e68283022201e404e809b0caa156c2b082eb00b61a2437a876d05ae1acc3b24689813a138c34486ab05ae1a8c359c50109de318a02dc01b040a0274036806b0de21dac02d82d7189a1d8c28084e918c5195635a83cd0506195435a86b309c60af434346b3822208bc35986b5879a0a0c38b84e50d191ac608886b50cb608ba115c42d04550f361e687010d61196e2ae865a8d6b10bc088809b0456156417581bf060107662b081d88d5b156c117467b8036081232dc09d013619662ac8478879b0afc1e645a3889a1e2a2a6c3a107e20f7a212c3691905077e22a839482231e0c03c82b10dd21e8c0ef8111079b0af435641118d6a044415bc067001201ac00d81f1048d04461e6801b040a0bf417b806700d2150c2c182b702e2109408842b781c20adc2a687210f26112432c870d0b4519662b786511ab20af43618cb90d91195615e86d6884b195432582b90d7d0f36033806b04890a0e033806b04d609120efc07905621ba436f87a30d62077c32d867a83bf1c84368870703be1e9407086b904f20a0c2128659079a1a323d2c06700d601a40b882fd04891e8e15f87008f27019c034845301de05da390c06700d21c82380c2c90d710f361e684070822105c26887010dfa1c3c1e3856708091e46225841d0c251afe03380690d7e192a3c5c06d00ce0e5232ac06b0caa1e2c0ae815f17e51e2e32a806700d62ef40ad8bd28f07026c036857b05d6)) (q (ReplayFast.packedGroup 6 0x11542c845a5835202922cec2c10f29153e1bd83150a9d07760ee81cf05e5166e18b849e8b330c5c344454f861a127a25fc48f097d13c62a784f10b0d12fe2ad84b487eb0fd425f41ad835a0c022bbc3d30a7d15d600781f08ac70eac289454b8a960af4161896c8a9722c415d88c68a4718142b7451b863a32b227bc1eb04cd13d60c480a487fb0c9c1cc439d87fa0e7225fc79d058e234a25cc54b0be112de15e8996890722fc160879e838706240e1444188820b2c15e87b2888322dc160879687fb0b0c16582bd0f510fd616182cb0f810fbe45c82c10f310e761d8839c878b105c20488f687630b1c15d878c873b1e3c16088ac873702a42e7438d830a16f216dc25505b508fe062823e86db013c1cd436586a213da185c35106c908ae27783ee82cb00bc2ee40fd84aa13d2039c02f00e5028622a8706813f0ac4115408d809a023202ac0a7096d004e00a82290026027c668859b00aa014c0b28155019e085400b857d01420dec11083a3071a015c0c5824d0af611ec1fc8183000217f469480fd05d500d601a851a85fb0ac4331429381de093a12ec3b70901096616182bd0ded094e16f86a2847f0bf40e1423b839a0822109c04301e9083622582b483f3135c07241a38ad2123c25a415182a2329a0a9c0c304ed05461a884b881cb13942708858805300a4072414f8a7e0c4407dc497004903e648782bd136103960538522811f023c072878103ca1e1a072c1e103c61e62047c76f0ef2079c3b8408580820212031c45502f1001e02a800700a6018c32c8b5a80bf150c2268ca280930bdc28b402b8b4a161a003c02b04b205440a98063041a03e41a4812f0196015c0298049002e001c07d805f005e2edc5c28b6b07460c2c0bf81610152023c1be832d07b610ac21680e5034617142f3837903f20232047c02f00be032c0bf80a9011e01ca07dc053168e053c11d83c481f3001c106801701f202840a9832d07d233d411f40f9841a005c0508cf5071608fa047c5b51a42338410980fb011e0ce407c423f878a083205ac17f016a120a11ec1ed04cd08ee04f8d3b0001084e2e6821312c9068e065848308820fe42e281a284270cec07d420d80c6183a0d0c02f02c202a40d041a381ca0f6c218415386da00aa0a8c05300c61a645cc40f9805e017c065817f00e602a42da85b119c20e7422081f901f1053e00b8007071e0542031c3510057018c015809586c631aa048c3e90b0500ae01584b900c500ae097802a80e30d741b18c768057018c0158363185100ae0318055047a01c4015817f06c63032015c06304b202bc015805700aa08346248c0d18b2032c0a982130b4e16642f3847d097e19bc0d18c8080e30834038823d00c6096402b805518d6312460680cb01220bb417b8563052502460708055181a032c057802b012a005c0038271073e0d7434f8c7700b20cb42d483db0b3901c611e806304b202bc070805700aa014c0998135029e08346248c0d183e01c417682f7012231d2038c055181a00ac0d18055181a015c62480af013e02546808c3304e2090411d823117ca314c038825d0aea31d20a7c013013e053a0d1c17f019602bc01585a70b5216b42f385c7074a12fc07281a307f20f6c23e83fd086108f612c809f002605640ad820d029e307a106c36300c505461f4832c810f111c1ca406380a609645ca862f010e2da40318bb108fa014c02a8b5702fe032c07d8ce10bc2292c10a809f012a02dc0d1815902c2056c5a28b630bae160a031c05300aa2d5c12c8b950c5e021c5b4817f019603ec67085e1176202dc0a881a302b205845a280b700a601545ab817f019603ec2e985a11942015c5c080950092001c0428063171e083411e83b907622e44338824d02f5018e05b805300aa2d5c0bf80cb01f633842f080571702027c009806304a6120c1d781a3029e056c5b1420d812a001c042823100ae014c5c0823f047a2dd45c8820d049a02d4131407382c201ca11fc095000e08fc042439b80c6072c1cd4073815201ca043c053010e04bc5d943dd8ad60aa2043c053013e025400b8007010e0f6c20a83dd08322e9c19685770cfe0fd422681c305621d3a33fc05300aa101c6644577810e0f6c00b800700a60f745d3832d08aa0fd60298a4b07e9021e02980e10d0615dc5a28a4b042a0254003867f010e160c029838f17620d4c5d3467f80a601542bb8b45080e038409a8053149608540b6457780a601545ab80cb0d222d8c0c185770cfd1a4604f8013199d1a0e20386250e6611641fe873708361cea317c053176218bc1af8bb28cff00bc0af80e48c5f19fc215867f00a6292c10a8c89002e001c196860e84b700bc054825a88a31144192862f049d19fe0298bb107f2028404f83fd02a211e43a784e10e9a133c35a874a8cdf103c20983fd0e9d183e02985c389ee2e9c1aa8bb089ef0d2427b45998b3201622cfc1410b050f161e2858289f3152c2b743f5842a160a1b6c05306a2329a1b2c35d06ca31e212cc3f504b20db427c860f06960d141a785c30b3e31f22e1c4f90c1e0fd412c836d069e0d2c2e18c728c1f0fd412c836d09f219bc1ad836118ee183c635466f98da32041ab860f18f107ce12981f289f30db412c83f500a613e43378bb317620d4c3078ba68cdf13e4029866f17720cfc3078bac8cdf13e402983470682) (q (ReplayFast.packedGroup 6 0x55622480c9009205c408a8195199d045600f85ee81a3011c24f40c98092150c06485830a66099c0d88013802605d40bc8069007a03446a0804500020c3401240c983620322087c2c910090326024850f097a115422482f3052a1244654832d0a0a028c02287a8811723ec15e899c80ef09ac12440498f9a150c03b84530b0600d40a080490a86114c2c1857d000217cc041823d094901de3e680c900ee115414a80410f9d01de25e82ed006a019c28381590a86160c29980130282061c133862900020bdc17c81ff030234a408a817302aa043c0be816308fa06942f285a1044208c403b824304ca16e4324808a844333dc1dd41638a5614d40948162822b18a40008cfd007a32a4041822d077503263e680350a86032422783e1022a14cc24f40c9807e1f3401a80c9022a11541968023031717fc0f641158c52150c2c1814100920002064c0350a8603240b781690b0605042958535025204540b1c223080a1cb2064c6890f9a00d406484550bfe2242064c995007e0bb428385430b0615f410081410382058c019827b03da08c4041826b0be607fc000822104961c4c17c8309031605cc6948cfd04ca03241b685fa84f700f413d489399ea0002448c03f10fe0222446c539052d1e3e04b878e91170a8c08e82a8911315f41f04883840e1f020b3c16702d204f243dc5430d2521de26789768f9b21dc01f887b0f9a07b4249849e9103270c168896890ff02fc410487b8cae21de3e682948d2715f434947d5857a23323e4c56904fe14fa3d9c7b30fa91e9e01587c913a6275c3d389dc8cc70af4331487199ea0f82066c0cd0719212647382bd131520863ec85128fbf208427387de8f9b1f3428b80bf04e120ce22a8606904715ac2bb47df899e1f7a410c8a309a61f8a406c2bd10d109fe13e827e900b0af443f48018ade160a3edc0010b051f6604c8504829711c41e4814a84ff09fc01245158a0a14523e6c7cd0caf090428b456f8cae00022a4c5490add052e2388449052e052c23c83ad0a2900ae2a4802a8fab25f416b893e8f9f0cb424882f28e970aec3a547cd8082020c2a182f30a6612442df832c8293052407381a902e10f4e2b583d304fe14fa075c4530796009407582b48f331e6415d82c30fcd1e663cc87e88f4b1e944ed47c98586139c3ff47c58586208220dc41b05861cca3e1c12702e11f062b58cca8f7f020c0ef441b8836274420a89da8837106420d47b985020c422e2c5c505860aec46045c58b8a235a3d9c2d505a624c23a5c991133a261c3a589a681ab034c06a853e8f5f036c15447ad825e05e20d7c1af0bed1eae0c784788b4b06bc2d2412382ea048c0bb47a9999e05c22afc55f0f091e9e3a589ca8f4b27244ea874b13a11e8e16987e68f3f0af44e04799857a201a3cbc3b311c50dbe1b78c968bd30e541b7c5e906de32723cac4df10911e3e04c847a81f7159c29f849501f5053e2b3814e8f0f356433f45238a92148a1d0c4fb0a1d09e62ab8279074106d60da80a48d6b079c35a46d983ca1b62384c2b10e111e16157822e8f0703bc21682b4822b043c08a81728edf0ea4239460f8756183c1bd463f883e1b221c3c369070d1816302863e8c1b1834463476d91160b24462476b863231f463d838117c51d8e11282f28ebb127c02381ec8b13026423c456f8b1215ba33fc6650cfd1d6e1d483768e9f0f4429f474d882a32fc656474b86320ecc20a8749997e180a30dc62b0c36180a33fc5510cfd1d1615886ea8e87011c66a832c8e770c64656473989fe143a1efc4fd195d0f061558610877b0f041b4841506320ecc1ef8387077a187239bc5f5070d0f7608283dc8ceb0034011832c8323150c247819087fb133c1fe46718cea19c21fec4e7106501fe22a807f07f9106e20d89cc8e671ccc483841511dd1cce20d841911cd1a6626886988e5f00d4099472d8e5e105420d872c8e5f1ccc20c872e8e6727ec2098a068e5f102c506472d881e27fa337c42d0d91191e1b4866e86d7114c077836b0c8e05da395c4e109ce1fea392c3ad19291c860d78179017604d2145c36905150bc6192830d05e108ae1b4822a8e2f0ac42bc428b8516320a386c453080e09820dac1b506051c1e64f81ec8def0c34177460585861812130c0ef04c11bce0f381e50fb519c633888d6892f15a424b853e8de3079c0f287e28527114c14946d983ce1f62367c5670a7d1b2e0f0884a8d6b078c3f946598ad2053a2f9c37705de0eac2f9823c8c7f196443943158c7e0c52317c1e703ca1f5218ac3150c5d18fe16182cb0c7d1a7e164889e8d33234416288708d23158c1bb468389a21fe233fc5fd0b0d19d616186748cf3011c19846758592224a338c2c510e919be46582c510d512ce25982c305922252259c877058a2362143c2870965182e14a82f3064e182a331c4e70fd1196616288d28c7f0b243c2462f8f020b143c7460f862618fa11ec023001e08f22b1c0990ac50c5616383148c1b0b244464605859222422b1c2710ac50c561668868847b0c54186823c8bfb13b4287451189da14422f8c3b3070d179e2b384b48bc30b2c15e86788bbb19d416086b68baf00841bd45d3857a25ea2e7c01f04510a2e145860c866b101c19a45cd857622ea2e3c8b7057623322e2c2bd12f916f616182bd12e116b615e899e8b5322d415d88ca8b4f) (ReplayFast.packedGroup 6 0x1d423b84470dc61cc4199873d063e2e9a2e5cbb509562e022dfc6a10012006c2cac207170208442bbc1f116e912fe0358b8f00da2ebc5da84e90eca12fc3ac445388a60c2227bc32909ed01563308054896f0a0c1e64419863a237a20bc7f311fe078c43643df808e165419842698de61b2c44e41cf857a24c20dac543007207c40e781ef006a089412241ab84d206d2081c4070b02150c2a0810307be106434a87ef10821a5c41d80e3082e13543bb8839035620fa20cc4190a8212dc47b41ab8b7e06aa20cc4070b02150c20b84e309ba282c50787410e7e145c30a848a87bf15042a285cb13fd040e2ec84190bbe101c2ec80e10a8615043fe86a90d4e038c3be83df086a040c2bb8099193515de2a086a70d5215dc28b43df8a82101c2ec87fd01c61df435386a901c2150c20a81f910a221940d983de8bbf137c2ef45778b022852081c103035215da2f2c917057a26da1efc5810a8205e401a813d026a041408182b30a1e0f7c28b45df880e17642c085430a82106420a890f143a038c69e87ca8aef16043908577032a326a2ecc5430a8215142ec84df09ce28222ecc5430a82151441884db1069172e2a1854513fa137441745bf8b0206f60de848a887b15142df4313862610f41bd4593801a164a130c261004907f61d681fc8097012c026805116ad17061e3856b020a10122d2c893061a00022cfccab077e32c22bbc58102e5056e0b0815b1795158e62e84ad187514d621485728a2b145462384a91895145625684ab18fd12ce2598bba898319b437e44b397d605745f84435896610d442c8865098221820f3c8590ffa079c3f144c983c2078c48744b38966145442b84c910a5145626184d510bd12ce26884dd09c62882258c0390e0d10d621a8a25099a288a21ac4c709b2289a20dc4df1449016633d80a4805b00b402c42998416081c14c81d687e7112c2e04059843201621d8c2bd11090dde01180210f7107560ea820486db125425d408d8afa11242c8407380e6177c046436b98da12b462141db83b608a216dc18505b50c2e2298782861315ec30342f985860ec20b2c0a902c90bc601c8cc084d309a4052420d88560832177c4ff01490b8617080a4856b141428741ab891606ac64d42a586160fca083c1070809098613f882283ff13f42f341dd89220c8c24f41c18f9e0a520a4cd07000103be29d852d054901260dc85d8802f15a425d40158092005c2298515002e08f4344832308a6005402485430292001c00b8453002a012407781770f2608f425e81e90d120ca41918025029a005c65d847082930f842be80131aba0bbc0004123892607a417940c983ba08a200bc015009208f425e81e9032608f434480170642115400a80c90092077c25e82250a8601b42cf84bd03d207ac15985690d3600940a485d11af1005e11e848f0c4e1a2400a84bd03d60cb400b801d061e32a40f480c90092150c13081ff04520914112859f03820ad4396812284c308f42478689002a12f40f5832d002e00741878ca903d2032402485430afe11242278193044a0ad41788cdd0cb2068c14e84ed09fa169409d84070f4e0982178c4bb0ace09ea15ac2b30ad2196414784ba84cb062466742618e961e9211ecd4b0a1d088644089ea83ff06cc1f085d902ea08842be80e702c6028c1bb800083830acc2b58105080a04a43d641b789260bca0c9c229048905ae2b5874e829708a412340eb8c3616ea00ac0c90ce203ac00a8407032601242a1816b07c2052c29a863a82d70054064826502d5069615d886682d7106430640eb8192064c00a80eb080e106c192826081d703ac0b58015080e03bc312416b83820052075c0c9002a03ac386841a81d7032400a81930092106c1b58329064601a4203800701d6007c667818901de05e20a5c53500260ad40d28121028100560b584bd0d12011c2a1814b032601240f6801500360f842e881b7002505ae2a1814b019201240b58c91192e0c842b1887082d7150c0a588890479055e0ff816b02ad08f60648691032603242a188010966144a0a7c19502e1052e1b684350192064c2a1823d0d1212f418b8325065204540be81ed002a006c17882f90afa0f2414b814f032a052c0aa847885f319c418482c51986193c64382f905a6331a184ccc30ca212c41844515864a0e6211ec0c9047a19c2178c56305e112ce67f87da896312c4302876d0592191a258c4a109621f5425082bd0be22312258c96b0be225ca252c5670aed10d621a80c90ce110d606484350965048e000822319fa048a21ac23d097a06bc344832703da073423a84ed005508f63ef80c9058a08f21ddc0a30a2908b62be822c86db0324259422d84fe08b2184c80d10f10be6161886685ef0af44b742ed812609c213dc43102a1099616182bb058a219a11ec66310ed08d627384cf10c508b61e784348443160c2e581748383032420d41af8d121d0c25e41a5807606ba0c9c5170192115422981930a1e06043a18688832712f4064850f03031f641384155813209c2064c0490192069422981b102a905ae67b816b046a07020aac5430b0614cc009818104cd03260248543019205542c18193034b09ac6884193836206060ba8179007a12c20aac1b102a905f629d81d10eb905562ff815482c7064c667415588aa03240aa80ed03da008c249832d093d))))) (q (q (q (ReplayFast.packedGroup 6 0x203a188c79f123d02a605480a716cd0c362c78d4a85ff11bc17742f986020bfc0fe82d8852f0ea414b41cb8396209c18c864283970c74321413f8732111c1bd839281fb072c09f80fc85db16b447e42db892a12d214fc28f04061c4c2d2882303e50a5e186837a84af112c2454255832a1dba125c17b06ae2eca110c3690e6e10920dec463037a029202bc057044108de073839e84670afc45b42298a7614b41514089817e00fc0448c8b051908860e681f2842b092c10a41d783ae081a10ac23304c500b6058802c842308445df8131178e2f0c1a38bc48423084459d40db80ae0a7429f831101b60f2c1ec421186a22f0a0f9c31107ed07261d4831283070bbc289417b82f62eb41a58c7c82f70cfc1a28bb882e3051c15f82c51159057e3d9822082bb24dc16b8972828f0b0c16482bd10f1050e2a18142828b2064090c2c30fe9044602280f482131fdc15e880a819f09b40678109164e2cb41a8805d14a104261ae80cf14a2033c13685f700762c9c0678359166e04c458a40cf86aa033c01a834906c6292a067c5810a861514084832b019e0e54123830d06620034114410986c60d7c5238b2902622c3a067c5810a8615141958047072a0c3419840938126085c1088b70812730ac10e8b7a80f310bc2b9407585a60b5449440718fd218bc40c406b80ce145a001c0cf0b6a16c42db8ce100060e941ba8d390289019e061805d807617da02cc38b08761bda028c00d00460cc2008c0110d5e004415d82bd0d79004625b801109ce1384352401b897218da00bc35100e1004600b86e90abe01ac008868f05861a1a008c05100d6085c00d86c901360b94008809d012601640338069085a04a4097817100ba0be433e405d80ce01a402e864b0cee12cc15c84c0803701ac04d8011013a01b400d80690a6a134c03c8c85044e0a5c24286be80a3026c04e86eb045e1574028847a80d70ab4358405d80ce01ac0348c1517ae05740af8c2302422fda00bc0170abe1ba202dc15f17a1005e00b805b013a026c008809300b2155423a855b0ac20444280405b80b6005c084809d02f6051c2ac80750a0a017425f414780ce01a42b9822f025204bc0b886d7028d05ee36e82c30e51017604e8505003608242e584ad00b9051e33984d30d01005e084801682231c6c25b87048213024c00485f680a301b4034852f0cb6110c14b40178222014400b81f3021212a42568585050a019c004806b003601a410381f116da2de45b08b411712072411b858f16fa0b6c28580fc82131d7c38782ad021104460288017013604443af87610e1e0ab4174872705a6002400d82070d4207c45be821116e50446028801703e612b408884c70d52026c00d82ad05d2081c355868d08fe2df2088c09b00361d543ab870b055a0ba439182d3040e2df2028c01703e601d4028805d095a1d7c256822f022201e2084c2bb0e4d01e639382bb0e1d017600d8209013a026c035806916f22d8402e850305d62df425b82b90df21b7c16a871c80bb006c104806d170601ac03c405180360824036806b00a201745c18079842a2e24254875880a3014402ec4ad0ea612b402e405180a21d4c02ec4df0d41014600d820900a201e45a94051803608240368b830746019c5a0806916c201ac5bc8051013a026c02e80cf0306163c5be8255057204241fc83fb170e095c2398433028e176c0bd80ad1709095e2448b8516ca02b40ae838c8213007400484c5069a0d0c3aa8741170e2dfc20f833080eb006c10480750ab21d7c25684a90b1a2e2203ac01b0412026c17580750dde1d643b38715095a0b5c5be407580f2006c104809d00d6141403a8109042a12b4376876105ae1c3a10acb7909d22e22084cb8d09d22e9203ac01b041201b45d08b591706145414486ec802f005c03a836503e501d6371801d00120cc200bc01705da07cc04e809b003a002423b847b0ace129c1e3841d0809005e03a82ed013a026c00e80170ace100c200810908ee14d43a382150b460a7c12b851d0c250a7e39e875503e6007400483330e620c7c1a68bac842b113422582150ec904260368067003a002403486e308b216ac19985730e7a1d4439884150ed5005e04e809b00da0064034810908f211ec14f8443111a005a03ac2ed03e601d42bb4535813a026c23b842308f501d62ad801d001201d429a84a680eb01b404e801d1126026c004806900ea11dc22386e306660d9223fc009003607c4035806905a61c8c35e868f03ca11fa2bbc6dd0eaa0024035801b00d21c6c35481f103ca2dcc23fcb5f05722dba176c1f308fe076417686c90012007421684a786620d92176c2ed0ea911fe23f86eb0eca01b40358b8b172e163c2748b9c88ff006c2f6858f08e90bb63458768842b1cf43aa806d003a00243988333063e0da45d441f380da01ac5d78b8f0b2a07cc176876509d208542c78bb485db01a45b1806b171e2e7c15c871a842b01b45d78755042a168c39885d906362e9a0f9c55b045e019c004806b003607cc15681f116ea091c0338b4500d62e3c11b82ed0d0a086c5c841f3894e044400d8205170200242bb806b171e084423f8d1903e511fe0358b8f039601a45b18067168a026c11b80fd08fd16562df84c50012006c2ca869c8bb30074004873106660da43718746842b1d5410a809d013601b400e800900d2) (ReplayFast.packedGroup 6 0x3dc1018225026e15b413d42258a860044179841b0a7214cc29680ff03ad04de1128516818304e4060813681770ea4153409981ee042424f84910ada080c3968431053e0a942fb80bb013204fa14fc00701ee042414a856d040610c400a81eb062a0a5401c8043093e0aac09e86410452088e17d8516840700440ee832508a2127c24980e883fb07a418a40f7800e04242b680f703a7005427384cf058e1dea0c5c4e7099e213207bc0f7064e0c84155801104fe044e1d487c081ef0aac14a849f03a614ec44140078ada042400a8689097a062c0fe8047091e15a4008800703ba12ec13f820308ea00941e580e9022603da003c047091e15a42a180110cea0cb418784310e5a15540c9822303221424003828f027107f60848689097a011c19080110ad2123c0c584bb040609fc2a1839708e1062e2b4810503160f1c2108404831704142b68109031615a424784a70d1212f402380150a86004433a832d05e20b6c6868193053e0db40f68133031e02f40fe82448317004434484bd008e0c8413f8543091e15a4253818b0876110c120c57f19ea0ba428b839504821f82221c48f0ad2150c00883d300ae155221dc1050ad2184414f82a887a3055c238418b8d1212f4023848f0ad212ec101818a86c30aec16188b885bb110c2c141bf802205120d6c81b05861fda0a2c4170a2d04260df81ad0212051426883608213130c26e8108858f0b1c40d4257875a143a0dfc1ad07a217fc24b84dd09a21a7c48441bb885606fc12b41ad88760aac0dd82dd035906ee1e8843b05561744008840d03760292253c4fd0969125e24b82bd05921f4a24bc7e7057e1f4224ac813057a1ffa244c6d90fe1120e04b858888ff01040bc41578a8a15f41e4853e806f00dc0ab44758a8a0f2c212445b8c3e199222cc2c30fdd10fe121838b048910ee1b982bb058610ea19ac2c70586139c3b8424f866a093a21dc4db1171094e1d6825287a30f442b6819709ba135418943d187a219ac48643d189c615b440482bd032d0be616f82f881f70f4407d4437859e148a1c0c08308aa05d217cc56505560be21bfc43708760e041bf8bdc8877319c1c28bde886f2f84638838318d10b6639282d8848f090c12380bf04ed0b8623682e081b7118c2064007800e036a17fc00705fd0e5e003839682d7001c0b5425f800e097a19ac007066903a600380e885f3001c17c435f800e0d7a14fc007053d03ee00380fa837b001c0de42e1800e0b820f9c00703e510a60038c988307001c0c141ab800e06aa212c0070f91107e003860085df001c17741fd800e07f2116c007045909fe003827e8837001c3054417800e35e205ec0070179104600385b8881b001c6574403800e326a052c0070149009600380248797001c1e543f5885e1b221b8c2bd013d0996003808307ee09b422a839f02ee0fd43df83710296007c13240c5818a09da1fdc4450c310fde0418248837706ec18242ff8a8a03541f3833485c30bfc17085d484d309a420b43f580d213d21ebc8e90632237a055c0ab17c202e45ed40ab815602b462b40e583f2136c07284e710ad07e60fc841b10c9064e01c81cd044a07b401a819281b70a74082839701b50f5626883d484c320b44fb84d913e105ae0b5826087ab26d415e891484bf03a412f43978afa14fc1eb83d50049084e364840704b90446109811104cd0e461c785ea871700fc0f8437b85820af43d0437585960b2453a4085872a02141c840c18182047a07ac4cf09ce1fda010c1350042003c07a437389ce136c40c436d99520442053c0a70b2d0d864d582bb13bd076e29885290a6e14f40ed435b89060af416587ba81e30ecc11040e981d203c401243538aa2161a16dc56705b505c6118817082af34440ab434f88421702178c56706d9014e02982f0868f135c3ca434184fa125a12ac43f04a90cd60218cc084971134245417b849605ec1a7834706822eaa125c24b066a0d6c1a98bb0866b31dc1b08ba68497092c63c41b38d8631aa04fc437013e0dd448d409f872e23d404f891d06e60dec48c409f871623840d9890306e624641db833506ea246c1cb88f5090218d46ac809f0e7623aa19ac3751236156419a438b86ea246c2a0857b0716322c3ce401b803612021cbc39706eb0dcc1ba43a9840e19040db426f84de145a1d2c57b08790e8e135833300ed0e5e17e891a871b156c2aa8cdd09790dee0d9890307720ac41bd866909e21ab4489437b8366240c207851e86e717fc1b94251891e094425a41b383660dec48c438b858222f21bdc4e50ff10dd648c84e30ff106ce2878375123613b41bd81b3080e0e2c1ba839712350dee1d684ed06ea246c225844f11d60dec47a840d071a0e5e27d868312250e3648d838b805624721bdc6d30daa118428b8caf07e906ce24581bf03660fd21bac42311ea0dd421488eb06f60e84287891d09da0e2c30b851b195a1664485438b8aa212ba1bdc8f506ea10a447583bf080e244c66286231ab21cec470850f090a1b4c36a823d0a2e116c23282ef017e17a21bac3750d9224721bac2270b0a08f2125c24b19010dce2a9887286cb111c1b98321072d036606c828086bf185428b4359822a084a1abc48f0d9d075e0eb82a6813f156404f4355857a221a1a5c0ff05510d1620884f8866707bc4d681f0863f32d41594313857a)) (q (ReplayFast.packedGroup 6 0xec0eb40878076139c26780ba80a70c2400a4017802e170a01dc03b0e56139c270831280870ddc196403b807600ac2b683a1002a139c19a87e905961dd201dc5ff027900ae01d856d01ca136c2ff802b06e500ee27384db0fba0b243fa402b89ce048200dc7f505961de2003c0530022001c00d8087021207741d080430aca15ec2a1802b024607ac21e8207079603a413f82250a7e03fc24e803b01be0fec1718d02810f112c232842b037900ae08480070aca006c021811502fa021c28784ff074200ac04482df021902262b281c3020211ca043c44502ae12740d140438036001c2b2810900220a541948323097a09fc0dd82f30a1e044c249820701fe163c154401f8642127a00dc011000e0be400d801f00860aec3f384e3117d010e3f484e311a900fe01f804302f1014e395800700220be400fc2c309c2083200dc01b00a6011c003801f0cea07b428784ff010e11940df4087800e014c00d8047003e19d40f68317010e143c27f81be810f001c1d0802b08d603c2029c109093e14e4003801b0a1e0e84015818d0b1e004400381090742127c248857b0a86159464f82070216024401d8053023a0a9200fc02b0022001c08483a10aca15ec2a18089093a011c190827f0a7e1c042b286a30392021c1ec801f040e1eba043c01108d60bbc28b80bf010d02262bd8543093e124406182e30e720222061c3a10af61a8c27f8543093e07f42488199011102660cc82a8807714ec1a5401b8212001c00883a105e6124c103853b0036119423180a50a2e143c061858f000e159444581508037001c01583a1031a00ec00383a10056139c267818b0132006c41e403b82120bcc0c480ff0ada00ac2188011000e04241d08493040e14ec2b282a905c6145c287842901860542015c03b000e00ac0dd8011021215ec2a181ab093a011c09c81b702d504e613e82228077001c01581bb02120644179402b8056001c1d0872a80570d3c015800703760704084803b0cea088c09c82f28447001c236846f008e06fc0f6403b8056001c0dd81c108da11bc00880a5021215942bd8543064e0c8413f85170a1e0ea405f803b093a08b430781df03ad00ee287856505e6062429c803b0b1e222a0e0c109005606ec00381ab893e064624981398a76081c38083dc811306fc28b8089027d00ae003857b0212150c0088139078e0d043448323005504e627081910022001c08483a10af60b0c0e0820d04a60b7c237846708be04e430381ab08ad0836273881e838304242a180070af6123c1e98011064e0c8401281b7824604f209cc2c90761001e0038139038206da101c09704e906de0038139036d074e18987fa8383138c1ea41bb89ce06de27084cf10bd06463448108827304242b4800704a100ae247832908e9001e0038109002204e422581dd036e00ac09183cb01d20832015c0070212143c2768517002204e40ee844b036e09fc0dd82711966122c203841d0f1e15f41e4802b032208d20dbc00b0652044c0d1c1dd0a86004424f85390a6614b412741398ada042400a8007027a06dc11e8109061e1a24247836d0c4e145c08481a3097a15a42aa8193002209b420885690aaa00040c88607051e0a742428138836f150c2878517036e07041d582b4838309ac2b78c88836f145c135850f0a861a2425e84fd064232241208892831b139c2678413107904f62738496822f205c16187f2821b125c0a386988217124c1038228820f0ba415440f785ee2322060c1930aa900ee2b58106800f001c01d856d03a6042205dc2cb0ef5026627384cf03160ecc41440918a76070a01dc099000e15b408480150bfe03dc04880bb0076030418b810b0c4a03c2085c56d021200540038099012202ec07f803b02260aac060849d0a860f9c086810b0602050414d40c183ba004424f85390926097a01dc0ff061e17fc01d8cd706b205f406085b3093d03061558543002214cc296849300a6030201dc2ab052a0bcc0e081b706da14ec296803b0183080c111813c81770aac2ff8543022e063424f82f3018205f41f686310175063629d818c822f0aac2ff8117052a07041b6803b0271045e1ac80c08123042400382ab0bfe03dc2b68431012203fc08b811302fa08fc24e830105420f42078c4e7099e062c42e883d108e03c4414423f8ada042400382ab0bfe03dc218809101fe044c0be8407046a127c2968493086e080a0ebc4e7099e202c160877a8227004414a82f30652107a048c2ab0a86044c0be80bb0a5614b4048849e8227150c14a82f307ca14cc29d852d03ad03de15581130a7603da112c5430022107c0f9849e8407081c15141fd852a127c29d852d03871904154418d8a5a02ea0c4c011026f0a54190841a81ef05f41794099838604dc2b68109002a0264193822503860aac190801101ee03fc0fe802481ef15b40848015000e03dc1018099064e08940e1829f046a0044190827f0e5a10c409a8641031214bc15482cf031a152411f851083130894155856d0212005400380f704060264193829f086204d4008832104fe0a9c09180250312037a153c62d0a2d070e11282ab0022042404c8321064e09fc2b680f7040610c4003801505e6106c29c80ff053e037c0c481350bee030c41041898312070c11f8820853f15b4218812502a10896008810901320c84193827f000e) (q (ReplayFast.packedGroup 6 0x4142c780ee833f00ac2e24183839a0e2a0bbc1e503c2225a0b9c2bd1325059e12480390665006e00d885a82af103c0e4415585960af43db4149841e2e6209bc1f7128504861c78ca28223103c08841158812070a088c3b90445027e2af81d3085a044404f849f0a5a08bc089c131002d027e18b838d080e027c3f488151036200c40e83bf195612341f88278813f027c16187ec813f0c5c1df8cab0c3a185c1e1862105861f943fb809f0aae143c19e848d09da0ffc143854c82230ab4203838d0222154408987f7067a0ac4216822f0fda14b42cd859e82270444158842d045e17fc296867f093e356418b8cad036d04463a287ff056210b411785ff0a5614b424f82f3003e335c165832d0b4e1dfa06bc45502e6018c01a81670e5e109c06b40ad815a1462087c31903810406015891e81a715140d540d1810a0af402f40858b8e021448285ff021d029e1f4832a810b02142e382ad0056241a042c7f3010a138c4834085810a23fc3f9838d099a2402042c4d90fe501f6069853b00260c94088405f8056269c02b88b7058625ca02bc2b100fa08ba008c54302ae004200ac0150739007e06882f28023017c00f801100ae0454231814480af015c3ad81010a86025c051819b0332119400083e1056a12f4344858307e6121408f836d0269017e00f808500be0e84089405f810a004400f80a700be05541dd8114814f02140158670810b143c00f8085030603c402b875b00221e3c2088001035e150c31e4085874200440538084822b1e3c201411382aa145a042c10106060c34289401f88be117402b875b0022021415a85670d12123c25e846100ae100c28b80bf003e1d0c3c881dd05fd021622e84610289017e2a186c9090a328a02bc05f0202092c2d1844d0a86021428780a1075a15c42828555097a1a241c68713051e044c08a85a500ad021600a844d0a86048425e81570b0614cc01b8267052e0212090c54302ae0dbc1468516822700dc30341018a86121c1af851700da05242c1408f8a860d5a038c08f04d2067c0384085872a21fc04240ff845a31d41a88ba281cf07dc03f40c1808e0cba00fc4bd0a56030400f40df8bca057c2b140b380561792012c09b032a02cc01240c58706096a05cc7630a2d028628786eb075a1ab415a407f98820d2461e407788161b9a01bc533093e00dc01a81a6806f069c0338d10803f000401b87130281004e2a18083003e322c2998013093d007e00f808308aa06a403f80a103be1e2c19080b902ee037c0f480ff00ee173c1d586550a1e031206fc265022502e6050832108aa1e2c073813680ef02e41b28120803f007c03687be803f06c400f403f8372113c03b803f0745006e00d88571076037c3198c870201037e42b883b01be0894080c10110a9089642c883b1096199c329834481bf215c425883b01be209c207825c81bf212c41d80df1062323418540df881202340758844816714e429d80de815f02bc0598c0083cf10cc23840e381c621d20e8c1e703a21324378887483a3216426488a0821b150c11240ff83d607a401240ef8a5a14ec07f80ee81b3074406c4071821a01c446781e1111d01060238041029508b61b18349173d083610688188303143c0c08516803f007c11b8137824600940f58136845314e427b83ca844b15ec64541558fc2055423d422389021934278416b893e0bcc023816a81c72264071878881d702843df831706ce03aa063c07b018d083618e881483c7122436c81e310d5080e18e88da83fb0dec46082cb0f79075e0eb8875057e23020ebc2c906a907261dc81be8387116c1a941c187661d32086c49b0219062e237846d028903c605185048187030c0784175825e04a41cf416388aa018c0ba80e702c502e62eb8cce816302e40588b988047008c2ba410f821e062a0dfc5510d7103fe14c82a881eb03d41f740db81fe0b2c06d41bd857a26020ddc8bb05821e6a0dbc2c90fad06ce43d839c835715f437183c9084903b6076847e834b035408841a3857a26920c8c2bd10f906362a183e0831708cc43640db857a1dca053c46501b500ee1ba803a80ab01540534189888e328a0c2c9a7132210244cb41719ab218d412e415d9022270426c89b080eb05c403a815c83070eb423d417d88161f1a0bdc17b05ae0b544b5417b924a0b4c499417193522774168895c82b7056c5048319063a27c20adc31b063a27b20abc57d05b903ee25280fb004905460a883b3077220aa0a8c84f029f0ed4412414d829a12ac2568c6e829b30f42548c44828f0cac0bd413d836604f41d38b98827b1b8419f8b9282730c14180820305d503ce19480f307f504860a68024823b00d41244113818a0fda086c62f00e2078c434408188561912009c57f0025007e248801e800706140014045810201141cc410b8216174c46a410b857613aa084c36112ea0af4467410189de0d4a01dc03b0f020afc3c640ff8ee20b043f340f585960af43da40f18b9a2342061c2bd058625da05dc011082e060a048c14f08e5016e259815b00b6303a044c9cb05a22622043c14702e20694434403b859a0b04433402b807603d401d81bb0112021c2b6802b08a60052044c03b037600ec2b6808903ae113c029802a811300ec04483fd007615b40158543002a15ec1848c8b0892133c273818b10ba20a41de88468113) (ReplayFast.packedGroup 6 0x6fc05282ec804b0094020802105fa20dc01d801d021e210a012c03b003a0084012895105fa043c4a74041803a0c641ed837d0042005401281b105620c14020832b008609ac35681ef0416039c0f18c2e808700ec00e8c6907660ed450840418042009400086ad041601fc0fb84e5142d00ee0108547002900760108015004a00ec077801d021a010200ec01d0042005401280a5008306c4158870901ae058c09c8169070100ee01080010e2e005401281b105621b94356820b03de039c0f1803b01ae169c09381868077053446e40258abe0086015808a803b266415e88f88033197442482fd0562197450089f900021ab45028a030e8a04441764015802a0af42ce40158f620b2c45a4007800e007400c811d002900660da8006802b001c01a8007002a049408c8131003200ac2c085410a8a05e4010802500762acc5308ad702c205f4081403b8056150c2a081d0804b007453b8a7904720842010c5210a821514293889901c629f420584051135006600a812b000d005600e8afd0a2e2c54286801d15fa001c2a185250a42150421a81d30976086c0c98acc800f001c00e8516800f005400385250a4212ea003c01d000e28f41b18b06800f001c00c850d06a22cb200cc007043e074a003ca510a1a00742c0854303a6086c51a81cd0286060c0f78047073228a421f8a4703aa0e140038018803f00ac0ad401d8056150400e80cf03ad00762a0854303f100662a1854104c100562a185410869004609f8084801300dc0c640038af6010a000c55f0006000401d838d0301000e15880a08003048c2ff8543002a000c004809b0146066c00884690a9e000465a80190056057c159820500fe0074247801f01f5007607885e50956318a00cc54302d60f7424782068023000c2ff801108e20064046839c80330044001847100a617fc1ce40098022000c004825708f1002600180150022002424781ff08ee15f404740098006005409185ff0032000c09185ff001200ac17382070566037a004c123000600542ff8207001100662ae8711045e081c2008107063d002617483dc8007048c2ff80c900060024237846d00560c7c10282e50dd607642f281a9082e05cc12140038742032400180190da2090c39c84168033195c064824504da000c39c80ba8007048c10380c9061200542ff809b014611ac0c781950332066c04c854f005600640f586570006124424e80250726069c36481290dd5000e09182070af617fc00885430462127c03281f30a7e0354114809108ae0df405c81c10d92000c06840198332025c09182f3052a052c2488041072205bc01240158042005400c804b0e720074237814480971ce40cc8144804314ec05c401d8a76127c00a8019074214c41af850f061a0c2402c81db0a6e004400e80e900fa01842af827a803b14ec24f8123040e0c240088543046204cc09a83e908620abc068828100c203741be80130242000e04f80ff0096000c00e8021042e02bc02d8be9180a2ffc1d780cc80432d5c1a48b5a803b2d5410b8c028007007405b8003042e0a245a685e31685000e0548c3700b62f5c5bc8c35182a000c056401d803a016c01082b909a61eda010cc190692305a00ec217051203f45ae8b3d00e62d2200cc5ff002a1ce409180110032026c1408009036611ca00ac53b003e127c29e8123002200540348019003a01b404d809d03860a0423b834f0b560cb200ac015018e004423884830a760bcc24f85310a6e17fc010805d0276036431c8053073904ee008813b02660fac0d2808d0861008629d849f0a6214dc2a1805d00420abc2b9842d196e0182010c53b003e17fc008805305660a4413f81dd004100562ff8cb50029031e00880c70a1d070e04d809d08f102de611821716cd02a605b80a917b1070615984310e5a0dac2f2409f83820b2c04f87768383141c0e0417384760acc015807f0bca05cc0e181ce804310c401040998aca02620e1c1f70f8905ce45581f70ff9014e224805280f705cc479406b88da01ea01dc0870e8a070c035803b002209ea0e1c3cd04de0b82048c2d90121027e283809e80d701ac24f852d0af6150c14a849f0a7212c20e0c09f0fdd0266171809881d307740748493093e0bfc17940658ac215642f28565056608ec032403b874a00ea0d2c543034901866548675050100160308004837b01844e740b580c202d20dbc061038d059e0308378827f0ee43cb40c7875a1eaa047c3cf011d02f618d8202814b0d1c1d084df098a211a03dc0bd082e0294063807b02cd02f620b857b017a172412480230cf204fa0d7c03502cd06462de85a881cf254c50980e710890536164819080ef286c42581f712b101962c6814c8093020c02440618056018412c86bb05761ada030c1af036e018436382bd0e05018638b842d05620bf403082bd00ed0186030862b09461b1403286c080ef018431584a30df61bfc032c0770d5a17e2030c06100ca10e46418734835f06bc0dbc6db057a1c620d7c541035e1a4c2ee41af8a821a4c2f0418b8c7e062a0d5ca1f03ee256a0d4c6a901ce1bd20d3c2b30bca0dfc41680e71295062e65d8105805607f2077c1bd11b90026004846f08da062c28b840d010d002600480ef05060b7c36682f30a760f02077c57b10660e72004c57b003a00242a1850f09f60d3c196830f093e)))) (q (q (ReplayFast.packedGroup 6 0x30945ee8c2f02fe1ad41cd4019800a001c1d98ce30031023601a820b000a01fc031803b811a023c01d83b9026e27ba047c1d313e607dc4a4408d87660ed40d581d2803300640454025804a00041ad8087000a0ee422040258056036c01284c701e9022e62d833f18b901f60d18084807700ec0024019803201f44a6404d899620a2004c3f5001100660268018800300040044089809a030a03cc0790011021e32f80088107013410640818c72002203ac04d00e901f6026817a80f701340844073809a042a038c04d022d01be109800880db0e34004406b809a0c7a034c4230011019e364800880cb089c00440618ae6002202fc55b001101762ac800880ab013407b4053809a2712028c04d138d013e02688d0809701343f44049809a233a020c04d11b100e602689e2806701344ec4031809a201a017c04d057a1fa2016c04d0f3100762168008801732d4004400598d6014c004805d005a00c4635800100fe013c08d8127006a04b402f8c0b17f22f840558c2718ae032c017817f049a002c0028337067202d2005c00900ba046c605812d184e049c5fc803517c2002c01c802d084e00ac03f81c503da08c42f181fb03ea007403d4005837a0cec0024031801200b403f804f0016017421683df03de31a41188c6b027a0c1c08d8127006a04b401c8c0b17f22f8461381f1019600cc0b281c5008100b60058cdd0037157c004400b8012006c000800b005a315c02f814900fe0024026801b0d5a00040168c5704e61924123402d8016086c618400b8012013402e842700160024356801d809a06b419e8c6a8037006c24b8009009a30c400d801d1732017421784270432315c1398271000e120a00ec009009a01742178427085a046c0938035025a302c5fc8c27019601c402480630656012c12a8c6917c231c41bf80c502ee106200dcc3100ba08c400e8c5700362f840168b990236049c0968c0b17f2309c0bf82f5034100b610c8054803708c401a8b99043200b40e9800900ba10bc21386eb003500b60048b99005a16bc2d082190162141c356821504c6313c126864900fd0076026805d162e00c45f08035017e008413b801d014e04f200ec00900ba10bc2138b17000e16440f3801c806300241188c3100ba00c403086ad04da014408d8127025a019c2fb8c0b17f2309c634800d0196059410385b100fe31ac18381b680a3002402e842d173201540a4807f040e014409e4061846230c402f8b99043a0156004805d085a012c1be805480bf01340a9405d98d60d34639405b884e002202cc04d0739015e2a5804d80ae0022025c32b039631a2024c0350f85011e05e83d6807f135c27287f4807b0d741a18bb080770ee40a7403780a62e54029809480571ab400440138012013401f844b0d92079a007c5790013022c009800f001200ec22a8104802700dc272808e801300ac040803d0012011c1fc805908fa001c2bd804900da004c03083c50516012a023c02b00b600ac15e805900c2001c004847d002601b404b80470079016e15e807280b30e94040802a8013067c045804900120212024c2bd0057022c0cf800900ba041402f802b009a0164003805b00d615ec3038015082a05c4032402b807a0174082800700b6017c1db857b00d200ac26c804880d7001c044406980fa017c303843d002a020c145406586321054301405386a20d245cc401b89ca135c00d404786d2011a026ccbb0e3e0412009c08500260402025c0150041011e18c85bb0bea0e1a004c009020901060b385b0802b112400a403f888a005201bc091011900160268004801f003c0488100801f141c0cb803700a6003c0488105033e0404020803f016501060808009010a01a4247804100c20f2465d80f300e60a4c0ab832305ae034c0324041820201b40048085076e0f6c02084a11ab21ccc18c838907c601bc07081b10d65010631a83db010a1ccc12e403f899a00fa007c091002a014c0078100806f01040808053001e005401b8608808317fc03582bb00d1004e1db806c801f00f4115806d033a004c0204007800e15943c28090800f02442ac822f0ae615ec1d08001009602640078007022615ec023400f812211bc04d8001001e021a04cc0910ab202642b94047808e0cc204dc7450121026621680908097024433780910ab208bc2b9800100960cac089409788ce0052048c19f0bfe022a020c041058201a2047c2bd009100ae01580f8811b00ac188408b8056075a044c02b02b9020e0158184810300ac1bd407d8056265a039c02b11ed01b601588e480d700ac46b406980562302032c02b1155018601588ee80bb00ac4c3405b8056270202cc02b1321014e0158920809300ac408404180561e8201fc02b0ff900f60158371137900960aa81ba803f012400a4019850a05ec044400f884e11b40c582b7082e01ac0d781468013151c04080090032007c004808100320cac2a380e5008200fc01a82008017116407b4007801a002c007802505020f6401e4003800e000a025c007031101260038692808f001c1bb4045800e322a021c00702d9010600383e0807b001c29f403b800e328a012c00d001e1262010c0070b05007622380148033001c22781b90092322c0418381008a00f40f8814a802b064401d801d00421c5c2038015004a197417e8709109227e416780190766) (ReplayFast.packedGroup 4 0x1cc26c807a801b006c036400b892a1e8c02540098026011a001c07309ca004c0338003001601cc01f8407001201c416183b900ae020c3a4400b802a002c00c835a80170054001800b0012004402a8051001a005c11080388023004c01280150006019c2038009058600444768749002f019c0108317002d009600a800900f9005627280150032036a00ac009000600540338021080e006c0a8806d007a180c6ac8635009a01bc03840198af6011200ac01300ad000e02c857b008a004c03380190042006c02e801700b200540768002801b003402983b50065007602a8057063a1e1c6554013803a004c2798060800b05d4002402380d60012010c131000900660978004801f00bc0184005810200dc002811b001d00361dc83b300a10016015800d004a021c00c80050046125c000814102b208c421e80210656072c5c9802702de00a45ee4027972605040ac80290266010c5ee4023810e003400c80050002009c0118001018204f2013c087001a00640028001012608242c9813c800b001401d820b00fd0066012800d02820112006c00f003a021c0128127025a0234000803500c60cac00280070032003466f807501150036007801d010e0094093812d011a00d40008063065600644248159023e17dc0068027041201fc03b831d180e)) (q (ReplayFast.packedGroup 2 0x43fa831d003e03ac3a483b30fd5000e00684d309be0004484806500be006c03c85fd010a004c26f800d000e24444748003004623c416283ef022a21bc0028008800700540038002802b00440248015009e0104006801300ca101c02d801c802b0124263804a80230004006c073005a1334044800d005a) (q (ReplayFast.packedGroup 1 0x60068003000a01a43f7801300061fb400087f5063a102c6558617190e001c24a85510016162a002c003092e000c00680db0026000c3f68085082a) (ReplayFast.packedGroup 0 0x1100020b0c03d84df001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19220 : (runProg 6 (evenMask 217) (s19220,get4 s19220 0) p19220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h87 h90 h93 h99 h104 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u100 := (R u36 Z1818 36)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s19220 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5088 u84 84) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,Z5762,Z943,Z943⟩,⟨(R u111 Z2222 111),(R Z7197 u104 104),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3570⟩,⟨⟨Z292,(R Z5230 u93 93),Z292,Z292⟩,⟨(R (R Z1282 u90 90) u93 93),Z6172,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7823 u99 99) u104 104),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z4104⟩,⟨⟨(R u76 Z525 76),(R Z5398 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6500,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R Z2875 u87 87) u117 117),(R Z4388 u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z5534 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1928,(R Z6811 u99 99),Z1928,Z1928⟩,(R u126 Z3205 126),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5125 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5854,Z1023,Z1023⟩,⟨(R u76 Z2272 76),Z7384,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3716⟩,⟨⟨(R u71 Z329 71),Z5301,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1386,Z6248,Z1386,Z1386⟩,(R (R Z2608 u116 116) u118 118),(R Z4172 u84 84)⟩,⟨⟨(R u76 Z584 76),(R Z5417 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1744,(R Z6584 u104 104),Z1744,Z1744⟩,(R u121 Z2949 121),Z4444⟩,⟨⟨(R Z779 u12 12),(R Z5567 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1987 7),Z6850,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3326,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5163 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5990 u28 28),Z1114,Z1114⟩,⟨Z2346,(R (R Z7592 u28 28) u104 104),Z2346,Z2346⟩,Z3806⟩,⟨⟨(R u71 Z365 71),(R (R Z5338 u90 90) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6324 u99 99),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u52 Z2667 52),(R Z4275 u90 90)⟩,⟨⟨Z609,Z5442,Z609,Z609⟩,⟨(R u36 Z1820 36),Z6718,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u126 (R u121 Z2992 121) 126),Z4600⟩,⟨⟨Z804,(R Z5584 u93 93),Z804,Z804⟩,⟨(R u57 Z2089 57),Z6892,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3388,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5185 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,Z6046,Z1203,Z1203⟩,⟨(R u111 Z2434 111),(R Z7737 u28 28),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3880⟩,⟨⟨Z440,(R (R Z5369 u90 90) u117 117),Z440,Z440⟩,⟨Z1589,Z6416,Z1589,Z1589⟩,(R u52 (R u36 Z2683 36) 52),Z4330⟩,⟨⟨Z663,Z5500,Z663,Z663⟩,⟨(R u36 Z1836 36),Z6766,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u121 Z3055 121),Z4708⟩,⟨⟨Z875,Z5644,Z875,Z875⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6996 u28 28) u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3471,(R Z5070 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5109 u84 84) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z5777,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2243,(R Z7251 u28 28),Z2243,Z2243⟩,Z3610⟩,⟨⟨Z296,(R Z5234 u93 93),Z296,Z296⟩,⟨Z1358,Z6188,Z1358,Z1358⟩,(R u111 Z2487 111),(R Z4132 u84 84)⟩,⟨⟨Z545,(R Z5403 u90 90),Z545,Z545⟩,⟨(R u1 Z1666 1),(R Z6516 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2885 52),(R Z4397 u93 93)⟩,⟨⟨(R u71 Z733 71),(R Z5541 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6817,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z3233 u61 61) u64 64),Z4935⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5143 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,Z5954,Z1049,Z1049⟩,⟨Z2280,(R (R Z7469 u99 99) u104 104),Z2280,Z2280⟩,Z3735⟩,⟨⟨(R u7 Z336 7),(R (R Z5323 u90 90) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,(R Z6268 u99 99),Z1393,Z1393⟩,(R u52 Z2619 52),(R Z4184 u84 84)⟩,⟨⟨(R u76 Z588 76),(R Z5424 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1758,Z6614,Z1758,Z1758⟩,(R u121 Z2953 121),Z4464⟩,⟨⟨(R u76 Z785 76),(R Z5571 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6857,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3352,(R Z4966 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z5169 u84 84),Z88,Z88⟩,⟨(R (R Z1128 u94 94) u118 118),Z6000,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u126 Z2384 126),(R (R Z7613 u99 99) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3833⟩,⟨⟨Z387,(R Z5343 u90 90),Z387,Z387⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6352,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u52 Z2671 52),(R Z4284 u90 90)⟩,⟨⟨Z626,Z5461,Z626,Z626⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6732,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u57 Z3019 57),Z4650⟩,⟨⟨(R u1 Z817 1),Z5606,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2115 121),Z6901,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3415,Z5037⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5195 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R Z6076 u99 99),Z1222,Z1222⟩,⟨(R u111 Z2440 111),(R (R Z7743 u28 28) u104 104),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3885⟩,⟨⟨(R u76 Z470 76),(R Z5376 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1603 u87 87) u93 93),Z6436,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,Z2735,Z4344⟩,⟨⟨Z683,Z5508,Z683,Z683⟩,⟨Z1879,(R Z6786 u99 99),Z1879,Z1879⟩,(R u121 Z3059 121),Z4724⟩,⟨⟨Z897,Z5651,Z897,Z897⟩,⟨Z2173,Z7040,Z2173,Z2173⟩,Z3500,(R (R Z5075 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5113 u84 84) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 Z974 52),Z5820,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2248,Z7295,Z2248,Z2248⟩,Z3672⟩,⟨⟨(R u7 Z317 7),(R Z5243 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1370,(R Z6208 u99 99),Z1370,Z1370⟩,(R u121 Z2541 121),(R Z4146 u84 84)⟩,⟨⟨(R u76 Z576 76),(R Z5407 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1695 65),(R (R Z6544 u28 28) u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u71 Z742 71),(R Z5549 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6832 u99 99),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R Z3259 u128 128),(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5151 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z5968,Z1076,Z1076⟩,⟨(R Z2289 u100 100),(R (R Z7526 u28 28) u104 104),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3756⟩,⟨⟨(R u7 Z340 7),(R (R Z5330 u90 90) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z1439 76),Z6292,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2632,(R Z4200 u93 93)⟩,⟨⟨(R u76 Z592 76),(R Z5429 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1762 u100 100),(R Z6652 u99 99),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2957 121),Z4548⟩,⟨⟨(R u76 Z796 76),(R Z5575 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z2036 36),(R (R Z6864 u99 99) u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3372,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5176 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6010 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2391 126),(R Z7648 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3859⟩,⟨⟨(R u65 Z418 65),(R Z5347 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,Z6368,Z1554,Z1554⟩,(R u52 Z2675 52),(R Z4295 u90 90)⟩,⟨⟨Z647,Z5481,Z647,Z647⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z6743 u104 104),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u57 Z3030 57),Z4668⟩,⟨⟨(R u65 Z845 65),Z5615,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2123 121),Z6933,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3427,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨Z268,(R Z5203 u90 90),Z268,Z268⟩,⟨(R (R Z1229 u84 84) u87 87),Z6100,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u111 Z2448 111),(R (R Z7754 u28 28) u104 104),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3947⟩,⟨⟨(R u76 Z481 76),(R Z5384 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u30 Z1609 30),Z6460,(R u30 Z1609 30),(R u30 Z1609 30)⟩,Z2830,Z4360⟩,⟨⟨(R Z699 u94 94),(R Z5513 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1899,(R Z6796 u28 28),Z1899,Z1899⟩,Z3107,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5741,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2185,Z7069,Z2185,Z2185⟩,Z3519,(R (R Z5080 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5121 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R Z5832 u117 117),Z982,Z982⟩,⟨(R u36 Z2256 36),(R Z7327 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3708⟩,⟨⟨(R u71 Z322 71),Z5275,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,Z6232,Z1376,Z1376⟩,(R Z2556 u117 117),(R Z4162 u84 84)⟩,⟨⟨(R u76 Z580 76),(R (R Z5412 u90 90) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u36 Z1723 36),(R Z6556 u28 28),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u57 Z2939 57),(R Z4415 u93 93)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5560 u93 93),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6843 u28 28) u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3321,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5158 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z5980,Z1088,Z1088⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7583 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3762⟩,⟨⟨(R u7 Z344 7),(R (R Z5334 u90 90) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,Z6304,Z1461,Z1461⟩,(R (R Z2662 u99 99) u116 116),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u76 Z596 76),Z5438,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u36 Z1767 36),(R Z6688 u104 104),(R u36 Z1767 36),(R u36 Z1767 36)⟩,(R u121 Z2961 121),Z4570⟩,⟨⟨Z800,(R Z5580 u93 93),Z800,Z800⟩,⟨(R u36 Z2047 36),(R Z6874 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3382,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5181 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1146 7),Z6032,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u111 Z2428 111),(R (R Z7713 u99 99) u104 104),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3864⟩,⟨⟨(R u65 Z427 65),(R Z5351 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1574,Z6400,Z1574,Z1574⟩,(R u52 Z2679 52),(R Z4306 u90 90)⟩,⟨⟨Z652,Z5488,Z652,Z652⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6758,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R u121 Z3045 121),(R Z4696 u117 117)⟩,⟨⟨(R u65 Z853 65),Z5635,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2131,(R Z6977 u104 104),Z2131,Z2131⟩,Z3445,(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z288,(R Z5222 u93 93),Z288,Z288⟩,⟨(R u57 Z1239 57),Z6126,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2452 111),(R Z7799 u99 99),(R u111 Z2452 111),(R u111 Z2452 111)⟩,(R Z4067 u93 93)⟩,⟨⟨(R Z514 u12 12),(R Z5391 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1638,Z6480,Z1638,Z1638⟩,Z2850,(R Z4372 u93 93)⟩,⟨⟨(R Z704 u94 94),(R (R Z5517 u93 93) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1922 u117 117),Z6806,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z3123 u116 116) u128 128),(R Z4915 u84 84)⟩,⟨⟨Z928,Z5753,Z928,Z928⟩,⟨Z2189,(R (R Z7132 u28 28) u104 104),Z2189,Z2189⟩,Z3545,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5089 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,Z5763,Z958,Z958⟩,⟨(R u111 Z2228 111),Z7215,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3572⟩,⟨⟨Z293,(R (R Z5231 u93 93) u117 117),Z293,Z293⟩,⟨(R (R Z1312 u28 28) u58 58),Z6176,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z4114⟩,⟨⟨(R u76 Z526 76),(R (R Z5399 u90 90) u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6508 u99 99),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2876 u87 87),(R Z4391 u93 93)⟩,⟨⟨(R u7 Z716 7),(R Z5537 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1931,Z6812,Z1931,Z1931⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5138 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z5855,Z1044,Z1044⟩,⟨Z2274,Z7411,Z2274,Z2274⟩,Z3718⟩,⟨⟨(R u71 Z331 71),Z5305,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,Z6252,Z1389,Z1389⟩,(R Z2611 u118 118),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u76 Z585 76),(R Z5418 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1746,Z6588,Z1746,Z1746⟩,(R u121 Z2950 121),Z4448⟩,⟨⟨(R Z780 u12 12),(R (R Z5568 u93 93) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1990 7),(R Z6851 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3337,(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5165 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5992 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u126 Z2377 126),(R Z7593 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3823⟩,⟨⟨(R u71 Z366 71),(R (R Z5339 u90 90) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6328,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u52 Z2668 52),(R Z4276 u90 90)⟩,⟨⟨Z615,Z5457,Z615,Z615⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6719,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u126 (R u121 Z2996 121) 126),Z4602⟩,⟨⟨Z808,(R Z5586 u93 93),Z808,Z808⟩,⟨(R u57 Z2095 57),(R Z6894 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3390,Z5005⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5186 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1205,Z6052,Z1205,Z1205⟩,⟨(R u111 Z2435 111),(R Z7740 u28 28),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3881⟩,⟨⟨Z459,(R Z5370 u90 90),Z459,Z459⟩,⟨Z1598,(R Z6424 u99 99),Z1598,Z1598⟩,(R u52 Z2684 52),Z4332⟩,⟨⟨(R u30 Z664 30),Z5502,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z6772 u99 99),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u121 Z3056 121),(R Z4712 u117 117)⟩,⟨⟨Z877,(R Z5647 u117 117),Z877,Z877⟩,⟨(R (R Z2162 u46 46) u58 58),Z7012,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3472,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5110 u84 84) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z5796,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u36 Z2244 36),(R (R Z7252 u28 28) u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3613⟩,⟨⟨(R u7 Z304 7),Z5236,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),Z6192,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2506 u104 104) u128 128),(R (R Z4133 u84 84) u93 93)⟩,⟨⟨(R u76 Z573 76),(R (R Z5404 u90 90) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u1 Z1672 1),Z6532,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2888,(R Z4400 u93 93)⟩,⟨⟨(R u71 Z736 71),(R Z5544 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1955,(R Z6819 u28 28),Z1955,Z1955⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5145 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5956,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u76 Z2281 76),(R Z7491 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3737⟩,⟨⟨(R u7 Z337 7),(R Z5325 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1426 76),Z6272,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u52 Z2620 52),(R Z4188 u84 84)⟩,⟨⟨(R u76 Z589 76),(R Z5426 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1759 u100 100),(R Z6632 u99 99),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2954 121),Z4534⟩,⟨⟨Z788,(R Z5572 u93 93),Z788,Z788⟩,⟨(R u71 Z2019 71),(R Z6858 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5172 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6002 u99 99),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2386 126),Z7622,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3840⟩,⟨⟨(R u1 Z389 1),(R Z5344 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6360,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u52 (R u36 Z2672 36) 52),(R Z4286 u90 90)⟩,⟨⟨Z629,Z5462,Z629,Z629⟩,⟨(R u36 Z1825 36),Z6733,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z3021 57),Z4654⟩,⟨⟨(R u1 Z823 1),Z5607,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2117 121),Z6919,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422,Z5045⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5200 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,Z6080,Z1223,Z1223⟩,⟨(R u111 Z2443 111),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3886⟩,⟨⟨Z473,(R (R Z5378 u90 90) u117 117),Z473,Z473⟩,⟨(R (R Z1605 u87 87) u93 93),Z6448,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,(R (R Z2740 u54 54) u61 61),Z4350⟩,⟨⟨Z689,(R Z5510 u93 93),Z689,Z689⟩,⟨Z1885,(R Z6788 u104 104),Z1885,Z1885⟩,(R u121 Z3060 121),Z4728⟩,⟨⟨Z909,Z5652,Z909,Z909⟩,⟨Z2177,Z7055,Z2177,Z2177⟩,Z3501,(R (R Z5077 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5114 u84 84) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z5823,Z976,Z976⟩,⟨(R u36 Z2250 36),Z7298,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3675⟩,⟨⟨(R u71 Z318 71),Z5245,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,Z6212,Z1372,Z1372⟩,(R u121 Z2542 121),(R Z4150 u84 84)⟩,⟨⟨(R u76 Z577 76),(R (R Z5408 u90 90) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1703 65),(R Z6548 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z5554 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6840 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3317,(R Z4943 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5152 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5972,Z1077,Z1077⟩,⟨Z2295,(R (R Z7547 u99 99) u104 104),Z2295,Z2295⟩,Z3758⟩,⟨⟨(R u7 Z341 7),(R (R Z5331 u90 90) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6294,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2639,(R Z4240 u117 117)⟩,⟨⟨(R u76 Z593 76),Z5432,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1763,(R Z6656 u104 104),Z1763,Z1763⟩,(R u121 Z2958 121),Z4554⟩,⟨⟨(R u76 Z797 76),(R (R Z5577 u93 93) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z2041 36),(R Z6865 u99 99),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3373,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5178 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z6012 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2393 126),(R (R Z7668 u99 99) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3860⟩,⟨⟨(R u65 Z421 65),(R (R Z5348 u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,(R Z6376 u99 99),Z1557,Z1557⟩,(R u52 (R u36 Z2676 36) 52),(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R Z649 u93 93),Z5482,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u36 Z1829 36),Z6751,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u57 Z3031 57),Z4676⟩,⟨⟨(R u65 Z847 65),Z5616,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2125 121),Z6934,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3428,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨Z269,(R (R Z5204 u90 90) u117 117),Z269,Z269⟩,⟨(R (R Z1230 u84 84) u87 87),Z6108,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u111 Z2449 111),(R (R Z7759 u28 28) u104 104),(R u111 Z2449 111),(R u111 Z2449 111)⟩,(R Z4052 u84 84)⟩,⟨⟨Z484,(R Z5385 u90 90),Z484,Z484⟩,⟨Z1614,(R Z6468 u99 99),Z1614,Z1614⟩,Z2836,Z4362⟩,⟨⟨(R Z701 u94 94),(R Z5514 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1902,Z6797,Z1902,Z1902⟩,(R (R Z3118 u116 116) u128 128),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5744,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2186,Z7070,Z2186,Z2186⟩,Z3521,(R (R Z5081 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5122 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 Z983 52),Z5838,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u36 Z2259 36),(R Z7353 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3710⟩,⟨⟨(R u71 Z324 71),Z5283,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1379,Z6236,Z1379,Z1379⟩,Z2560,(R Z4166 u84 84)⟩,⟨⟨(R u76 Z581 76),(R (R Z5413 u90 90) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u36 Z1724 36),(R Z6568 u28 28),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u57 Z2940 57),(R Z4416 u93 93)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5562 u93 93) u117 117),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1977,(R Z6844 u28 28),Z1977,Z1977⟩,Z3322,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5159 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,Z5984,Z1103,Z1103⟩,⟨(R u111 Z2323 111),(R Z7588 u28 28),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3763⟩,⟨⟨(R u71 Z361 71),(R (R Z5335 u90 90) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6308,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R (R Z2663 u99 99) u116 116),(R Z4263 u90 90)⟩,⟨⟨(R u76 Z597 76),(R Z5439 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u36 Z1770 36),Z6713,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u121 Z2962 121),Z4582⟩,⟨⟨(R u76 Z801 76),(R (R Z5581 u93 93) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u36 Z2048 36),Z6888,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3384,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5182 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1148 7),Z6036,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 Z2430 111),(R Z7733 u28 28),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3866⟩,⟨⟨(R u65 Z428 65),(R Z5363 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1579,Z6404,Z1579,Z1579⟩,(R u52 (R u36 Z2680 36) 52),(R Z4307 u90 90)⟩,⟨⟨Z653,Z5491,Z653,Z653⟩,⟨(R u36 Z1833 36),(R Z6759 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u121 Z3046 121),Z4700⟩,⟨⟨(R u65 Z854 65),Z5636,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2136,(R Z6982 u28 28),Z2136,Z2136⟩,Z3446,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z289,(R Z5224 u93 93),Z289,Z289⟩,⟨(R u57 Z1248 57),Z6136,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2453 111),Z7804,(R u111 Z2453 111),(R u111 Z2453 111)⟩,(R Z4068 u93 93)⟩,⟨⟨(R Z515 u12 12),(R Z5395 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1640,Z6492,Z1640,Z1640⟩,Z2856,(R Z4383 u93 93)⟩,⟨⟨Z705,(R Z5518 u93 93),Z705,Z705⟩,⟨(R Z1923 u117 117),(R Z6808 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4916 u84 84)⟩,⟨⟨Z932,Z5754,Z932,Z932⟩,⟨Z2198,(R (R Z7153 u99 99) u104 104),Z2198,Z2198⟩,Z3546,(R (R Z5085 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5101 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5765,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2239 u99 99),(R Z7222 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3579⟩,⟨⟨Z294,(R Z5232 u93 93),Z294,Z294⟩,⟨Z1341,Z6180,Z1341,Z1341⟩,(R u111 Z2481 111),(R Z4124 u84 84)⟩,⟨⟨(R u76 Z529 76),(R Z5400 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6512,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R (R Z2877 u87 87) u117 117),(R Z4392 u93 93)⟩,⟨⟨(R u7 Z719 7),(R (R Z5538 u93 93) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1937,(R Z6813 u104 104),Z1937,Z1937⟩,Z3211,Z4924⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5141 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z5860,Z1046,Z1046⟩,⟨(R u76 Z2275 76),(R Z7445 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3719⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5313 u90 90) u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1390,(R Z6256 u28 28),Z1390,Z1390⟩,(R (R Z2612 u116 116) u118 118),(R Z4180 u84 84)⟩,⟨⟨(R u76 Z586 76),(R Z5420 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1755,Z6600,Z1755,Z1755⟩,(R u121 Z2951 121),Z4450⟩,⟨⟨Z782,(R Z5569 u93 93),Z782,Z782⟩,⟨(R u7 Z1993 7),Z6855,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3341,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5166 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5996,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u126 Z2380 126),(R Z7596 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3825⟩,⟨⟨(R u71 Z368 71),(R Z5341 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6332 u104 104),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u52 (R u36 Z2669 36) 52),(R Z4279 u90 90)⟩,⟨⟨Z620,Z5459,Z620,Z620⟩,⟨(R u36 Z1822 36),(R Z6724 u99 99),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u126 (R u121 Z2997 121) 126),Z4614⟩,⟨⟨Z811,Z5601,Z811,Z811⟩,⟨(R u57 Z2097 57),(R Z6896 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3412,Z5007⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5190 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1206,(R Z6064 u28 28),Z1206,Z1206⟩,⟨(R u111 Z2437 111),(R (R Z7741 u28 28) u99 99),(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3882⟩,⟨⟨(R Z462 u12 12),(R Z5371 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1600 u87 87) u93 93),Z6428,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u52 (R u36 Z2685 36) 52),Z4334⟩,⟨⟨Z679,(R Z5505 u117 117),Z679,Z679⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6780,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u121 Z3057 121),(R Z4716 u117 117)⟩,⟨⟨Z879,(R Z5648 u117 117),Z879,Z879⟩,⟨Z2164,(R (R Z7017 u99 99) u104 104),Z2164,Z2164⟩,Z3473,(R (R Z5073 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,Z5800,Z971,Z971⟩,⟨Z2245,(R (R Z7273 u99 99) u104 104),Z2245,Z2245⟩,Z3620⟩,⟨⟨(R u7 Z314 7),Z5237,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1365 u28 28),(R Z6196 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2518 57),(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u76 Z574 76),(R Z5405 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1692 65),(R Z6536 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 Z2897 52),(R Z4403 u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z5546 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1957,Z6820,Z1957,Z1957⟩,(R u111 Z3254 111),(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5146 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5960,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u76 Z2284 76),(R Z7517 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3738⟩,⟨⟨(R u7 Z338 7),(R (R Z5327 u90 90) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,(R Z6276 u104 104),Z1427,Z1427⟩,(R u52 Z2623 52),(R Z4192 u90 90)⟩,⟨⟨(R u76 Z590 76),(R (R Z5427 u93 93) u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1760 u100 100),(R (R Z6634 u99 99) u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2955 121),Z4542⟩,⟨⟨(R u76 Z790 76),(R (R Z5573 u93 93) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6859,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3355,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5173 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z6004 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2388 126),(R Z7643 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3854⟩,⟨⟨(R u1 Z392 1),(R Z5345 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6362 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u52 Z2673 52),(R Z4288 u90 90)⟩,⟨⟨Z632,Z5463,Z632,Z632⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6736,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u57 Z3022 57),Z4662⟩,⟨⟨(R u65 Z840 65),Z5610,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2119 121),Z6920,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5201 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,(R Z6084 u104 104),Z1224,Z1224⟩,⟨(R u111 Z2444 111),(R (R Z7750 u28 28) u99 99),(R u111 Z2444 111),(R u111 Z2444 111)⟩,(R Z3918 u93 93)⟩,⟨⟨(R u76 Z477 76),(R Z5379 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1606,Z6452,Z1606,Z1606⟩,Z2825,Z4352⟩,⟨⟨Z693,(R Z5511 u93 93),Z693,Z693⟩,⟨Z1893,Z6793,Z1893,Z1893⟩,Z3071,Z4732⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5715,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2180,Z7056,Z2180,Z2180⟩,Z3503,(R (R Z5078 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5117 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z977 52),(R Z5828 u117 117),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u36 Z2253 36),Z7320,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3689⟩,⟨⟨(R u71 Z319 71),Z5246,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,(R Z6216 u104 104),Z1373,Z1373⟩,(R u121 Z2547 121),(R Z4154 u84 84)⟩,⟨⟨(R u76 Z578 76),(R Z5409 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1704 65),(R (R Z6550 u28 28) u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5555 u93 93) u117 117),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6841 u28 28) u99 99),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3318,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5155 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,Z5974,Z1079,Z1079⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7572,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3759⟩,⟨⟨(R u7 Z342 7),(R (R Z5332 u90 90) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1450 30),Z6296,(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R (R Z2660 u99 99) u116 116),(R Z4256 u90 90)⟩,⟨⟨(R u76 Z594 76),Z5435,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1764 u100 100),Z6672,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2959 121),Z4555⟩,⟨⟨Z798,(R Z5578 u93 93),Z798,Z798⟩,⟨(R u36 Z2042 36),(R Z6868 u99 99),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3375,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5179 u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z6016,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2394 126),Z7674,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3861⟩,⟨⟨(R u65 Z422 65),(R Z5349 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1560,(R Z6384 u104 104),Z1560,Z1560⟩,(R u52 Z2677 52),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R Z650 u93 93),Z5483,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6752,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R u57 Z3032 57),Z4688⟩,⟨⟨(R u65 Z849 65),Z5630,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2126 121),Z6937,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3441,(R Z5060 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5206 u90 90),Z270,Z270⟩,⟨(R (R Z1231 u84 84) u87 87),Z6112,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u111 Z2450 111),(R (R Z7777 u99 99) u104 104),(R u111 Z2450 111),(R u111 Z2450 111)⟩,(R Z4059 u90 90)⟩,⟨⟨(R Z491 u90 90),(R (R Z5386 u90 90) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u30 Z1620 30),Z6472,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2839,Z4364⟩,⟨⟨(R Z702 u94 94),(R Z5515 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1920 u117 117),(R Z6799 u99 99),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z3119 u116 116) u128 128),(R Z4908 u84 84)⟩,⟨⟨Z919,Z5746,Z919,Z919⟩,⟨Z2187,Z7073,Z2187,Z2187⟩,Z3522,(R (R Z5082 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5123 u84 84) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z986 52),Z5841,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2269,(R Z7358 u28 28),Z2269,Z2269⟩,Z3712⟩,⟨⟨(R u71 Z326 71),Z5292,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1381,Z6240,Z1381,Z1381⟩,Z2596,(R Z4168 u84 84)⟩,⟨⟨(R u76 Z582 76),(R (R Z5414 u90 90) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u36 Z1726 36),(R Z6576 u99 99),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u57 Z2945 57),(R Z4420 u93 93)⟩,⟨⟨Z758,(R Z5564 u93 93),Z758,Z758⟩,⟨(R u7 Z1981 7),(R Z6847 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3323,(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5160 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z5986,Z1105,Z1105⟩,⟨(R u111 Z2332 111),(R (R Z7590 u28 28) u99 99),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3789⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z6312 u28 28),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R (R Z2664 u99 99) u116 116),(R Z4264 u90 90)⟩,⟨⟨(R u76 Z598 76),Z5440,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u36 Z1773 36),Z6715,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 Z2963 121),Z4584⟩,⟨⟨(R u76 Z802 76),(R (R Z5582 u93 93) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z2054,Z6889,Z2054,Z2054⟩,Z3385,(R Z4977 u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z5183 u84 84) u117 117),Z194,Z194⟩,⟨(R u7 Z1149 7),Z6040,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u111 Z2432 111),(R (R Z7734 u28 28) u99 99),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3868⟩,⟨⟨(R u65 Z430 65),(R Z5365 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1585,Z6408,Z1585,Z1585⟩,(R u52 Z2681 52),(R Z4308 u90 90)⟩,⟨⟨Z654,Z5493,Z654,Z654⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6764,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u121 Z3047 121),Z4702⟩,⟨⟨(R u65 Z856 65),Z5637,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2151,(R Z6993 u28 28),Z2151,Z2151⟩,Z3469,(R Z5067 u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5227 u93 93),Z290,Z290⟩,⟨(R u121 Z1276 121),Z6154,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,(R Z7808 u104 104),Z2454,Z2454⟩,Z4072⟩,⟨⟨Z519,(R Z5396 u90 90),Z519,Z519⟩,⟨Z1649,(R Z6494 u28 28),Z1649,Z1649⟩,Z2857,(R Z4384 u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z5519 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1924,Z6809,Z1924,Z1924⟩,(R u126 (R u121 Z3156 121) 126),(R Z4919 u84 84)⟩,⟨⟨Z938,Z5755,Z938,Z938⟩,⟨(R Z2210 u47 47),Z7173,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3548,(R (R Z5086 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5102 u84 84) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5772,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2242,(R Z7249 u28 28),Z2242,Z2242⟩,Z3608⟩,⟨⟨Z295,(R Z5233 u93 93),Z295,Z295⟩,⟨Z1355,Z6184,Z1355,Z1355⟩,(R u111 Z2484 111),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z535,(R Z5401 u90 90),Z535,Z535⟩,⟨(R u1 Z1663 1),(R Z6514 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2878,(R Z4396 u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z5540 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6814,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),Z4931⟩⟩,⟨⟨⟨Z35,(R Z5142 u84 84),Z35,Z35⟩,⟨Z1047,Z5866,Z1047,Z1047⟩,⟨(R u76 Z2278 76),(R (R Z7448 u28 28) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3722⟩,⟨⟨(R u7 Z335 7),(R Z5314 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,Z6260,Z1391,Z1391⟩,Z2613,(R Z4182 u84 84)⟩,⟨⟨(R u76 Z587 76),(R Z5423 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1757,(R Z6610 u104 104),Z1757,Z1757⟩,(R u121 Z2952 121),Z4452⟩,⟨⟨(R Z783 u12 12),(R Z5570 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1996 7),(R Z6856 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3351,Z4961⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5167 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5998,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u126 Z2382 126),(R Z7612 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3830⟩,⟨⟨(R Z386 u104 104),(R Z5342 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6348,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u52 Z2670 52),(R Z4283 u90 90)⟩,⟨⟨Z625,(R Z5460 u117 117),Z625,Z625⟩,⟨(R u36 Z1823 36),(R Z6726 u104 104),(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z3018,Z4644⟩,⟨⟨(R u1 Z814 1),Z5605,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2112 121),Z6897,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3413,Z5019⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5194 u90 90) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1207,Z6068,Z1207,Z1207⟩,⟨(R u111 Z2439 111),(R Z7742 u28 28),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3883⟩,⟨⟨(R u76 Z467 76),(R Z5375 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z6432 u104 104),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,(R u52 (R u36 Z2686 36) 52),Z4342⟩,⟨⟨Z680,Z5507,Z680,Z680⟩,⟨Z1871,Z6781,Z1871,Z1871⟩,(R u121 Z3058 121),(R Z4720 u117 117)⟩,⟨⟨Z882,(R Z5649 u117 117),Z882,Z882⟩,⟨Z2171,Z7037,Z2171,Z2171⟩,Z3498,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5112 u84 84) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z5804,Z973,Z973⟩,⟨(R u36 Z2247 36),Z7294,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3663⟩,⟨⟨(R u7 Z316 7),Z5241,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1369,Z6200,Z1369,Z1369⟩,(R u121 Z2535 121),(R Z4140 u84 84)⟩,⟨⟨(R u76 Z575 76),(R Z5406 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1694 65),(R Z6538 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z4404 u93 93)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5547 u93 93) u117 117),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1968,(R Z6822 u99 99),Z1968,Z1968⟩,(R u111 Z3257 111),(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5148 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5964,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u76 Z2287 76),(R Z7523 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3739⟩,⟨⟨(R u7 Z339 7),(R (R Z5329 u90 90) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1430 76),Z6280,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2625,(R Z4197 u93 93)⟩,⟨⟨(R u76 Z591 76),(R Z5428 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1761 u100 100),(R (R Z6636 u99 99) u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2956 121),Z4546⟩,⟨⟨(R u76 Z795 76),(R Z5574 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z2035 36),(R Z6863 u99 99),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3357,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5175 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z6008,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2390 126),(R (R Z7647 u28 28) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3858⟩,⟨⟨(R u1 Z398 1),(R Z5346 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z6364 u28 28),Z1553,Z1553⟩,(R u52 (R u36 Z2674 36) 52),(R Z4294 u90 90)⟩,⟨⟨(R Z646 u93 93),Z5473,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u36 Z1827 36),(R Z6741 u99 99),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u57 Z3029 57),Z4666⟩,⟨⟨(R u65 Z843 65),(R Z5613 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2121 121),Z6923,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3425,(R Z5051 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5202 u90 90),Z247,Z247⟩,⟨Z1228,Z6088,Z1228,Z1228⟩,⟨(R u111 Z2446 111),(R (R Z7753 u28 28) u99 99),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3931⟩,⟨⟨(R u76 Z479 76),(R Z5380 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u30 Z1608 30),(R Z6456 u28 28),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2827,(R Z4356 u117 117)⟩,⟨⟨Z696,(R Z5512 u93 93),Z696,Z696⟩,⟨Z1898,Z6794,Z1898,Z1898⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4904 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5733,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2183,Z7059,Z2183,Z2183⟩,Z3505,(R (R Z5079 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5120 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z980 52),Z5829,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2254,(R Z7325 u99 99),Z2254,Z2254⟩,Z3707⟩,⟨⟨(R u71 Z320 71),Z5262,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,Z6220,Z1375,Z1375⟩,(R u121 Z2548 121),(R Z4156 u84 84)⟩,⟨⟨(R u76 Z579 76),(R Z5410 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1712,(R (R Z6552 u28 28) u104 104),Z1712,Z1712⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z4412 u93 93)⟩,⟨⟨(R u71 Z748 71),(R Z5557 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1975 u118 118),(R Z6842 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3319,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5157 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,Z5976,Z1082,Z1082⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z7573 u104 104),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3760⟩,⟨⟨(R u7 Z343 7),(R (R Z5333 u90 90) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1455 30),Z6300,(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R Z2661 u116 116),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u76 Z595 76),Z5436,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u36 Z1766 36),(R Z6674 u104 104),(R u36 Z1766 36),(R u36 Z1766 36)⟩,(R u121 Z2960 121),Z4562⟩,⟨⟨Z799,(R Z5579 u93 93),Z799,Z799⟩,⟨Z2044,(R Z6869 u104 104),Z2044,Z2044⟩,Z3376,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5180 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),Z6028,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2396,(R (R Z7692 u28 28) u104 104),Z2396,Z2396⟩,Z3863⟩,⟨⟨(R u65 Z424 65),(R Z5350 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1566,Z6386,Z1566,Z1566⟩,(R u52 (R u36 Z2678 36) 52),(R Z4304 u90 90)⟩,⟨⟨(R Z651 u93 93),Z5487,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u36 Z1831 36),(R Z6757 u99 99),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z3034 57),Z4692⟩,⟨⟨(R u65 Z851 65),Z5631,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2128 121),Z6959,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443,(R Z5063 u84 84)⟩⟩,⟨⟨⟨Z287,(R Z5207 u90 90),Z287,Z287⟩,⟨(R (R Z1233 u84 84) u87 87),Z6114,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u111 Z2451 111),(R (R Z7798 u99 99) u104 104),(R u111 Z2451 111),(R u111 Z2451 111)⟩,(R Z4060 u90 90)⟩,⟨⟨Z493,(R Z5388 u90 90),Z493,Z493⟩,⟨Z1637,(R Z6476 u104 104),Z1637,Z1637⟩,Z2849,(R Z4371 u93 93)⟩,⟨⟨(R Z703 u94 94),(R Z5516 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1921 u117 117),(R Z6801 u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R Z3120 u128 128),(R Z4912 u84 84)⟩,⟨⟨Z926,Z5750,Z926,Z926⟩,⟨Z2188,Z7095,Z2188,Z2188⟩,Z3524,(R (R Z5083 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5124 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z989 52),Z5844,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2271,(R (R Z7378 u99 99) u104 104),Z2271,Z2271⟩,Z3713⟩,⟨⟨(R u71 Z327 71),Z5298,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1384,Z6244,Z1384,Z1384⟩,(R (R Z2607 u116 116) u118 118),(R Z4170 u84 84)⟩,⟨⟨(R u76 Z583 76),(R Z5415 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1729,Z6580,Z1729,Z1729⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4432⟩,⟨⟨Z774,(R Z5565 u93 93),Z774,Z774⟩,⟨(R u7 Z1984 7),(R Z6849 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3324,(R Z4949 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5162 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z5988,Z1108,Z1108⟩,⟨(R u111 Z2336 111),(R Z7591 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3803⟩,⟨⟨(R u71 Z363 71),(R (R Z5337 u90 90) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6316,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R Z2665 u99 99),(R Z4272 u90 90)⟩,⟨⟨Z599,Z5441,Z599,Z599⟩,⟨(R u36 Z1819 36),Z6716,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2964 121),Z4598⟩,⟨⟨(R u76 Z803 76),(R (R Z5583 u93 93) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u57 Z2086 57),(R Z6891 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386,(R Z4978 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5184 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z6044,Z1182,Z1182⟩,⟨(R u111 Z2433 111),(R Z7735 u28 28),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3875⟩,⟨⟨Z436,(R Z5367 u90 90),Z436,Z436⟩,⟨Z1586,(R Z6412 u28 28),Z1586,Z1586⟩,(R u52 (R u36 Z2682 36) 52),(R Z4316 u93 93)⟩,⟨⟨Z657,(R Z5499 u117 117),Z657,Z657⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6765,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R u121 Z3048 121),Z4704⟩,⟨⟨Z864,Z5638,Z864,Z864⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6995 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3470,(R Z5068 u84 84)⟩⟩,⟨⟨⟨Z291,(R Z5228 u93 93),Z291,Z291⟩,⟨(R u121 Z1277 121),Z6168,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2472,(R Z7822 u99 99),Z2472,Z2472⟩,Z4094⟩,⟨⟨(R u76 Z522 76),(R Z5397 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6496 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2859,(R Z4387 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z5520 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1925,Z6810,Z1925,Z1925⟩,(R u126 Z3198 126),(R Z4920 u84 84)⟩,⟨⟨Z940,Z5759,Z940,Z940⟩,⟨Z2213,Z7175,Z2213,Z2213⟩,Z3550,(R (R Z5087 u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19220 ok19220)
