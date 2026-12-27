import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s21754 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102260219002934) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 8191246162823429537812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 46734814781461) (lf 3277083)) (node (node (lf 11543904397) (lf 1144019866924777536) (lf 11543904397) (lf 11543904397)) (node (lf 11879686289) (lf 882806693175001126) (lf 11879686289) (lf 11879686289)) (lf 15369789603) (lf 1026919677798285323)) (node (node (lf 83418980732527781374738436) (lf 5903624711100845686792) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823350956091) (lf 1071971067906293840) (lf 69823350956091) (lf 69823350956091)) (lf 69826572574823) (lf 1116998268757737496)) (node (node (lf 10625473221738958618640) (lf 7010429357724455305228) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 5973352519) (lf 8121147447) (lf 8412526040109193527340))) (node (node (node (lf 1335443) (lf 125351037141046) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 855785094336987158) (lf 26941055082509) (lf 26941055082509)) (lf 1108007568621060294) (lf 3244331)) (node (node (lf 1695889) (lf 139646433132620) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 7674737340853250474026) (lf 12550840499) (lf 12550840499)) (lf 15369535652) (lf 1026926274868150283)) (node (node (lf 18143619768329) (lf 5903651732698609958920) (lf 18143619768329) (lf 18143619768329)) (lf 1581121) (lf 132507192058031) (lf 1117018059967332376)) (node (node (lf 8338730055520019054755) (lf 7969714092754625363980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1663051) (lf 16712122552) (lf 1116987273641672748))) (node (node (node (lf 11074084997) (lf 1144040757645852726) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 720660609754202138) (lf 4228259887) (lf 4228259887)) (lf 51683154018330) (lf 3342673)) (node (node (lf 9731940489) (lf 1117021358502264916) (lf 9731940489) (lf 9731940489)) (node (lf 101167217918100) (lf 108864000032838) (lf 101167217918100) (lf 101167217918100)) (lf 1071983720075411622) (lf 131948911755288)) (node (node (lf 18143888236565) (lf 891813890416492552) (lf 18143888236565) (lf 18143888236565)) (lf 5033746499) (lf 1974385) (lf 5100716060)) (node (node (lf 15369412773) (lf 936825695286984716) (lf 15369412773) (lf 15369412773)) (lf 43985633050636) (lf 140203706269886) (lf 837768492375031860))) (node (node (node (lf 1122313) (lf 8486529196882861523002) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 7305793446681575456800) (lf 16040452263) (lf 16040452263)) (lf 14967054545) (lf 9060384792)) (node (node (lf 10134659219) (lf 9150666049822886068324) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1071961172301643838) (lf 34638576050203) (lf 34638576050203)) (lf 60480320979018) (lf 102258474139672)) (node (node (lf 6375596055) (lf 8191246156226359771144) (lf 6375596055) (lf 6375596055)) (lf 55531042086981) (lf 974931) (lf 125351037141020)) (node (node (lf 12416589991) (lf 7969714097152671875092) (lf 12416589991) (lf 12416589991)) (lf 13893198023) (lf 3244301) (lf 1116991671688134708)))) (node (node (node (node (lf 155659) (lf 105558753935414) (lf 155659) (lf 155659)) (node (lf 102815948431523) (lf 909808495569223700) (lf 102815948431523) (lf 102815948431523)) (lf 46734747664404) (lf 3244321)) (node (node (lf 647185) (lf 8855464081656258527296) (lf 647185) (lf 647185)) (node (lf 132503030833297) (lf 972878685722574886) (lf 132503030833297) (lf 132503030833297)) (lf 15772442819) (lf 102258474139659)) (node (node (lf 98966046916740) (lf 7453151213295266594824) (lf 98966046916740) (lf 98966046916740)) (lf 96114251522628260181950494) (lf 69826438291503) (lf 6040485912)) (node (node (lf 105563922088080) (lf 7674512144379207122956) (lf 105563922088080) (lf 105563922088080)) (lf 5973270537) (lf 17114800375) (lf 864785690750533676))) (node (node (node (lf 1089541) (lf 139646433132598) (lf 1089541) (lf 1089541)) (node (lf 26391299260428) (lf 855766399552307222) (lf 26391299260428) (lf 26391299260428)) (lf 1108007568620961942) (lf 3244337)) (node (node (lf 1695919) (lf 1117018059967332428) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 882802290967740464) (lf 12550824083) (lf 12550824083)) (lf 61029808136231) (lf 126450682986507)) (node (node (lf 48930482233365) (lf 7010483398720960593928) (lf 48930482233365) (lf 48930482233365)) (lf 4362469408) (lf 131407411994831) (lf 1117021358502264856)) (node (node (lf 55528894341157) (lf 7010528436916257636364) (lf 55528894341157) (lf 55528894341157)) (lf 99740291233317385788735498) (lf 69826438225983) (lf 9150620983040286703660))) (node (node (node (lf 13221601413) (lf 1117024657037197366) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 855768598575562778) (lf 7449468971) (lf 7449468971)) (lf 1576312102422429726) (lf 3342687)) (node (node (lf 10805715081) (lf 1080989262411497562) (lf 10805715081) (lf 10805715081)) (node (lf 34638307680295) (lf 7305793463174249873470) (lf 34638307680295) (lf 34638307680295)) (lf 66527500755045) (lf 94563637493784)) (node (node (lf 17594132414484) (lf 7231979435594699227144) (lf 17594132414484) (lf 17594132414484)) (lf 15235326147) (lf 62129454063665) (lf 136347495350300)) (node (node (lf 1368103) (lf 7453160227091591118868) (lf 1368103) (lf 1368103)) (lf 6376005711) (lf 3252619) (lf 864790090541957172))) (node (node (node (lf 106507) (lf 8855473085556978401338) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 909815092638990368) (lf 62126769446957) (lf 62126769446957)) (lf 1777825) (lf 126452897726488)) (node (node (lf 10403111059) (lf 9372063008604333998182) (lf 10403111059) (lf 10403111059)) (node (lf 32438948806682) (lf 7674755369545411149892) (lf 32438948806682) (lf 32438948806682)) (lf 131407411962059) (lf 6040240152)) (node (node (lf 12819112095) (lf 936823496263729160) (lf 12819112095) (lf 12819112095)) (lf 125357547602052) (lf 679987) (lf 136347495645212)) (node (node (lf 12416491657) (lf 828753600833699860) (lf 12416491657) (lf 12416491657)) (lf 16040714439) (lf 3260687) (lf 1053941275965472820)))) (node (node (node (node (lf 548899) (lf 1116998268757737526) (lf 548899) (lf 548899)) (node (lf 1053937981860438178) (lf 1071938082557460500) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14967054487) (lf 3162407)) (node (node (lf 385031) (lf 9150620994035402981440) (lf 385031) (lf 385031)) (node (lf 132504104607889) (lf 855775195645329446) (lf 132504104607889) (lf 132504104607889)) (lf 57181383442500) (lf 125351036895243)) (node (node (lf 84022336846697872777953286) (lf 666607518621007880) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 140200686117023) (lf 110621361578709332299202606) (lf 131948912214040)) (node (node (lf 2886000675) (lf 8781316788803793485836) (lf 2886000675) (lf 2886000675)) (lf 5436383241) (lf 2089207) (lf 7084387488397454164012))) (node (node (node (lf 4630585349) (lf 136347495645238) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 8191246163922941165590) (lf 792728653582860428) (lf 792728653582860428)) (lf 5973385241) (lf 3277119)) (node (node (lf 3288473613) (lf 136347495645268) (lf 3288473613) (lf 3288473613)) (node (lf 3557179412) (lf 909831590682116158) (lf 3557179412) (lf 3557179412)) (lf 131407143526567) (lf 136347495645195)) (node (node (lf 50031738724379) (lf 720650714149552136) (lf 50031738724379) (lf 50031738724379)) (lf 106115288670369) (lf 140203773452495) (lf 98959670804508)) (node (node (lf 10773348927598900822020) (lf 855760901994168332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 15705137346) (lf 69826371108926) (lf 98961684086836))) (node (node (node (lf 73735) (lf 8412580091001303466042) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 7969732118148251156512) (lf 11879702699) (lf 11879702699)) (lf 2089183) (lf 3260783)) (node (node (lf 14027071633) (lf 1117021358502264922) (lf 14027071633) (lf 14027071633)) (node (lf 531458844581576742) (lf 8781532989073698357310) (lf 531458844581576742) (lf 531458844581576742)) (lf 8121032807) (lf 864790088797028376)) (node (node (lf 1302559) (lf 855758702970912776) (lf 1302559) (lf 1302559)) (lf 14161633475) (lf 62129386946608) (lf 1144016568389681180)) (node (node (lf 10847144912193109417990) (lf 7010456383720266088468) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 7449731147) (lf 3350935) (lf 1035926877187440692))) (node (node (node (lf 1155085) (lf 9150666026733141884986) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678096) (lf 792723701350400036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1859683) (lf 6040027147)) (node (node (lf 14161240211) (lf 5460866824533992112136) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454634) (lf 972885278631592004) (lf 104466155454634) (lf 104466155454634)) (lf 130857656139978) (lf 139646432886808)) (node (node (lf 14966579355) (lf 5534689831825006821388) (lf 14966579355) (lf 14966579355)) (lf 13893165251) (lf 2023603) (lf 1144039658134208540)) (node (node (lf 96768164659336) (lf 855765300040679444) (lf 96768164659336) (lf 96768164659336)) (lf 12396716465226540220432) (lf 3162391) (lf 8855464075059188760628)))) (node (node (node (node (lf 1335429) (lf 131948912148534) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 7969732112650693017622) (lf 1417261) (lf 1417261)) (lf 16577716423) (lf 3309863)) (node (node (lf 81605370723245044590002182) (lf 9372062987713613070400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 7305703380186586021930) (lf 3959857203) (lf 3959857203)) (lf 15369781444) (lf 1080966172666970123)) (node (node (lf 86871553228934) (lf 7305586267904576503816) (lf 86871553228934) (lf 86871553228934)) (lf 1144019871287689390) (lf 132507192090831) (lf 136347495645208)) (node (node (lf 15235063971) (lf 7305604284502109274124) (lf 15235063971) (lf 15235063971)) (lf 7047159889) (lf 8121139304) (lf 9371810775139363586092))) (node (node (node (lf 4630683653) (lf 1117018059967332406) (lf 4630683653) (lf 4630683653)) (node (lf 96768634421388) (lf 1071939182069088278) (lf 96768634421388) (lf 96768634421388)) (lf 52232909840411) (lf 3260743)) (node (node (lf 5435957257) (lf 1117018059967332436) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740181) (lf 891820490707484740) (lf 101716973740181) (lf 101716973740181)) (lf 131407143297191) (lf 98959536390168)) (node (node (lf 10604470418) (lf 7305703361494888349704) (lf 10604470418) (lf 10604470418)) (lf 106115221553312) (lf 8855513644349823500462) (lf 1116991671687872540)) (node (node (lf 12148121765) (lf 7453376395475658784780) (lf 12148121765) (lf 12148121765)) (lf 42336231399437) (lf 140203773386943) (lf 1080962874132054068))) (node (node (node (lf 1122439) (lf 1116994970222952506) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 855785095008075808) (lf 11745452199) (lf 11745452199)) (lf 17114587343) (lf 3252619)) (node (node (lf 1543675923) (lf 8855473108646722584676) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 936853183077679166) (lf 16711622837) (lf 16711622837)) (lf 8121098345) (lf 1035926877187244056)) (node (node (lf 2080595991) (lf 7969876220142187741192) (lf 2080595991) (lf 2080595991)) (lf 55530505150531) (lf 132507124760752) (lf 1144019866924613660)) (node (node (lf 1035923583015338118) (lf 7010483405318030360596) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14027448523) (lf 3260681) (lf 98962086985780))) (node (node (node (lf 81000834017446539126980612) (lf 1026926274868314176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460911) (lf 1071946878650482724) (lf 12953460911) (lf 12953460911)) (lf 7181492323) (lf 1144008871808172043)) (node (node (lf 29139004497941) (lf 7969624018563054534664) (lf 29139004497941) (lf 29139004497941)) (node (lf 855786745484361882) (lf 936857581124190278) (lf 855786745484361882) (lf 855786745484361882)) (lf 1071985919098699946) (lf 1116994970222805016)) (node (node (lf 1318945) (lf 6124985642184786214924) (lf 1318945) (lf 1318945)) (lf 5436399685) (lf 135255098540210) (lf 1117021358502264860)) (node (node (lf 1400875) (lf 882786897804951572) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 3293463) (lf 9150620987438333214772))))) (node (node (node (node (node (lf 155653) (lf 1026922976333217846) (lf 155653) (lf 155653)) (node (lf 90068884532267569981440010) (lf 891794097059708948) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 48933972254741) (lf 3326235)) (node (node (lf 11543879812) (lf 1116998268757950528) (lf 11543879812) (lf 11543879812)) (node (lf 16174686381) (lf 891813892429758502) (lf 16174686381) (lf 16174686381)) (lf 15772475619) (lf 1080962874132037643)) (node (node (lf 10000416900) (lf 828743704423596040) (lf 10000416900) (lf 10000416900)) (node (lf 69823350956087) (lf 1071975465952804952) (lf 69823350956087) (lf 69823350956087)) (lf 62129856897071) (lf 1144019866924613656)) (node (node (lf 10625612834976808763408) (lf 7231790286609372577804) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 7047094343) (lf 8523800679) (lf 8486313016404165951532))) (node (node (node (lf 1597587) (lf 126450682986550) (lf 1597587) (lf 1597587)) (node (lf 26391299309604) (lf 882806692101259286) (lf 26391299309604) (lf 26391299309604)) (lf 999917878626533526) (lf 3309867)) (node (node (lf 1302663) (lf 136347495645260) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 101166881767472) (lf 12148170915) (lf 12148170915)) (lf 1892455) (lf 1080969471201902603)) (node (node (lf 48930482233367) (lf 7305604282303086018568) (lf 48930482233367) (lf 48930482233367)) (lf 35738356162593) (lf 140203907735759) (lf 1144039658134208536)) (node (node (lf 1351717) (lf 738667311682322444) (lf 1351717) (lf 1351717)) (lf 58829979623499) (lf 136905708208312) (lf 8486529189186280128556))) (node (node (node (lf 13221568645) (lf 1080992560946430006) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 828753601236353050) (lf 7449485359) (lf 7449485359)) (lf 50033282596890) (lf 3211615)) (node (node (lf 10805715085) (lf 1117024657037197396) (lf 10805715085) (lf 10805715085)) (node (lf 828761849185206420) (lf 111063023288394) (lf 828761849185206420) (lf 828761849185206420)) (lf 1108012517094375590) (lf 136347495137304)) (node (node (lf 18143888236557) (lf 936849886690279432) (lf 18143888236557) (lf 18143888236557)) (lf 13356277955) (lf 62129856913489) (lf 6040240156)) (node (node (lf 15369281669) (lf 1071933684510949388) (lf 15369281669) (lf 15369281669)) (lf 1695823) (lf 1148553160883421374) (lf 8412553066105004310580))) (node (node (node (lf 9739988966106397196292) (lf 8855464078357723643962) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040583343) (lf 7969876233336327274528) (lf 16040583343) (lf 16040583343)) (lf 14967054497) (lf 5637341195)) (node (node (lf 10403094675) (lf 9372063007504822370404) (lf 10403094675) (lf 10403094675)) (node (lf 34088820293674) (lf 7674737355146901635140) (lf 34088820293674) (lf 34088820293674)) (lf 60480320978986) (lf 105557411676184)) (node (node (lf 6375858207) (lf 891787499989942280) (lf 6375858207) (lf 6375858207)) (lf 15302435010) (lf 974899) (lf 136347495596060)) (node (node (lf 12416508041) (lf 8191075026037589147668) (lf 12416508041) (lf 12416508041)) (lf 14966972619) (lf 3162383) (lf 1144013269855010868)))) (node (node (node (node (lf 286731) (lf 105559156588598) (lf 286731) (lf 286731)) (node (lf 129205167038635) (lf 936830093333495828) (lf 129205167038635) (lf 129205167038635)) (lf 48384216432660) (lf 3277089)) (node (node (lf 253963) (lf 9150611986836148224064) (lf 253963) (lf 253963)) (node (lf 12953460881) (lf 999900283486847014) (lf 12953460881) (lf 12953460881)) (lf 8634112179769926238370) (lf 105557411676171)) (node (node (lf 12080816260) (lf 7674512142180183867400) (lf 12080816260) (lf 12080816260)) (lf 106115691405471) (lf 110621361578709332567834670) (lf 125351037141016)) (node (node (lf 1335331) (lf 7969660049559096819724) (lf 1335331) (lf 1335331)) (lf 7047012361) (lf 16712130791) (lf 1035922479140749356))) (node (node (node (lf 872488965) (lf 125351037190198) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 7305793441184017317910) (lf 97318390292645) (lf 97318390292645)) (lf 1108007568218308758) (lf 3260721)) (node (node (lf 927837191354318982) (lf 1117024657037197388) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837768498751226002) (lf 7674737344151785357360) (lf 837768498751226002) (lf 837768498751226002)) (lf 4353927054535982596166) (lf 136347495596039)) (node (node (lf 48929945329673) (lf 7231844327605877866504) (lf 48929945329673) (lf 48929945329673)) (lf 106115691389105) (lf 131407411994799) (lf 1117024657037197336)) (node (node (lf 55528894275589) (lf 765688909446594572) (lf 55528894275589) (lf 55528894275589)) (lf 13826089154) (lf 69826908110942) (lf 9150666019036560490540))) (node (node (node (lf 11074183301) (lf 1144046255204073526) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 882790196339834906) (lf 4228243495) (lf 4228243495)) (lf 1576329145188204574) (lf 3342697)) (node (node (lf 11879456905) (lf 1117018059967332442) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 7674728344649111994430) (lf 34638307581975) (lf 34638307581975)) (lf 7047274597) (lf 1116987273641295896)) (node (node (lf 17594132414476) (lf 7305766411889671651336) (lf 17594132414476) (lf 17594132414476)) (lf 13624729795) (lf 62129789796432) (lf 139646432886812)) (node (node (lf 56628540203047) (lf 7969669061156398088212) (lf 56628540203047) (lf 56628540203047)) (lf 7449747535) (lf 3260675) (lf 8412580087702768582708))) (node (node (node (lf 221195) (lf 9150620990736868098106) (lf 221195) (lf 221195)) (node (lf 62126769446929) (lf 999887085186564128) (lf 62126769446929) (lf 62126769446929)) (lf 1712289) (lf 136348502523928)) (node (node (lf 12013723795) (lf 9150666053121420951658) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 909834883848290372) (lf 105015911276715) (lf 105015911276715)) (lf 131407411962027) (lf 125351036895256)) (node (node (lf 14966595743) (lf 972852293282758664) (lf 14966595743) (lf 14966595743)) (lf 15302434948) (lf 64877763379250) (lf 1035953265466703900)) (node (node (lf 12416589961) (lf 855785094202769428) (lf 12416589961) (lf 12416589961)) (lf 16040845519) (lf 3293455) (lf 1080962874132348980)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5637767222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944579064430763) (lf 828750302432985110) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16577667271) (lf 3211559)) (node (node (lf 385055) (lf 9371981922920320254016) (lf 385055) (lf 385055)) (node (lf 8855301943827497320592) (lf 882796793409601574) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 57181383442468) (lf 131948911968267)) (node (node (lf 10256524826167014998022) (lf 5903633718300100444168) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 140200551866543) (lf 110621361574202983892762670) (lf 136347495596056)) (node (node (lf 11208532131) (lf 7969669056758351577100) (lf 11208532131) (lf 11208532131)) (lf 7047159877) (lf 2023655) (lf 9150422824656682041388))) (node (node (node (lf 1409392645) (lf 139646433181750) (lf 1409392645) (lf 1409392645)) (node (lf 96768634470564) (lf 891795196571336726) (lf 96768634470564) (lf 96768634470564)) (lf 66526426865689) (lf 3350935)) (node (node (lf 5435957261) (lf 139646433181780) (lf 5435957261) (lf 5435957261)) (node (lf 29140413874196) (lf 936853188446388286) (lf 29140413874196) (lf 29140413874196)) (lf 127008828350631) (lf 1080989262411497483)) (node (node (lf 85232590831888008332066826) (lf 7969732104954111623176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 106115624272048) (lf 140203773452463) (lf 98962086723612)) (node (node (lf 11611185315) (lf 7674728317161321299980) (lf 11611185315) (lf 11611185315)) (lf 128656686538946) (lf 140204310388959) (lf 98962086740020))) (node (node (node (lf 188423) (lf 8486367067296275890234) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 828753601639006240) (lf 11879702695) (lf 11879702695)) (lf 1826975) (lf 3285391)) (node (node (lf 14027202705) (lf 1117024657037197402) (lf 14027202705) (lf 14027202705)) (node (lf 531458844581576726) (lf 7674737351848366751806) (lf 531458844581576726) (lf 531458844581576726)) (lf 66528037642341) (lf 98961147199512)) (node (node (lf 2214846491) (lf 8781505937789120135176) (lf 2214846491) (lf 2214846491)) (lf 15235375299) (lf 132507191877809) (lf 105558753935388)) (node (node (lf 88859811120685952352403462) (lf 7231817312605183361044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6375989319) (lf 3178761) (lf 1053941275965358132))) (node (node (node (lf 42334217805837) (lf 9372062984415078187066) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 101166076461092) (lf 11879702701) (lf 11879702701)) (lf 6913040483) (lf 94561624227851)) (node (node (lf 7748434236364146507923) (lf 5682227753418909384712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104466155454618) (lf 999906876395864132) (lf 104466155454618) (lf 104466155454618)) (lf 130857656139946) (lf 864793387331960856)) (node (node (lf 12819095703) (lf 5682263784414951669772) (lf 12819095703) (lf 12819095703)) (lf 15503777987) (lf 1859795) (lf 1080990361923141660)) (node (node (lf 101166211170440) (lf 7305793440084505690132) (lf 101166211170440) (lf 101166211170440)) (lf 16174948559) (lf 3211543) (lf 9150611980239078457396)))) (node (node (node (node (lf 1597573) (lf 136347495530550) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 828753600967917590) (lf 26941055131685) (lf 26941055131685)) (lf 14966907031) (lf 3326247)) (node (node (lf 1187975) (lf 6040485964) (lf 1187975) (lf 1187975)) (node (lf 3557187619) (lf 792726999885283370) (lf 3557187619) (lf 3557187619)) (lf 15369781412) (lf 1116994970222804999)) (node (node (lf 18143619768341) (lf 7674521149379438624776) (lf 18143619768341) (lf 18143619768341)) (lf 1144019871287689374) (lf 132507192090799) (lf 139646433181720)) (node (node (lf 11476983971) (lf 7010483400919983849484) (lf 11476983971) (lf 11476983971)) (lf 5973352457) (lf 8121139288) (lf 1116987273641558060))) (node (node (node (lf 4630814725) (lf 1144039658134208566) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 7010483408616565243930) (lf 1433647) (lf 1433647)) (lf 50033349713947) (lf 3293511)) (node (node (lf 3288604689) (lf 1144039658134208596) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 936856486981271620) (lf 99517816152213) (lf 99517816152213)) (lf 135805189808295) (lf 105557411463192)) (node (node (lf 12483543195) (lf 7969786148149640167432) (lf 12483543195) (lf 12483543195)) (lf 1597507) (lf 9372026984762365821102) (lf 1144013269854748700)) (node (node (lf 11611185285) (lf 7674737324360576057356) (lf 11611185285) (lf 11611185285)) (lf 44535388872717) (lf 140204243271902) (lf 1116991671687888948))) (node (node (node (lf 1237127) (lf 1026922976333430842) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 882806692772347936) (lf 12819226795) (lf 12819226795)) (lf 17114587295) (lf 3187075)) (node (node (lf 1812111379) (lf 9150621013826612281444) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 8781587032269226901566) (lf 16711688377) (lf 16711688377)) (lf 13282196226605860044900) (lf 1080962874132037656)) (node (node (lf 4228112411) (lf 882780300735184904) (lf 4228112411) (lf 4228112411)) (lf 5704884293) (lf 132507124760752) (lf 5637767196)) (node (node (lf 11879637157) (lf 7231844334202947633172) (lf 11879637157) (lf 11879637157)) (lf 14027448519) (lf 3293449) (lf 1026919677798547508))) (node (node (node (lf 94567664820356) (lf 1035933474257272896) (lf 94567664820356) (lf 94567664820356)) (node (lf 16174686383) (lf 828755801064947750) (lf 16174686383) (lf 16174686383)) (lf 15504023779) (lf 98959670804491)) (node (node (lf 46731190542357) (lf 630578721601978376) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 972886378143219782) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 1144016568389681176)) (node (node (lf 18143888220177) (lf 6272559594774731063308) (lf 18143888220177) (lf 18143888220177)) (lf 5973270597) (lf 2023543) (lf 1117024657037197340)) (node (node (lf 58827831877675) (lf 7453376399873705295892) (lf 58827831877675) (lf 58827831877675)) (lf 6107603027) (lf 3162395) (lf 9150639001836842729524))))) (node (node (node (node (node (lf 286725) (lf 1035930175722176566) (lf 286725) (lf 286725)) (node (lf 102816082665643) (lf 7674755343157132083220) (lf 102816082665643) (lf 102816082665643)) (lf 48384216547396) (lf 3178785)) (node (node (lf 253969) (lf 1144019866924826688) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 909828290939273254) (lf 106114751766673) (lf 106114751766673)) (lf 15504007363) (lf 1116991671687872519)) (node (node (lf 12080816274) (lf 7231790284410349322248) (lf 12080816274) (lf 12080816274)) (lf 69823350956079) (lf 69826438324327) (lf 5637767192)) (node (node (lf 12953329823) (lf 7305577262904345001996) (lf 12953329823) (lf 12953329823)) (lf 5436399625) (lf 8523800631) (lf 9150395803058917769260))) (node (node (node (lf 1597603) (lf 131948912214070) (lf 1597603) (lf 1597603)) (node (lf 26391299309580) (lf 972878684648833046) (lf 26391299309580) (lf 26391299309580)) (lf 1108007568621060246) (lf 3178801)) (node (node (lf 1433759) (lf 1035953265466703948) (lf 1433759) (lf 1433759)) (node (lf 12148170899) (lf 7305766433879904206896) (lf 12148170899) (lf 12148170899)) (lf 61029942616103) (lf 136347495530503)) (node (node (lf 48929945346057) (lf 693629116385280008) (lf 48929945346057) (lf 48929945346057)) (lf 4362584112) (lf 140203907735727) (lf 1080990361923141656)) (node (node (lf 55528894275619) (lf 828753600296828940) (lf 55528894275619) (lf 55528894275619)) (lf 58829979639883) (lf 16711876792) (lf 8855464070661142249516))) (node (node (node (lf 10000375941) (lf 1117021358502264886) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 792718203792261146) (lf 3154468903) (lf 3154468903)) (lf 423388398255423514) (lf 3277151)) (node (node (lf 11879456909) (lf 1144050653250650196) (lf 11879456909) (lf 11879456909)) (node (lf 99517749035156) (lf 114361558171728) (lf 99517749035156) (lf 99517749035156)) (lf 1108016365720617126) (lf 139646432673816)) (node (node (lf 15944730714125) (lf 972878683709308936) (lf 15944730714125) (lf 15944730714125)) (lf 13624713411) (lf 62129856913457) (lf 125351036895260)) (node (node (lf 125906229502117) (lf 5903633724897170210836) (lf 125906229502117) (lf 125906229502117)) (lf 5436465227) (lf 3195139) (lf 9150422829054728552500))) (node (node (node (lf 9731907717) (lf 9150611983537613340730) (lf 9731907717) (lf 9731907717)) (node (lf 1450033) (lf 882793494874718240) (lf 1450033) (lf 1450033)) (lf 14966988961) (lf 9060433944)) (node (node (lf 12013707411) (lf 9150639029324633423974) (lf 12013707411) (lf 12013707411)) (node (lf 34088820293658) (lf 7969885260326791331908) (lf 34088820293658) (lf 34088820293658)) (lf 60480320782378) (lf 5100716056)) (node (node (lf 10805829787) (lf 909801898499457032) (lf 10805829787) (lf 10805829787)) (lf 13222035588) (lf 811091) (lf 139646433132572)) (node (node (lf 12416589989) (lf 720657311219318804) (lf 12416589989) (lf 12416589989)) (lf 16040714443) (lf 3211535) (lf 1026919677798596660)))) (node (node (node (node (lf 548875) (lf 1026926274868150326) (lf 548875) (lf 548875)) (node (lf 129205167055019) (lf 972858890352525332) (lf 129205167055019) (lf 129205167055019)) (lf 14564352199) (lf 3195173)) (node (node (lf 385035) (lf 9371972915721065496640) (lf 385035) (lf 385035)) (node (lf 16174817457) (lf 101166210678822) (lf 16174817457) (lf 16174817457)) (lf 1876069) (lf 5637586955)) (node (node (lf 1237015) (lf 7969660047360073564168) (lf 1237015) (lf 1237015)) (lf 140200686117051) (lf 110620845065368920025317422) (lf 126450682986520)) (node (node (lf 2617548835) (lf 8191020978444014092300) (lf 2617548835) (lf 2617548835)) (lf 5973352517) (lf 2040055) (lf 1116987273641377836))) (node (node (node (lf 1409359877) (lf 126450683035702) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 882787997316579350) (lf 97318390292621) (lf 97318390292621)) (lf 1777753) (lf 3309873)) (node (node (lf 1187857) (lf 1144050653250650188) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1071953475720249392) (lf 1482805) (lf 1482805)) (lf 4353927054535982596134) (lf 136347495596043)) (node (node (lf 48930482233353) (lf 7305631303900850290696) (lf 48930482233353) (lf 48930482233353)) (lf 106115691389089) (lf 140203773485263) (lf 1144050653250650136)) (node (node (lf 10773132750418740527108) (lf 792710507210866700) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 128656686538946) (lf 69826908110910) (lf 9372062976718496792620))) (node (node (node (lf 13221666949) (lf 1144050653250650166) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 7674737332057157451802) (lf 7449468967) (lf 7449468967)) (lf 12913288357382577569822) (lf 3162479)) (node (node (lf 14026940553) (lf 1080990361923141722) (lf 14026940553) (lf 14026940553)) (node (lf 65425170161703) (lf 7969876249829001691198) (lf 65425170161703) (lf 65425170161703)) (lf 66528037642343) (lf 1144008871808172056)) (node (node (lf 15944663597068) (lf 7674701293364533772296) (lf 15944663597068) (lf 15944663597068)) (lf 14161600707) (lf 62129789796400) (lf 864793387331960860)) (node (node (lf 10846928735012479320070) (lf 675621314945531924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5302214727) (lf 3293443) (lf 9150449850652492824628))) (node (node (node (lf 352267) (lf 9371981919621785370682) (lf 352267) (lf 352267)) (node (lf 11215908654132681342992) (lf 828753601907441700) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14564335777) (lf 105557411463179)) (node (node (lf 14161207443) (lf 9372063010803357253738) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 7969930296323065118788) (lf 105015911276699) (lf 105015911276699)) (lf 131407411765419) (lf 131948911968280)) (node (node (lf 10671579287) (lf 999873891047030792) (lf 10671579287) (lf 10671579287)) (lf 1630279) (lf 2023651) (lf 1080989262411497500)) (node (node (lf 828759099600830600) (lf 972878684514615316) (lf 828759099600830600) (lf 828759099600830600)) (lf 1712209) (lf 3326223) (lf 1116991671688183860)))) (node (node (node (node (lf 1106053) (lf 125351037075510) (lf 1106053) (lf 1106053)) (node (lf 1053944578930204834) (lf 7969714098252183502870) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14564253847) (lf 3227943)) (node (node (lf 647199) (lf 9150639008433912496192) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 7674737338654227218470) (lf 1466419) (lf 1466419)) (lf 55531914428452) (lf 139646432886795)) (node (node (lf 10256632915856673923078) (lf 6493929528659879837704) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 140200551866527) (lf 132507192090855) (lf 139646433132568)) (node (node (lf 11476967587) (lf 7010456379322219577356) (lf 11476967587) (lf 11476967587)) (lf 5973254153) (lf 2039929) (lf 9371783753541599313964))) (node (node (node (lf 2483134469) (lf 1035953265466703926) (lf 2483134469) (lf 2483134469)) (node (lf 96768634470540) (lf 936831192845123606) (lf 96768634470540) (lf 96768634470540)) (lf 8120901657) (lf 3211591)) (node (node (lf 2214731785) (lf 1035953265466703956) (lf 2214731785) (lf 2214731785)) (node (lf 3557064724) (lf 999903583229689918) (lf 3557064724) (lf 3557064724)) (lf 135805726941383) (lf 1144039658134208523)) (node (node (lf 85232590957989897410068490) (lf 828753600028393480) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 106115624272032) (lf 9372026984762366017742) (lf 1026919677798285340)) (node (node (lf 12148056227) (lf 7969876222341210996748) (lf 12148056227) (lf 12148056227)) (lf 44535388921925) (lf 140204310388927) (lf 1026919677798301748))) (node (node (node (lf 319495) (lf 9150449853951027707962) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 7969786161343779700768) (lf 12819243183) (lf 12819243183)) (lf 17114587343) (lf 3309935)) (node (node (lf 7674638256168252833928) (lf 1144050653250650202) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 531458844581478422) (lf 891817186803892286) (lf 531458844581478422) (lf 531458844581478422)) (lf 7584161893) (lf 98962086723608)) (node (node (lf 2214846487) (lf 7305793433487435923464) (lf 2214846487) (lf 2214846487)) (lf 1613893) (lf 16175186128) (lf 1026926274868150300)) (node (node (lf 15503515811) (lf 7305604288900155785236) (lf 15503515811) (lf 15503515811)) (lf 7449731143) (lf 3211529) (lf 1116991671688069172))) (node (node (node (lf 80999653353768227677749252) (lf 105558754033728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751783085) (lf 855774096133701668) (lf 106114751783085) (lf 106114751783085)) (lf 7181475939) (lf 837764092583575563)) (node (node (lf 1220629) (lf 5903588682303826657288) (lf 1220629) (lf 1220629)) (node (lf 104466155389082) (lf 1071964470836527172) (lf 104466155389082) (lf 104466155389082)) (lf 130857655943338) (lf 102260219002904)) (node (node (lf 14966579351) (lf 5903624713299868942348) (lf 14966579351) (lf 14966579351)) (lf 15503843527) (lf 1859763) (lf 1117019159478976540)) (node (node (lf 101166882275464) (lf 7674728321559367811092) (lf 101166882275464) (lf 101166882275464)) (lf 16174948497) (lf 3227927) (lf 9371972909123995729972)))) (node (node (node (node (lf 1204359) (lf 139646433067062) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 747680008495218710) (lf 26941055131661) (lf 26941055131661)) (lf 16577716375) (lf 3162411)) (node (node (lf 1302673) (lf 131948912214092) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 101166479114282) (lf 3557187603) (lf 3557187603)) (lf 125909249589412) (lf 1144016568389681163)) (node (node (lf 13745439023113) (lf 7969669054559328321544) (lf 13745439023113) (lf 13745439023113)) (lf 1144019871287591070) (lf 140203907735783) (lf 1035953265466703896)) (node (node (lf 12013887651) (lf 7231844329804901122060) (lf 12013887651) (lf 12013887651)) (lf 7047094281) (lf 8121024600) (lf 1116987273641623596))) (node (node (node (lf 9463472261) (lf 1080990361923141686) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 7231844337501482516506) (lf 3288719403) (lf 3288719403)) (lf 51683154083914) (lf 3342663)) (node (node (lf 5436088337) (lf 1080990361923141716) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 107764488405060) (lf 101716973625493) (lf 101716973625493)) (lf 1108016365720846534) (lf 5637373976)) (node (node (lf 12483518610) (lf 855785093397463048) (lf 12483518610) (lf 12483518610)) (lf 4765294659) (lf 9372026984762097385646) (lf 102258474139676)) (node (node (lf 15369347237) (lf 891789699013197836) (lf 15369347237) (lf 15369347237)) (lf 43985633099844) (lf 140204243271870) (lf 1144013269854765108))) (node (node (node (lf 1368199) (lf 1116994970223018042) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 7231979448788838760480) (lf 16040452267) (lf 16040452267)) (lf 1827033) (lf 3219847)) (node (node (lf 5570207763) (lf 8855491123045232099428) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261812) (lf 972881980096708670) (lf 136352328261812) (lf 136352328261812)) (lf 1925227) (lf 1116991671687872536)) (node (node (lf 6375596059) (lf 7674737322161552801800) (lf 6375596059) (lf 6375596059)) (lf 6778626117) (lf 16174940336) (lf 136347495530524)) (node (node (lf 12416508069) (lf 7305631310497920057364) (lf 12416508069) (lf 12416508069)) (lf 14966989007) (lf 3178765) (lf 1053941275965423668))) (node (node (node (lf 9664831620) (lf 1080969471202066496) (lf 9664831620) (lf 9664831620)) (node (lf 132504104607919) (lf 828759099599880230) (lf 132504104607919) (lf 132504104607919)) (lf 15772459235) (lf 864790088797028363)) (node (node (lf 46732801155093) (lf 5534689829625983565832) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244535) (lf 1071965570348154950) (lf 35738356244535) (lf 35738356244535)) (lf 62129856929895) (lf 105558753935384)) (node (node (lf 35736342732825) (lf 6493920523659648335884) (lf 35736342732825) (lf 35736342732825)) (lf 7047012421) (lf 8523817079) (lf 1144050653250650140)) (node (node (lf 58827831894059) (lf 7674737328758622568468) (lf 58827831894059) (lf 58827831894059)) (lf 1728707) (lf 3195163) (lf 9150666023434607001652))))) (node (node (node (node (node (lf 548869) (lf 1116994970222805046) (lf 548869) (lf 548869)) (node (lf 129204361732267) (lf 7969903248337021779988) (lf 129204361732267) (lf 129204361732267)) (lf 48384216547348) (lf 3211553)) (node (node (lf 385041) (lf 8486529200181396406336) (lf 385041) (lf 385041)) (node (lf 132504104607917) (lf 936849888703545382) (lf 132504104607917) (lf 132504104607917)) (lf 15504007331) (lf 1144013269854748683)) (node (node (lf 98966046916740) (lf 7305577260705321746440) (lf 98966046916740) (lf 98966046916740)) (lf 69823216705591) (lf 69826438291535) (lf 136347495530520)) (node (node (lf 12953329809) (lf 7453151215494289850380) (lf 12953329809) (lf 12953329809)) (lf 7047159879) (lf 7986798647) (lf 837764092583657516))) (node (node (node (lf 873787397950718084) (lf 136347495596086) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741830492172) (lf 7231979443291280621590) (lf 24741830492172) (lf 24741830492172)) (lf 1108004269683425430) (lf 3211569)) (node (node (lf 1695903) (lf 1080989262411497548) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 855780693203468336) (lf 12550824099) (lf 12550824099)) (lf 57731273252903) (lf 6040485899)) (node (node (lf 18143619751945) (lf 828750301493461000) (lf 18143619751945) (lf 18143619751945)) (lf 4362584096) (lf 140203773485287) (lf 1117019159478976536)) (node (node (lf 29140078338053) (lf 7453232280287582666764) (lf 29140078338053) (lf 29140078338053)) (lf 99740291179273090748661770) (lf 2089087) (lf 9150611975841031946284))) (node (node (node (lf 11074117765) (lf 1144042956669141046) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 855785094605422618) (lf 4228243499) (lf 4228243499)) (lf 1826911) (lf 3318163)) (node (node (lf 14026940557) (lf 1035953265466703962) (lf 14026940557) (lf 14026940557)) (node (lf 101167217803412) (lf 130854232637544) (lf 101167217803412) (lf 101167217803412)) (lf 62129454243941) (lf 810742494416699416)) (node (node (lf 18143888187405) (lf 101164197412872) (lf 18143888187405) (lf 18143888187405)) (lf 14161584323) (lf 62129856716849) (lf 126450682740764)) (node (node (lf 8412526040113556504708) (lf 828744804740546580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436465223) (lf 3227907) (lf 864790090139303988))) (node (node (node (lf 79174032212100) (lf 9371972912422530613306) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446959) (lf 891800694129475616) (lf 62126769446959) (lf 62126769446959)) (lf 1777873) (lf 125353386082328)) (node (node (lf 14161191059) (lf 9150666050922397696102) (lf 14161191059) (lf 14161191059)) (node (lf 34088820228122) (lf 891820485338775620) (lf 34088820228122) (lf 34088820228122)) (lf 58830449360938) (lf 5637586968)) (node (node (lf 10805829783) (lf 7969930263337716285448) (lf 10805829783) (lf 10805829783)) (lf 125357547602052) (lf 811059) (lf 126450683035676)) (node (node (lf 11879620745) (lf 738671709728833556) (lf 11879620745) (lf 11879620745)) (lf 14966972615) (lf 3244303) (lf 1035926877187555380)))) (node (node (node (node (lf 286739) (lf 1035933474257109046) (lf 286739) (lf 286739)) (node (lf 837765199746654370) (lf 999880488116797460) (lf 837765199746654370) (lf 837765199746654370)) (lf 14967054535) (lf 3227941)) (node (node (lf 647179) (lf 8855473088855513284672) (lf 647179) (lf 647179)) (node (lf 16174686353) (lf 1071957877524906022) (lf 16174686353) (lf 16174686353)) (lf 57731139018789) (lf 6040240139)) (node (node (lf 30238650343447) (lf 8191020976244990836744) (lf 30238650343447) (lf 30238650343447)) (lf 140200686117039) (lf 110621361578709332567638062) (lf 128649974677528)) (node (node (lf 2885984291) (lf 666609717644263436) (lf 2885984291) (lf 2885984291)) (lf 7047094341) (lf 17114783975) (lf 1144008871808253996))) (node (node (node (lf 2483101701) (lf 131948912263222) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 7674737329858134196246) (lf 97318390243469) (lf 97318390243469)) (lf 8120901717) (lf 3244351)) (node (node (lf 2214731789) (lf 125351037190228) (lf 2214731789) (lf 2214731789)) (node (lf 3557179428) (lf 882809992917844030) (lf 3557179428) (lf 3557179428)) (lf 131407143526599) (lf 126450683035659)) (node (node (lf 1269787) (lf 7969714090555602108424) (lf 1269787) (lf 1269787)) (lf 106115691323553) (lf 140203773485231) (lf 1116987273641295900)) (node (node (lf 10773348923200854310916) (lf 101164465848332) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15705161931) (lf 69826907979838) (lf 98961147215924))) (node (node (node (lf 13221798021) (lf 864793388674187322) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 891797395594592282) (lf 7449600047) (lf 7449600047)) (lf 1827023) (lf 3244399)) (node (node (lf 11879587985) (lf 1144040757645852762) (lf 11879587985) (lf 11879587985)) (node (lf 279253416822489110) (lf 882809987549134910) (lf 279253416822489110) (lf 279253416822489110)) (lf 7584161895) (lf 98959670804504)) (node (node (lf 17594132365324) (lf 7969849198544423469064) (lf 17594132365324) (lf 17594132365324)) (lf 15235342531) (lf 62129789599792) (lf 1116994970222805020)) (node (node (lf 10847144907794593103878) (lf 5903651739295679725588) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6375989323) (lf 3318163) (lf 1026919677798481972))) (node (node (node (lf 614411) (lf 9150639005135377612858) (lf 614411) (lf 614411)) (node (lf 11216124826914795126800) (lf 765702103586127908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122060287901856) (lf 5637373963)) (node (node (lf 12013756563) (lf 9372063014101892137072) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 936856481612562500) (lf 105015911211163) (lf 105015911211163)) (lf 129207851638955) (lf 136347495350296)) (node (node (lf 12819095707) (lf 1071931485487693832) (lf 12819095707) (lf 12819095707)) (lf 12027736546106338197510) (lf 2023635) (lf 1117018059967332380)) (node (node (lf 101166882275492) (lf 7231979442191768993812) (lf 101166882275492) (lf 101166882275492)) (lf 7583965261) (lf 3178773) (lf 8486529193584326639668)))) (node (node (node (node (lf 1204357) (lf 126450682921014) (lf 1204357) (lf 1204357)) (node (lf 1053944579064422562) (lf 720658410730946582) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14967005383) (lf 3260711)) (node (node (lf 647215) (lf 9150666030031676768320) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 1071947978162110502) (lf 3691421747) (lf 3691421747)) (lf 57181383196708) (lf 1026922976333217803)) (node (node (lf 10256632915856606773254) (lf 828744803935240200) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 864796144299262110) (lf 140203907735787) (lf 126450683035672)) (node (node (lf 12013838499) (lf 7231817308207136849932) (lf 12013838499) (lf 12013838499)) (lf 7046995977) (lf 66528373178456) (lf 9150449846254446313516))) (node (node (node (lf 4630618117) (lf 1080989262411497526) (lf 4630618117) (lf 4630618117)) (node (lf 95119165653132) (lf 972859989864153110) (lf 95119165653132) (lf 95119165653132)) (lf 2040025) (lf 3227975)) (node (node (lf 3288473609) (lf 1080989262411497556) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740197) (lf 104465953521726) (lf 101716973740197) (lf 101716973740197)) (lf 135805726941351) (lf 1144046255204073483)) (node (node (lf 102265185853586) (lf 7305658325498614562824) (lf 102265185853586) (lf 102265185853586)) (lf 106115624206496) (lf 9372026984762366017710) (lf 1035926877187244060)) (node (node (lf 15369281699) (lf 882782499758440460) (lf 15369281699) (lf 15369281699)) (lf 44535388921869) (lf 140204310257855) (lf 1035926877187260468))) (node (node (node (lf 581639) (lf 102260219150394) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 792721502327144480) (lf 16040468655) (lf 16040468655)) (lf 17114587295) (lf 3342703)) (node (node (lf 1204243) (lf 8634112179761805312100) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 909831585313407038) (lf 12953526453) (lf 12953526453)) (lf 8121032805) (lf 1026919677798285336)) (node (node (lf 6375612447) (lf 7674728314962298044424) (lf 6375612447) (lf 6375612447)) (lf 46734412128323) (lf 16175186096) (lf 1116998268757737500)) (node (node (lf 15503581351) (lf 828750302298767380) (lf 15503581351) (lf 15503581351)) (lf 7449862223) (lf 3227913) (lf 1144013269854945332))) (node (node (node (lf 81000833945388945089052676) (lf 1116998268757835840) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030849709) (lf 7674737337554715590692) (lf 132503030849709) (lf 132503030849709)) (lf 6778806339) (lf 1080958476085461003)) (node (node (lf 29139004465171) (lf 7305541231908302716936) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816283967642) (lf 7969930297422576746566) (lf 102816283967642) (lf 102816283967642)) (lf 129207784521898) (lf 1026922976333217816)) (node (node (lf 14966841503) (lf 6051198665889813790732) (lf 14966841503) (lf 14966841503)) (lf 1035941177349128326) (lf 1728691) (lf 1144040757645852700)) (node (node (lf 101166882259080) (lf 7969876226739257507860) (lf 101166882259080) (lf 101166882259080)) (lf 131955422773392) (lf 3277079) (lf 8855473082258443518004)))) (node (node (node (node (lf 1597575) (lf 6040485942) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 7969786155846221561878) (lf 24741897609229) (lf 24741897609229)) (lf 16577519767) (lf 3195179)) (node (node (lf 1433745) (lf 136347495596108) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 855777394668585002) (lf 3959873587) (lf 3959873587)) (lf 125909249589412) (lf 105558753935371)) (node (node (lf 48929945346069) (lf 675614717875765256) (lf 48929945346069) (lf 48929945346069)) (lf 1144019321196232862) (lf 132507192058063) (lf 1080989262411497496)) (node (node (lf 15235113123) (lf 7305631306099873546252) (lf 15235113123) (lf 15235113123)) (lf 7047159817) (lf 16712122584) (lf 1144008871808499756))) (node (node (node (lf 10000343173) (lf 1117019159478976566) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 7305631313796454940698) (lf 3288719399) (lf 3288719399)) (lf 51683154083866) (lf 3342667)) (node (node (lf 5436219409) (lf 1117019159478976596) (lf 5436219409) (lf 5436219409)) (node (lf 101167217918116) (lf 936857586492899398) (lf 101167217918116) (lf 101167217918116)) (lf 1108016365720846502) (lf 125351036682264)) (node (node (lf 102265185853586) (lf 882806691161735176) (lf 102265185853586) (lf 102265185853586)) (lf 5033730115) (lf 9372022478413690945710) (lf 105557411676188)) (node (node (lf 12148056197) (lf 909804097522712588) (lf 12148056197) (lf 12148056197)) (lf 42336164282380) (lf 140204243140798) (lf 837768491838160948))) (node (node (node (lf 1630343) (lf 1144016568389894202) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 855771897110446112) (lf 12819226791) (lf 12819226791)) (lf 1827025) (lf 9060139019)) (node (node (lf 1812127763) (lf 9150639028225121796196) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 999903577860980798) (lf 1531963) (lf 1531963)) (lf 61030076604459) (lf 1144013269854748696)) (node (node (lf 4228112407) (lf 7969885227341442498568) (lf 4228112407) (lf 4228112407)) (lf 6778691653) (lf 974947) (lf 6040485916)) (node (node (lf 11208532105) (lf 7453205263087864905748) (lf 11208532105) (lf 11208532105)) (lf 16040730831) (lf 3195149) (lf 1080962874132299828))) (node (node (node (lf 94567664820356) (lf 1116998268757901376) (lf 94567664820356) (lf 94567664820356)) (node (lf 12953460909) (lf 855785095410728998) (lf 12953460909) (lf 12953460909)) (lf 15369789635) (lf 98962086723595)) (node (node (lf 46732801187861) (lf 5682263782215928414216) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244527) (lf 972891875701358672) (lf 35738356244527) (lf 35738356244527)) (lf 69826572574827) (lf 1035933474257109016)) (node (node (lf 87045020344130017658339344) (lf 828743704692031500) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4765294601) (lf 8121147495) (lf 810742496966901804)) (node (node (lf 90067113590792198824411146) (lf 7969885233938512265236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1728659) (lf 3244315) (lf 9372062981116543303732))))))
set_option maxRecDepth 524288 in
private def p21754 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16442dd4c3384c6300a5dfc23d177e0802618cb39022530be2dc8263063930b601e8b2c98570bec1934c2985be0c8418b4c278bae018a612c34306d1308e0318c218ba617c432b4c1f80da086c0c7861c97172e2c031434986920d1c2bc4c1d979203ac17b8c1b862e0c641318c098b2211442dd4beb8be2044a5f2c3fb06b610125efc6171672045a5d9c12117312eae06f8116970701545c1461d847a18722eec0690bb92e1602a8b848c5b01543164ba9815e2eca5cec03f16592e360aa8b9c967f09045c6479187ae2f9232ec24b17d5196e1e78ba88cb3017c604465782aa1e4232ac15517bd194e1228baa8c9b0e6c59f406380a2018a0e6c055039901e60348078840301b4100413380d604ca09ac06b026901d60348074874f01bc1d3436f80ae0dba0e9c05503a5074602a81d0822f014c08b411380a6044a08ac053022901de0348076840701b410143a980de0ea22e3c6590b8d183e32c860e8bc7196c2f1464b8cb61932319c6330cad1926319864a8c8f18cc32446458c8e1952306c6530c89182e329860a8b8b19742e245cd8cba1832009c5cd0025172e2e580128b8f171c00945c58b8a004a0bfc0b500a205fa5ccc0df00a62e62589c05d1625076602e81d886ef017c1bb411980b6046260cc58b0b3d2cbe0218b2e960f01745834c1784c62f2a30ec61d040105fe0bf8062982b059c5c7c05b171d2eee05b8bba9747016c0b381189737090405d832304d9187e5d1861e8223056c02a82cb0221019e01e80590182019a317cb9f0c5d18fe319863e8bf7196c2fd4b83970607ec5cd4c1380d202c4110803500e930460b88c04981f059c0554b95972a080a606c043163d302e2c2856a96f7097429f40998132151c5bd41cf80aa073a2f4c5e9013130260698c0787b602aa602c0d30e9b0f7405545dd8bba01e239ec73d06061d32601c3e90155300613c80aa97ff09ec0554bfd819602aa5fdc463084d2fe603685c88c6b17f431a462d8c5a02625fbc0d317eb09440554289851202aa5f9c04900f92fc612a831e97df017412980aa97d7056c0358bea97db011c0414619859618625f5c0df059617225f4c5d70c412f9e12e82168bdb17b404c4be58b5211323ccc5a906111e4602881210225178e2f180988f131e443cc83070f112dee5bd8270970b2e140e74be180a22f825f1c5d70c512f86017806297bf048405a823f0c312e960288b78971b0c8c138461980a22e943238619039a003c0028b8c974b01442ed85f9174918b631681d08c63194c31845ff973e17fa311c6470c452f760708bc88c7b18cc31e45dd8bba02622f2c5e5013105fe5e1817e8223037c0884bb9918e0e8c45241ff80da07fa320c301064908be062822f177117462e8864097b7066c12c821697b30fec21984068bd717ac04c4b4185320ac230ec61d168209b2174c29905d12f5e181832497ab065410a4bd382de0c7a5e8c4c90b312f3e14f830705c92f3614c82e497970f7c0554baf81822eba5e4c05b02e604625cac099172a187a5e3c65b0c392f1623084268c2b196430a4bc38c12175e32c85d6977701545dd4bc1824205fa2e4c0530b9117d614c82ae8bcf029c18f45c98132179c2e485f5022d2efe30f8ba304dd2ef601f8b2e977700b403145df8cba177a5becb7d04dd2ee6023807a975701b402a8191175608043098bb78cba187a316c62d0c292ed602a8baa9767054c0a1809900ee17762f1865b0bb92ec6063804900fd2ebe01e807a8ba302642e885ec975b179c04c46378cb218da5d5c191039d2ea61a0836e974f096c10b4ba580c6000c0884ba38cba189a5d0c3d901552e7e32c85f48c5b19642f345cf8b9e18b22f8c65b0be12e4e0298b92973b014c01780b502422de6031809916f2174a300c6530c012e6e5a1826c9733056408846118cb618422fec65d0bf92e5e04c85fd172b19742f246058c0a06025c9c0df172302642f385c90bea044a5c7c0e1023117de2fb86530c2d2e360888063171717c432d85d29713173c30c4b8788ea13825c2c6190132173c2f54b83832207325c0c0e9027d2dfe1368b7d81322dee3128b798cb6178a5bbc09d013e0c7a5bac57d0b592dce2c185ac863715f42cc43198636029418c4b718a3a16f25b7c28b06712db62bf84d10b2d0526098814896d7099419241998332009a5b4c3fb087d2d9e2c285ae96cb03c45b1c0ef0af12d8617982f5054e084213ec29104fa02aa5afc0210046122a5aec19f04ba08425adc25b041d2d6612c821096af161418182d096ab005c011836496a70bcc17b819516a3096c1084b4f861a0bca5a6c41b082e03ca214c34b08512d2e1f0834b07652d2616b82be968f2d1c4b3838312bd2d1e59f8969070e25725a2c26f168718445a0c65b0c492cfe1cc838112c52cf602f859306ed2cee31c8b398ca617da59bc2a1057d06660cb81990af12cd61f183b296670fac0554b318ada15cc2124b2f81922cb602c8066965703840814b2984ae14f2214c3e10755108e214856f08452c9e0e084a0963b0d1458e4b2587b62c8e02f834306ed2c8602c83db06ed2c7e02c80cd00cd2c761ec83aa96370e8c21e4b198336083a58bc3a309c92c561d18442962712e45834b1181e204e2587c5810b352c362cd8b0b8ac60aba584c29f05fa0b8a583c19b04b20762582c2690445) (ReplayFast.packedGroup 6 0x17c4838a0114060e7c23089fe941f2db41c2838b071228345058461141d30866108be096db0164487805916da0e1c4884b6d80b224342308d89121515ee335859b16da16742bd866909ae35e25d4c47b0935296e0358ba8898b092c30c44c1898a15b42604a239446048452d4a3f872e0dfc560499f86fe2aea4ccc999147e05144cf4999828e05044cc4d8d8b3a19aa5c9c18d1aed24860ac8b9291eb0fec20248f391e62404478814311fd23ce47988f5028a2482479c147028223ca6c5ca191281362602f805912220e0c4834a5180be016c02c891f07062462482c05f120a0e141c889f2920b017c02c890706f2241250cc38507222ae22c6c58d05b5072e5f085d30396178a499ca19126604845284d878b0614042d54a138236245a4ebc9d70242049c4e349d793ae04745094bdf97be074a6c2c91b0236242a6c1c37d12ad360616c810696cf0c0c5b34d7f871628d26bccd790ccd35f618683369af716242d04cb7838a32dc15f4d7980be017423d84c29aef08fc5c24d75831a35ce12681ce9ae30fa41bb4d6f8142027c2dc853e9adb0d141d54d6b887204d23ccc163049e1e625d5c159175535a602981610bd5359e1fe83530af1357e12281d29087057c08b45ff82b2037c0a0811b0bfd2066604857f0b02210c60484fb0b0220bc6af88189acb05f41934843907a149c4214d6387ca13a46b0c3530759357e2af8d129abb35746af86bf01fa1d826afc0f901fe1c2a6aec6d70e6a03ec3ed4d5b826210fa0a7c073029d356628e8d578b1e16ea6aac4d30635354e2b284949aa30d7c6a7c475092135362b084069a970d7426b84909a93124c2af85989a8f05a46704d458afa165a200c5650802125216dc2db0b41350e23d84989a83132c69fc473092132ee24d8499009e32ea69ec4fd08f2138269dc303064d012602480829a7324d4540837f150508c60dc82309a6f06e41634d35953a26bc10e8aa29a67161c23c856a96e3163c5b84d31853e0c1c6874d2f87de152a0bfc15302fd34b621b85a49a5706a41594d2986c21242693c36108093496146855c9a4713ec2d64d218a2a155a68fc0ff056134762c085989a370a5c07c82b09a330a5c1584d1787a2144432285ea9a2b11d42494d1387461382688c3a309cd28ee1f6854a93370a7c68742e5853e0b924cac99b132927661dc8408933734444ec8145133526564ca8a3a85cb04c417249d187da153a4cac9d1028e2652688c1410286260221dc43b08e215aa687c1fb05c506760ce819f0af134362bc819f05ed342e036823d0bd534261e8834109520dba683c06f079e178a682c24b02c62eb203fc0c5045a01fa681c16f1a030bbc09b4cff819e336a67ec0cf02d602aa67dc251045633e60ca820e99ef15fc2cc449789a6125a675c05b19d533d621a8b0e99e711d424a4cf184d20c92677c58d0b3d33b64c5812512e133ae02f842299d30fa42dd42d581a2030c4c442cf859e158c16a4ce7881e0d3c2dd84af06ed339610d81fe805700ac1db807699c712e40ec459f886e167a670c25b0155337e2798b4a99bb036406f897299b705a40554b9180a62e425f4cbe903fd33660c881fe99af063c10f81fe99ab028404f85b90a75187e11e826d0c3e07fa65fc3e1197d334e0b782ef04b60c5a668c2ef16b5333e03983c0999b138c665c2fb03f20bc2664c4730925331e16d85a4998b06e415f410b81c604da082c10b002e0412661c4ff0b59330612d831c997f0d2c1bb436b8ace12521b1c36300360daa65ec0c700fd32ee1a2836499730a5c1574cb78aea127a65ac30105cd32ce034806d193932c61468556995f070416342d3852e0c0c16943478ae6126c24c804f068e0d92656c4d30b3132ae23e84f0995301ac0378c84994f15f42cd4ca5851a0ce2651c4070ac2166a650c55f09210a2613b8288993f14940554c9d84d2089264dc2630a71326607f814c992f16442df46a980d601bc3544c95841613ca649c47d09351abe10582f08d531aa464286ae992306541084c8f80de01b46434c8d84fe0cca645c3dd19130fd40554c8788ea139a642c3fb08852f4e12d82ef17a5170e2c885c29907015431d863717122eb400581ce990301bc1e885e286130b841844c7f82d603443a64b3b80a6196c59d811698fb120c2784c7b8272005c03e4c798b2216f263bc0ef054204da63ac16d02312efe10d818f177d31ce25784b50af10d361a7834d0af12e56036824705c22e52638c0cb1739044616581110bee07321a4c34906c931be1ed837698db148c2dd4c6b87f610f2634c59108a216fa633c1750231319629685ba8c0b17c43024c6388fa1262630c32b062d317e28b84f4988309140c8806d00aa17ac3118c40981f016c6074c5d814a062262dc177062d316612a817718092cce0bb8b3298af040c08580e5057d315628c80aa982f05cc02d8c1698a70d241b4417f8056050c0bf4c4d87d63132628c23f094a15142864b3384c62cca627c47d09ed2f0e5e18180989b16e45f54c4b877601da4dcc9b9094e26fa624c1131672172a623c29905c531161a1836498870a7c1724b45847e12942a28b45039d2fae131853c8bff044c2ff81328bdf2fac2f74c37986e0c5a620c203187f0b7c18b4b2387d22c8a61ec169065a062261dc041165930e618c83170b2230de13185ba986b)) (q (ReplayFast.packedGroup 6 0x15e26c7c09f0142363a6d5c0a7063936a621a859a9b4f0ff40134da5961e20ea6cac585060616b22adc2890ab5364609882e89af303fc5a04a5187ca09746c744e794a2139a1a9c3531af1363e10b8025076536362be8d8389b216626c0c4cd063515b62b9856d084135fe2178ca69af30d1424c49f3861a27ca4ffc9ff0b3135ce23984c7092135ae07f8d5f87f610226a0c1d903e5341607f80fd0d8933fe01382a9126f0ffc2bc464d926e193235dc0ff01fa1aea67bc0fb17b1339e1f2855a99c703fc68c4cd98ace0ac2664c77b01fe230a63dc50116e531d60d182b4989703fc15a4c2f86020c9a24bc35f092d309e0de849a984703fc20549f38b8216fc2c789f297d3101c5e1c56905611ef658787bc9777104c6734b9582b62e5230ec06d0c392e2e2648cf680eb02ec03a4b6d86ba35025aec0551a092cee1e4844a8613058459d4247848e0c22088c24b02212d660668b9c92730fb449c4079806a01e2485c38b1215280e6ca8a02968f05746b54b3f8166312a58cc25519fd2c4605d8b3e8f23058c3c8465b80ae196a563c171027101de01980769587131c6644ab984c2338a555c177185d2a960748c7495430a84178492d82e224b254cc17116212a562758b5c94ef096458c4a61808e071a528c56508852936035806d05d128de2b882f09467134c2ce42db8b160b6a518c5750985131609084c4945f0a8417949fd84362e6a4f9c3e504ba13b429c49bb8322357a084c04b0211218626984cd10c125865618ac709be2a724afc6bd085e1b0a46dc0d3019e11ba267c4d5099e136446d4939870a197a49bc937168d08ae17b822b16a5193649b89690c9a25aa49bcd9113f924b6078813e925717dc08a4923890e009a48dc2f7063d241e0cd8b588ccf03a45e446658b2612f2330c173063914de0c981d88a6b14d405485368ba3082c119457b852e15aa02dc4a91ae5005602d80150af617443308389071628da330c05b00b224741c3891e80eb051c03a45d188ce016c2bd80590ba2294448d45d1802a15ec02d83851afd15ee00a857b06fe0e141c58d8f15de198423685d10af6047400a838b06fe00b46c7866101b211843328a648af7363c33085d1002a01642bd811b0cce0fb423689068ccf363c3334907920e0df44954919885a1672483c05912d211b4498457b8cc210dc330842d0af523de0aa88f68ccb02d46c78b8b003e2bca2ffc4390bfd19862e88907023a00541bf83890cc223d43324907920e00546c78d78920f016400a896b06fa363c4ac48f781762e42334c1550bdf0364089401f82c2044a00ac01f0bde005203ac22100e90ca613483288cbf19a41c8839715f117be02f846908d627f2201c1e5093504060af84c4802b007c00a810086630c9c136410180be363c530839714cd0056080801f073a00542e880b5005a0cc402f805b14650406080801f0ba2016c02f8a2f01b2049c05a802d18450056080801f0ba2049c05a80a30136017c02e805b003a00540a381410bde2a5451789bb149a055403d813704320b7c201822f045a29dc5508be1031a09145f44403803a028c09b82df00b6017c517805d152a2aac2018bbb0c32174c5698bc71a06336455045ef8ba2007c1ce814700be17bc4de440380be007411f824b048a2a946818a98866305544f941018202055402d805f02ae117c5184101803e174409380b5005a040461386088203007c2e88127016a0604051801d00be17442f781391331007e02f80590ba2250400f895f020224b4198846712b90cc602c805f00b624640aa80d90236044c5cf86090146026c05e8181028e050447b8c7b124501de0a380af00ed040602f8059003e257c02d891901b2017402f8059126e016c48c80a30136118c0c4896106620cb423681611272252c4ae823f017e0b2c1e4865f0b91007e02c805f003e0054080840316d9040602c805f00b6246408f810111ee17be04d801500f9040602c805f00b6246406c8907124605642f78100920f028c00e8138820300cc0a281008ccf017c02c89070cce2552483c90b12b60de44b4466792ba0e3c4b145d18ba2363c33389069403164c2614667803a005423381030ccd242e1c18d82920b0de44ad466780b2241448545d1920e119c3338397072217445004a2b859619524f9c1211786018a335c5d300c501e611080788ccf17446c7805f0cce19a6571839d15cd199e02f8d8f0ba22ae448389f300b628ac00e801508da29840908d8d0cce3604335466789a2135c3348d430ccd36366c785d100be2b9a2e8c38b070a0dfc6c78aef07160dfc6c785d1120e0dfc6c7838b08da36340908a649b4704845164d8d8716241c21684371b19174602d8a2c87e317441f84da18c8e11226cfc1fb16113676280830316e533ae2bb85710855241e483844719d5366e05b823f1b33178c5c885d30006018a6cbc38707262552501ca0315ca0e7c5734a03872a280a6cac37f07160e245784d9383222e126c8c38907160e1457f4bb5848a2ed26c7c01f002a0d926c4c96306f6256a507ca0f12bd35e602c8d788bbb00d42ee4d7986f60e1c4ad4b6d86ca2552483c907003a00540814a0f92b20df44b54a03872e2bea500c05f15f127fe2b182b093fb27f41cd839d15f527f657b839f15f1241e02f8059141e241c4ff89fd073a280a4ffca0f00b2) (q (ReplayFast.packedGroup 6 0x12fa766c29b056109b61368be09d97134c3b54e7f808e32f2563c307053e0b8a23bc4ff09c506be10582f505e203bc5634079890639fa003c2210022001c30985df0b9a01e40d7847706b21242764c51518f928f663d872c9127092c0e848539126214c183880e933b13b4108499793da16fa0a2c997028a05044ce4997932e051c51e49d593aa2612763c9d30286276a4eac9dd0286275250fc147028a290249dc60b0c55245648a812d0242287a48ac915024624ea762c19d041d2f8e0ce8b5a84db2f8c1364ec381a60fda760c09d1d7f029c1fb4ccd87b2333275ec0730d95181e2fe86068133090c04c461f831e086c30f4ebb92fa25dc60f897a9d73046c4bf400d801a3ade0088b849d6b098429b4eb383ae02aa758c1c11751190e2428373098511261f183aa884b15dc2b884248267112409985fd0c85339e673851909e13abe0218b2c834f069c2fa4b7f817e0f245bf4e9b88ea3a6c2494345809e0d122e5c33f0076172a2f7c1610bdd1d36066805902ee1d32756c0db02a604ca0cfc213041e067c2784eab82c2045a754c47d09e53a9e28b85569d4b145c2794ea389063252750c37f15dd3a7e08e811b12613a7614f82fd05a13a6e71581a303f208ca74cc2870aad345e03e823880eb32541058480806700cc03a424782b6091a334c11b0cd129462768a5080f302c403c41cb80aa072a60ec06f1a2d2e0e0b98c1c83fb07f45c14e978c2e17640318005039d3a5603589209d2714541d6419980820662748c283037207da13ac28504ea02aa747c04d16aa040a746c1bd175114ce2c785330b79390e721854a9d1701341b24e89854a0b026fdc5bd04ba37ec17a80ef02713a1e0c389ec993f148c64f4cfd87f603ec2034a2584ae33f24f6c311061e02aa4a2c9ed128a0474512453b813e028429d4e85814a029c29d4a0f9406283a741c56f0ae203ca2eac5fd0ba939c625b85788dc30c043704a13819a07d2083c04d020d275e7388898869b104c1a6492793ae249c50989029d03086c1924e7f8a2a13ca49bc593126d39f653b8e509cf705dc179478786060c043c34e7984a2095c2794e7784a2083a59fc8c511ea235201bc037167d278615082c0868b0d1401349cb876211fc1a2849e923b24744f0890d0242272a1a9c353075528561438238923b24bc48e8127142924be08d811d125d39ae735878486a30d441d54e7584c614fa739c3e706ed39a673487ac85a716141694e7190e60bf44264e6f885a108a72fc3ff01e5397672e8e5e9cdb0a646874e6b8f8a07ec3fd4e6991da07ec439494187060e744a04e6789ee146c1074e6585460a940134e639bda166a730c09f014214fa6cdc0551b35397e42a8307102121ae437850510d51bee17e86fa909f213c18388089cbb0c0c18088069cb70c041714e5981ca039c2bc4e5788fa309a72ac0eb084d2e560c88b949ca710bc3f1471b88621c6a364c42f086a1b22387c42f086a1c3a728c593097d10862138c670841212e2be858110951fde26484d30fed393e04f809d063932261f98c889c9b07d461d81ee9c97132c4734ca585ae3292724c255063937766ac8b711bba0c4c6454ddd9ab214745b884550ab20c4c6ee4e479c6e0afa722c8190b35390e27d8c089c8311446ac4e3f861a31a271ecdb3181138ee1818cf09bf70c4c6fd82f09c73164c2bc8923890a248a71bc1b5037e009a1dfc4d70b3901c603883be9c6b136441b4e3389f638aa718cd150a9a086c7154e2f83522b0a716c4470b5d34366868b509c5711d42714c0380be300a714c3a3170d389e1af88f49c4b03f468c4e2385b235ea710c3611a9d2a8617d8aa09c3f163c2de4e1d87fa36b270dc3e3075d386658788328b430b642d04e1789fe3652660c2f719820bca708c2690a99377e0d18e109b830a546e04b059bbe2c125b0c1f909c51ee658787b8969f2d3c5b04e15831e171c31081fe9c2716446fb4e1186aa12825f2c42f17c9383e1fd8b149c1b010c0f844e78746139a705c59b0ac210121dec3a3077938260e184a09c0f16042bf88229c0b16142d64e03852e16041684ded8afa37b2700c5810b2d37fe15382a9004d37f6186833496c30c345b082f51bf709742de4df985e22a542bc4df7861a16fa666c34507592dce23c8505199a2dca6fac4ff09c2157c2d6466185e60bdc12d8660893b11ec24e4de3868a0ec246ec4d909ae23724f9c9f31bc5211e2be8581108d36f61ec8dbc9be720c4441830311a92d4617b8b5105e52b8e1cc8393070e2b8a240c57505e106de24081b7093537c62c985789bdf0d7424842af86d60aba6f6c57f0b0221026f5c361081137a610882f09bcf06a468a4de581f61b7a6f1c30d146d1ede2bf87b696d70bec5b54de1851a0cca6efc1a30935377614780aa9b6b10bc6da4ddb961e1eda5ffc28f17fd37662c485ba97a3161c5e84dd79a322032605c297181537560d48cb89ba707842ab422780e6089a6e8c073077d373e023807c9b9b0a5c6e04dcb89f609942ab4dc9850608ca6e3c265046537161b08dba837708cc11a855d0376370e063807c9b83068c1574dbf80ce08e26dec3530759339e1ec8ce6969f15c45a74dbb81fe36e65e18408994703fc6514db786b6102a6dac4d71a8928de51b85be9b6713ec5c34db185ee0bc40b781389b5f0c741784dad8b22) (ReplayFast.packedGroup 6 0x178c4bf86251e993d761ea83d7130a3d6e207898c9eab0e2c20a89849e5b3cb40b489751eaa04847abccdf11e13cb666f88f11e5a01ac4b9816512ea04847ab4f2d91e226041278f2d024225fc4ba81e102d625f44c7898d016e15141eb85a91ad219141c58397073a14444c289831312128c5924f2d91e226041278f5712ea05940b58973131a0f5c7ad802f12ee076c79680b712f93d6e0b5898d07ae093c029815116f202dc7accf4f12f93d5e7a8898e9eab337c0bb898d07ae05bc4b988f1016a314474a4f519e9e3d425d9cbb312e53d467a8899112fa09b647889810646090405a8f2112ee09b410d897b16263d4e1c589849ea323c405a89811e9e25f42a28b110c523c842eb8be112ed3d3e0f0897e9e9b07844be83231e7315141384f2d80d605445d2cf391749351e0b4817302de25d44b88973016a048474a4c51814e027405188f1010e0924127824312f626044be8d4702e605bc4ba897119ba04840ed8c2112ed19ae028824d094a2e142f180050cd5194602f80ab19c208ec12f825512f625e44be81910ca2073c30d863318a2137c79689869e7300bc19d4c0f819e303a66fc1e312fd2cbe597898f1306337c795c3931315337e4c1898f071e11b44c44c33872e0ddc1a189828ca3129c25289851866264205fc9910a8e0f2c05f84a3047602a4328897100a6057c0e9897904b212cc4bd8d0b0c8a143426f8cdf130d074e0af805305962f7c5d685c90c2a003c0e94bdf8012002c5ef4b438a8e02fc11d825f04b625e44bd8f2b12ee2ed45a18f388ca30dcc3284f4b80da06446bb4bab8476094c12a89791302064416581d30bee2eaa799c99107aa0f444c289871db62d2a6c7cc610305015e03684b9130a015c4c780ad0142027404f8d8f11e203340648bfd131225d44be83c70a9208f410d8b7d02ae263479983811315363e25c8b6298c30484614c11912e107fe11e821b04da30a40ff4b63930a24b61c5898e827f017c09f441998c225fa19dc97f03ba25da09fc2ef125a0f9c0bb8ce10676261c6c78419027e13bc5b1433b87ce05dc670833b1aeb103c4c543c589ba085a19dc0ad00a60f1403785e90c16048c0c1832119a5037e12680cd067626141ed80df1aea2fee252898e81bf01643098617176e173459c811502260b2c00180df19ba25fc4c081e902de33844bb80ab12f609545fd897c9aeb35d431dcf2912ed0cee12684a907aa18ec19e836f13060cec7a4c04306c918ee31c863b16722e240898f47801e073a5fec05917f92fde11f824512fa2fdc4bd4f3382aa3cca208c41113153d16253898e9e873cec16a474d87a61d344c64f4192fa3cfe0f5897e9e7b0e0c4c74f3b870a0de44788b2f13053ce610d826e9e6f0df44c14d9380da364a79ac97b19a625ca799c41112e13cae1c28f2a9e6301640668b328e9b0f1c3a689889e5f1514252823f19a201b4035800b12f625cc5a281cf05de096c10c861b042618cc26e850c99a308fc02a8b850bd62df40c581910c8a08644bd850d19a22d6c26e82eb16a13cb61f0805f0a8a129411f8ce112f62ed430d86330a1a13745a54f2b91e23ca60f4897e9e4f25c4792c41b131918664b88ced0c313c8e5d1897e9e4307744bf43878822262c1c3898e9e3f0e244c54f1d84c616e47888e7497473c744ba8ba301d603a44b9815d02b626344c08b4d082230f44c2898b07020b5278ec153154a25ca78dc05b1309194612783cb06ee106c251898d0b52058c2888b3b0c1a194278cc5430a8a26244be82550cb10cf6254833d07aa0dba5fdc18f043606b45e681fe911b2fec21548538e521be44cd86ee90a30a0c77d480d90a621b417e8840900b20ec44682fd10cd200e401880d060e2142401c3030602200a3cac85306060c044024789882610342bc47878f121e1c3c782fd0f291bee37086fb0e053c5e29b81f68dc31b843784e5d803207624ebce5d13ad2716092812b025a27125e0c0b517813c5643f875701fe1f32789c73b0e29379620f85789a0b341450283b9131134161dd83b5130d1b8e17b816f05e11b8637086e28e7734146f2873a9e2315d4275891a826f03bc09b485f9052217c17e88809e1f146c2ab4905870a241257bc38f15ed32ee65d83629a2711e46894ca3885e328a786c07303f63272785c46b0ab93c2614181c69e0f07ec7154a318506155a510ca590242288232fc38b0cbd2756233855c933326644ea4a0188f6280232dc5711461123e4bb848f130518d632d8635168d12f62c7848309793c160128023055508b6116825505ee05bc0554f0388fa008c1058c95189e0f941d54f018416174477fc2371dfb031403e4efb837208ca697c4d51a5d0a7614e80f705613bce77987e09df3032461d4ef789921c923fbc7f70fde13343f84ef588721fb2779c3610fa93bc66f685989ddf06541a24eed88b231b2775c42f086a135c3854ee98ec603f439c4ee79172230c26388be8a4b14942ab4ee5834617d2771c4cd09a622d2770c8b7099222f276fca250aa9026605f80989dbb161418385ac9db7120c2794ed985ae378276bc4830a4e13ca76ac2fd16120c946e3c1f91b8d3a6e1328e9a98b7096c62d4ed39cb2009a6a4c30d06652ba60d48d48876313741d183b115d112f629384bc944b0fac5124ed18b22116c2df4e7b82e239ea767c58f0a4e)))) (q (q (ReplayFast.packedGroup 6 0x3a44b9815b012625e402a806b01da03ac02b80230bd22c844c68539078e185e20d89848a73008c07580ed0c7203a44b9815b00d6015c049897900aa24ac2f4801d000a0f0c0558b21131a18ac30b82fb0042262416a8c0512ea25f419182710a8224b44c283cd130e14e42518bb512f613b433545398a7214f427485b30af12c861e98985125b31cc6b8492b803a001405680b901560f7c4c4463981d225cc0498979003a00144c8892b015a02e4055898907b60f741ec8985131a261c21c86388f231374335897a8c73342431c879092572644074897302b6024c4bc805500d6015c49588930bd22eb43068637125a2614254899d9d6e0dba496c0e912e6056c011841b131a16a459d8c6f131124ae2c984a3132203a44b9815b05f6024c4bc80ed01d6015c0108579090619ac4bd8d93112703ac07483d707aa26345a689848cd70bcc10b409381da03ac01081d901262614301c4b3097615e22ebc3a9078b0b7c1e2409399be24b447840578476007400280570bae2644010809303b214a4055898f0c0626141c18989019a19261c588f08c07024c30185d71321180e0108ab88baf175c04945fb803a033460340578126015c4c885d784863d62147cb47130d015e02b83e905132614122c3df003d015e049823b003a008400280ab048a085c4bd823d12fa0a2402b833a85130a3c29c4245847600740498023002e00846ff83ff03b208ae2588e708127021c11d80d70046005c00e8021000a25e4126824b047e09144c8898112fa25ec26d89890bae2c640558bfd12ea23c42fd82df1bfe0bbc4b98093042208ac144897719aa14e44c6860301da25c41d98121130e2f842ea8b468c0731cc0cd409392f209144bd824b130217ec1778023003a005c6ff824d132200842758093131a0ffc67f841d01e5024e4bc824512f609344c884ed130e092c4c085fb05de25cc16f80970126035c21c8b471b42180a2fdc979047e25f4002823b0bae092c4c0801d015609144bd802116b60a1418b45d792f209344c883e9130a007400f84db849a264400283df17ed123e2da84eb0af107461f281b189d20eb20cdc385130905ae597897507d2060c2518377068605aa0c1c23f017605540c681cf1712103c4c683c91ad2364c037897b130e13b45a5417584ae2f2a09fc97b00da086c5be40df931e037c1a18983081e3caa06fc3e700b20014739840f1316037c4bc898f073226240668eb281bf05d406f898907ce2cbc4ba8005027e08ec11f8bfd12f904fe73984a3083625c40aa8115130202e46c98e9512f604fc4b9417581be26245978975083625c40aa84171ce6128c02c800507962644639811513022ccc2dc8263063e01946ff4115859624ac44940df965e25d41f3841b12e2055473984a300b2001406680df13223cc44c082cb0156045412e85f912f605465c489ba81bf2cbc4ba897102aa037a002c15111e200144c4809d165a010c0b5c983071e263a0a8c005131204461ce898e817302e405e819a803f3cf44c44005803e25f40028f3f11e1007e760800511e23ca42a0800511e230344c7848f003e25e44bb818d04ca07bc00288f1165e25d405d823f131e02744c1803b06fa2614596801b1642128c0e786130c3618542e686490c5206c426d8271055a165419082dc81472ce432b4005931e007c4bc80a3016a25d40b3816502d225c44b98981059605445cc81110bf22ce40028b890bb23d34251889282a3028c05a897508da3142051cf53003e25e40b5898d02ea05440e8898700de028c628818313022d7430a85d7082a25c22ebc24b0596073400785c8830705a40b98975024225c2051c1d1130e01bc00f897902d626340ba8151014619ac4c8839f1316060c1cb8be100c6260c4bb8029000a0d0c5928593081a128c2578579170a35dc6ff824512fa33ec4bd418380de007c4bc805502a2174c2ec85d70be217ec683860b16ba09144c0816902e605bc5d9897512e225cc66e8439026a2c240c141d183a214de1cb8982898b067410b41d1997e2d2c2418cba82eb029c04e8089098a26440b5898d07a60f3c4c28987069632fc74983f682d7007c4bc815102ea05dc0b5897103a22602262c089012e007c4bc815107ae3d744c6817502ee18644c041d1898a25d200fc01f0a6e25d459788f103a226444c7839d13120e5c1c58983130a12e459245379eae007c0908c5112e23d544c7401f9eb2007c05bc0bb016e066e4ba8b2f11e1007e79c8151014a25fc0f181dd11e2263c4bb80510a6e351c2ed898d0b9e3d7c4c082411a0e261c00f897102ce25d419189fd17363cb44bd82191322066c4ce401f92fe078c7af898f1a8e263479c85f11ea225d40b28cdd003d3d7e79c85f102a205cc0b7897119ba044a79cc5d30a6e3d5a796c2431e7114de4c78f59014a02dc5f0839f071625dc4c589850a6e12e44c884151e5a25c27a6c06301720e5c1c5898913062c944c24b9982ce05944b88b9912e52ece0b4817302de25d45d989709a8f05dc0b58f5112e918e6306863898a3262c676812d02ce25d20e8cc5103a2263a628c3d71eba26340ba8cec83a331444bc824d094a351c4b8812112ea05940b5816919ba26344c082cb03a2185c59c8eaa9a8f059c4ba812d1eaa262a628c05100c205447968c511a8e25c44c0816d02ce25cc4ba806b016a) (q (ReplayFast.packedGroup 6 0x103c0e8c39b131506c605c802306ee128c1ff801f12e2015c06b8161079217240358bdf12e625e4077860281db007c4b880d7004603b4129825504a225e44c0897b06ee128c42181358bee26ea076c0050cb22ff44c4811111e103a67a7897881270b2c0e6401f80ae035c01180e901d603b44b9806b003e04d4049899104ae098c12e826112fa26044bd8979016e0b8402a81b1130a106c4c681d1130e2d1c1e78b968363007c049899104c225e412e897b0322015c0d88f45039d06c600f8093132209844bc805501d225cc131898104ba25ec170819104ae25f405b8135015201ac02b80230c2618545db8bad04060f3426e82468127007c049897d04a2094c4bd89790362184c0ef84a31769077e0d88613003e024c4be825312f209444bd81911e36007c049897d04a625e4074897304aa2604128897b05c203ac17c84fb169a170c4c6898f0b52129443641b181d225cc00f809312fa09544c0825112f60b841298979032202a402b8023176e080c26e84df048d024e0d88985012625e400f80a90046075c1bb41b1812625e40d888f100a203a44b9801f04be260405b8135013e01ac02b800507aa17ac2e781df06420c8c0c4897483bf02dc796898e836303a44b9801f012625e412f898104b225ec1708981165e25d419180b70c3e077c4bb4093816e04d4074897300d6024c4c683d7036223c45fd80b7172618ea0d8c13500aa03a44b9806b00ae2eb431b85eb171205ec4c284a90023004402d417b931e10540adc39f1315024e4498055016e04d400f80e912e601ac02b85eb0b9e2e240ad8981012623c45978975162215144c7415b84b625ec0c8805b0c2d04d6074897302ba054c4c68975165e23c4049c41b130a0e24208401f81d225cc0d88985003e0574792401f803a001400f80ab02f625d416a815b1322303c4be8547079602b409a8981012625e4074897300d6085c668417b82b62644449817a842f056c4c8809317f625e20bdc0e912e6054c049897902b626445fd809312f2015c00e8005003e02ac05681b1130a05ec4c380ed01d6008c6c9897b076613bc6f241b182b6264400e8005003e02ac056809312f203a44b9806b00ae12a41ea8f4312ea054c641899c802300441b7417b82b6264400e8005003e02ac056809312f20154074897300d6015c06b802107a206c42d3817b130a12a47a1897502a617a42f583871b261804322898d12f62d1c1e2851282f706c42d3815b13220f4400e8005003e02ac056809312f20154074897300d603ac02b8b4d131a05740bd41b182b626441e8801d000a007c05580ad026a2604049897900aa03a44b9806b01d6015c06b8217130a2d3418f898d05be05745cb8b4682b7001409a898101d203b407581b10592056c788857882b706c400f82cd0a7a150400280e901d603b409a89810592056c4c3801d015602b44b9805701ae0c7c18e82df064209f44be82710c4e17f45a3841d13190b3600280e901d603b409a89810592056c4c381b118e6085c4c2415b89d213b40ad8578859306c400f8135130203b407580231cea31cc4c28217048f0eb44c34217803a001400f80ab015a04d44c0809312f203a44b9805701ae0f3410b83871319085e02a806b02ba17a4300831f05be2d1a0d8c01d000a007c05580ad026a2604049897900aa03a44b9806b01da03ac02b80230b4e16d42dc8579131a05740d88987079e05ee21c85e90c1a11320adc5b51235007e049897902f6056c4bd8191078603a44b9806b00ae007c4c283e707d226344c8815d17f62e1200fc01f02f6056c4bd83c3014204d44c0809312f203a44b9805707b6305c1ee898513222634254815d1b2505ee04980e9017224ac4c483db130a05ec47880b512ea11b478f417b92e602e44c483d9130e0f744c6843907b626442608b2f12ea25e405c898907b62614254876702f61c5a0adcf23002e056c1f083d9130a26240508385165a23c20adc0e912e601ac02b83c3012625e402a85e90c0217b431f815b01ae00844c38247042e0b7c5a3898d07ce0e1c4c24247930e26441e1806b00ae01542f6863f0bd6191426e8cab048e10e44c683e707ba26144c484a9068214341f783a6848f0f0c011801707520cfc1b3898282b70f0c06b802107d20fac1f28985131a261c21c8b470682175a09ac09312f20154074897300d603ac02b80d700420bec0ad8639125614e4300813507860fa41f583e50bda26144c689870c7e10e45a3834105c21e441d441358c7224ac074897305f6024c4bc80ed01d6008409a84a318e62614164824712f50b260ad8057004606441708d93176a0f343098987176e0ecc26e8202848f19ac2758df0826b18e449580e912e6024c4bc80ed01d6008c315841f026a261c5908b34826b008c31c841f125603a44b9815b012625e407580ed0c5614e4318860105f6035c010892d0cd614fc4bd85a70b660b841238579026a0b34164843a925b015426e841d0af213ac496441f8c7224ac074897300d6015c0ad809312f2015401180eb01da18ac2f6863f0a72180417d80d7004226345ad898708722d1c170897b0cd613ac26e857907520d0420f898496b725cc1d68b2180aa1374276892d972a25ea315c62b131a0f4c1e78985130e07460e88de48c57106c4c2862b079a261a315cd63083a15e229cc6391256) (ReplayFast.packedGroup 6 0x261c58e89828513007400280ad017202ac1ee8988826b355c5e940ed826a03b44bc4135826a25d4147897d01be261418489910952007c4b8805712fe0a2405a82e0851305840064135851e25f406f8985061226442548135003e25c4002834105120b341658419130104d600f897101ae094412a897b13020b2c09a8eaa86830c244c8828f12fa007c4b880d705be0d0412a898105961e643178eaa86830a3c4be80cf01be261418489910952007c4b8800505120b34165898112fe0cac0c44309851e25f400f897102c2015c06b800504ae24ac0ad85c906120b2c4ba8981065e033c0c4415b804601b4037897b02b6261a184c28f12fa095c495801f12e2058402b80d71722048475c82e183d623c2147c0b70513007c4b8816101be261402b82459e8a00320adc3e507110036641800d06dd004606f8985003e25c4029805700d605640768979048a25f40ad80b7094600444c683d30bda18f44ce40118022264414489810b7209144be82e1003a001400f812f0046005c18f8dff1cbd0a26122830912f909160088991003e25c403580df130a015c00e800504ae24ac12280ab17fa033c06988f112ea262409083c712410916008899101be0a220adc0111322037c4c2824512fa02dc00f897102b2015c035805306ce17b432380ed12f2056c165898105c200444c8812f1d06008c00b801d000a0e1c4c6828f0682007c4b881590b4e112a147c01f12e200140978e83002226444be82e102b603b44bc82cb13020e1c4c6801d015602dc0ac805700d6014c1b385ed0c8e17942fe80d700460a3c2d3844d0872261c1c4c4ed07650a3e0028e61063e13b416f828e870f00740118017004216e478e8cff063d0d9e00f897101da25e40ad82cb130225f41708011132204bc06f89850046005c00e800507860f4c1e680ab131a261c2dc8d6f09da0d0618f8dff1235056e4be82e101da25e406f8985003e25c400e8005061226040ad83c3078e1d3405582d511e219544ba415b92fa02dc0ad430985c202dc0768979003e25c432e80df130a007c4b8801d000a0f0c1e380ab1312033416a88f1145625d2170c0b7002226440768979003e04bc741897101be261413189810596056c1e983c7131a26241ff8bc4802303b44bc801f12e2056406f898500ae12a41ea8011068225f405b830905960b844c043418022037c4c280ed12f212a400f897104a22eac4bd401181be261407689790952007c4b880d7003a001400880ad017202dc16680ab131225f416583dd07b226044bf898d130e0cac61f86348023037c4c283d501da25e4254801f12e20564035805300ae17ac2f68b890c7a0042184c0df130a0f5400f897102b2015c03580ed12f212a431642cd81be261400f897101ae007400280ad017202ac4c483dd07b226341848986848f094c0ec41b181be3cf44c240ed81da263a0adc01f12e201ac0ac80d700ae1722076c0df130a25fc0f1864881bf007c4b8805300ae03b40d884a301be056c4bc84b91322263c123897300d605641a085eb0b9e191416689811e9e25f42a28f2d06061442166c01f12e2014c06f81b102b625e4123897302b2015c035898f097226440eb84bb0966128c0118017003a00840028f1919fe0b321a0c1b102b625e40eb801d000a02b405c80ab07b62622166c31f0b4e16ec28883e70c6602ac05685ec848f03bc078860282b7056c478801f12e20b340b0898d081e091a166c023003a005c00f897101da0b2c4c080570362128c06f82e1000a25fc166897d06560c5c6ff8659131202e46c9897b19a6397a166c01f12e203b44bf82cb1302056c47881b10946015c06b80b7059a0cb44ba812118623a5a166c1b1068212bc25a805701be128c00f897101da0b2c4c082e10046005c00e8021000a0b321a0c0b701be007c4b880ed059626044c88f2f131d0b8612a825b12fa25ec05b8d9282b703b400f897106820be400281b101be007c4b88b2f12ea05540ad85fb131202e4251897f03d607a44be8977131e2e4c797806b132225cc25a84af16c9056e251825503ae096c4be897912f602dc7a540df82b623c4076801f12e20b8406f834193020b2c17cccdf12f1037e0ad88f1078606c400e800501be02ac67082631e65037e06680df13120f244c642e182b623c459789750362128c00f8971002e048c75c8b2d131607ac0f181e9019a3d744be897912ee26240c1899082b706c4076801f12e2008c00b801d004200140ad8ced02423d744bf897513222ae425a84af12f20b2c4c08263065a0b3667f831682b7022404a81b10946007c4b8805701ae044c59c8e9712f212e44c8898f1eba056a13ec01f12e20074002827c8363008c0d8837684fb3164069898117de0b2c4bc41b181da007c4b8805701ae005c01080a901420f0c1f383e107b607644c68987131225e40b0806f01720b2c4c0897f17222cb461e88f1024225d2076c01f12e2015c06b80ed07860f9c1f083db131a261c4c4816100de02e42e440ed802e06c44c480ed163e23c2076c0ed12fa06c44c4802307fe0ddc00f897101ae091c207898d02c2045c59c827d02420b26236897484fb02dc251801f12e2015c74b89790c0612e4077899112e60f5c74a424793160e7c4c741b1803e25c40d8898d081e262c123839b11e1091e59780df024625d210bc98d03bf))) (q (ReplayFast.packedGroup 6 0x2632008c05d1302015c0088115130a017c002809912e205844c68b33012e264204cc0b9131204544c280d711e210540e8405d80ae045409a898480af02e44c480d711e2015c1c8898280af04544c28343013225ec05c8989022a261402f8057000a01741bb8ce10156260412e80be80bb035c478805100ae02dc02e8979047e04544c283e1130e0f9c4c68d070c4a02e44c483e91322151c1388321015200140a8898102b6169c18e415b80ae01744bc823f016e035c4788051002204544c283e1130e01bc2f68647017226241f38b3b1319054602b805d12f208fc05b80d711e201440088115130a0f844c3806f0bda191c1f3898d07d226442d4844a813302e44c48011022a261402b805d12f208fc06b88f1016e0144002806d0322364c68584a30c4619141c88983068632fc6b88377130e264405484df0a8e0264101850f06420c0462089808173004408a898500be015c02e8979047e035c47880b7000a0f6c05c898f015609744bd81511b26128c1cb8b251305054605c8115130a017c1ed80050156098c0a840b9931e02e44c3806f132204544c283db0022015c02e8979047e035c47880b700a200142a284a50ca226040a88c1d190218b418186251e5905464c0813582be058c79340b9822a261465f84a300ba04544c28057132202e44c0801112f208fc06b88f1016e074c0bd8970817304544c283db0022001404bc651131d004608a898500be015c02e8979047e035c47880b7000a0f0c0428011012e33b44c08ce112f602e44c4813502a2264459289830062018c2e9898f0c2212945da40b98172263402b805d12f208fc05b80d711e202140088097130204544c2805f07962ccc4c84151800a04544c2805f026a0f0c02b805d12f208fc05b80d711e2021400880971302338479941358172263402b805d12f208fc05b80d711e202140088097130204544c2805f166502e602b805d12f208fc05b80d711e202140088097130204544c2805f000a0f241eb83cf131226444c38263174100460428971022a261402f805701ae23c40028f5d132202e44c683c9079e26244c38ba100220b2205cc1150171043e0068005021e30a202ec05d022f04344c4405d80ba09644bd82611322015c05b80d711e2263c2a28f2112ee2efc26e84df130e333429b405d80ba04544c2405d821a262402e8005180d04564c780d70c9103b6076897e821b263c06b839d11e103b65d1816112e1015e4be8057131d03a6630897480af03a402b8005094a129c4c8898504ae300a02bc0d711e2015c02f8f5280af04344c880d7000a045408b8979098203b45fa80ab12f6015c12a806d176a260430a80d711e20e7c4c5840f1eba2d744c64117822a035c478800517de0dd47a9411581ae23c40768f5301ae30cc47840ed81ae23c400280a90716261432c80ec821b035c4788005003e03b61ce898881bf0d0c1c7898281af3d0479480ed1322016406b8989019a001406f83db015625dc17c898f0a8a08ec05b8b2f12ea12940c681cf168a185410d862912f62c4412d898081db016406b8989019a001406f83db015602dc1328b2f12ea0034130825d04c625e44bd898106463ca44bb8ebb0c3e07f41658c2881bf261406b8989131e303479b40d785f2263c06b89710706261420a80de81af263c06b83831309035e597897502aa08fc02a898f0a9202dc06b80ed131604342f585cf162226044bf8f2f03d226440b58976821b0f247ad40ed8732263a06bc98f01ae037e1cc898a81af01bc4c383e1069601ac4b9806d12f6023c5978975047e02dc02c800d081e32fc59e840d094606640e989771302060c09a40b9881e261204bc97102be186204ac47d093d0226681897280af23c402b8085801a001408c4057816a25d405c898912e2015c2368cec80af02dc4be825312f209544c08257132212940428114803f034c0ba401d802a001400e8257180900764ba88f112fa00744bc801f11e20484136898e803f25d4478801d12f2004408683c3000a11846458c4d097212dc4c283cd130e0d44213401d802204840448095012e00340028a2b13022aac1908c8b1b1e313430584a31d2d0046130826312f228ac4c0400d8046037c4c2800d07860f341d58986801b00444b9801f12e2015c06b801d000a03b44c68117001a26440ad83eb015605444c482d5182203344ba897d11e2048447b4151822e03b44c68289036225e406f8985003e25c402b815112ea0554122415181be3cec4c2400d81be26140d88979095203b44c681170512007c4b88057003a00340aa8975165e31fc47883851311045e0d8897901be261400f897100ae045c16689910952074c4c0825504b625f44bd8b43176a262430d863d1a120cf41474117815206c44bc80ed131a037c4c2801f12e2035c04280b9016e26244be827d04ae094408b899112f617e42548150859b06c44bc801f12e2015c06b826304ba26044bd815f05962fe20d8c1b104b225ec036805704a625f405b801f12e2014c12f898102be2eb45cf80d7059a25d45c886571d72078c47842cd965e23c40d8825312fa02dc00f897104be26040af825912f601b4076898d00ae035c5c8846319d906c60d880ed131a0a2400f8971003a00144c48c7f07ba25d40558155019a23c409080df130a007c4b8805701ae2e44037837f051f) (q (ReplayFast.packedGroup 6 0xa262418ece84fb164c321427b82823ab2138c5911dd909b60b68b80818f031c5f94267862637ea12cc6671705047e08f892e84ab3c5c0fa425382de3382122c171019d087e12e84ed1921085e6c58abe8407165c2af8d4a83fb099c281854c83bf077c0fe41ff8a02152a008c3df002107f667787fa83bf1f743e98be50fd1074e0ba8b0705e107460e888e70a0a23aa0e8c4ff0a0223920e6c8e911de13f44764035944224f2003c18d00aa088401a80690c26001c2ef85cd0b8a304c14e81ac839701cc11441b18a4e31f2075c0eb0555066e27b84f104ba14f2014c5010051066676f855c832301341b4418394a6286c090893482f707b40bac25f03b105260be814882d711cc6944117822e16fa0b2c2fb18850586238855f1a4613ca0afc35f0815056e1af835d11390566090812311f105460aa8180827f03e407e8752826b27b47688c9e824b163c22a85310b75045e19a8333144a16f2010c0190042040a08ac09f18b904460268c528187030c040410f8b1e16fa086cc370b7d03b60738da681d3113c23783db0845037e1058f031b61035e5bd8e7505e1033e0718138817f01146e140b981c6059409c40b7808a01f2051c4f707ca35b204dc4cf0136135c26888d88137133c470848d099e392a04cc20b046d025e28b85bc811309ec29240858a2a3a8a02fc2870ab9017628d8c5480af017402b8c0880bb16042be883280af16042be883300ae017428e881909f6152c1f7889b085e167202ec57f0b0220b202bc57f0b02136440c851d105900c6018875f01f21f62018c0fb01fa1cca006c00d135a268c10d89aa805f251401789c70256245a017c125023e240a014c4c70a95007610584f68023098c66d400f8dc21bec18183070de500360068a9b043e29c2006c221043a29ba002c2570aa60a4a001c5350a7a0f9427b4001800225e47a780d711e225f40018b6280030004008809b09b6045a001c001047a25ec1218991047e2c4c4bc400180220004001801d05a9000e00080d7005e004406a800d130e25d40078985010a25c4478800512f2000c2e985f10c2232fc2518f470cad0036042897101ae0f441e7800c800725d40028979010a25c406b88f1024200bc00880d50002003c4c280ad00c600c40018983164a128c0518e96800b0cec042897101ae23c4090802f12fa0044056809f000a2f842e985db178e173c02b897b13fa00a44c040578bb6173c2e9864b005e25f4000800f130a00440568b071626128c4c8898f0a8a3cb41378b11064208644c08e4f120e169c26e850a805f000400880d313120076007898501ae23c41e48216801f02144b8801101ae0f1c1ea83d313120b54006c991003a2632000c00112f2003c04289710022027c06b88f1000a0034090897f12ea0774196831700a200bc7a1898480a30a84162402f80ae003c0008979001a00bc008808512e2035c478812112ea033c4be897f065a393c0ee897705aa02b402882dd1bb2263c5898549027d015e0068011010a25c406b88f1024225d416a805f19d900be06b88f1010a25c4008812112ea0b540cd801105aa021404c8970801b025c0064029831e07fa006c00f000225e40068011015a035c5d288f0801b0034002806d00d625ec68089728003003c0428971002202b404f80d711e20034002800112ee063401785d3178e25fc02b802912fa07fc4bd805d065a25d45c6806b0111017606b88f1000a00044bb818d002202b404f800f005e174c30881cd00ae2f1c014897d03fe25ec0e7808512e2017466981cb02b225ca02bc08512e200044bb818d005e174c30881cd12fe003c00880ad01ae23c40288121021e25d42f1832d00b900be000897701ae23c4017808512e200440568063024225d408882d4800302144b880110136035c478800d000204844ba82d50722260c02b8b89016e01b4037897b1dde261a05bc0d711e200440428971024225d416a8ced015a35a44c6805f881e066a02bc011010a25c406b88f1000204844ba82d50722260c027805f019e25f400780ad039e0734251810f00ae263c4c28f2f01be35c44c8405f81ae23c41c889830022026c006818b004e0e141a189848003003c0428971002202b406b88f100a202dc19080010ba6176405c860b12ea05545e085e300d60532000c011015a035c4788063012e000402f40b9865a25fa05bc00f00ba025c02f409982c2263406b81df11e1025e008808512e205544ba82d502c2263406b88f11e760e6c6ba898480bf00a44be808512e2035c6cd88f08053003c4bf832b00520176036806b1e6900a604289710022033c4ba8155015a035c47880511b31003e00880ad01ae23c4028808512e226040af805d175a18545cf802912f20b2c049800f108500a604289711302057c06b88f100a20044056805d0bc6174c018898300be00a401789770326004404d80d711e20034013834316c5017e04289711302057c06b88f100a20044056805d001a00145bc8c6100bd00c606b88f10062025a02ec981010a25c4008809b001a01b40378001001625ec4c3805d12ee06541a28983012e174c30880931e4225e204bc011015a035c478800d000a0e4403182d501d10176008805d00bf25d408682d480bb035c4788009010a25c400880ad0242308202bc011015a0912008c115130a015c00883e701da) (ReplayFast.packedGroup 6 0x1c1237fc1170df70c6c2ce86f3885e10d438a46678cce1972376c35f1025199e72086668dc30d7c1ae88568cbb1974335865d0c4e045c2cb466b885e10d43884485890a387232ec65d0cce152c329842f086a1b2438a86fd1c761b9a333c1170cce10bc21a86c90e1e1b9c37a8d310e29199e6a285970b02211c4148d511075197e1508c53022206fc028465d981213ec08b859d022e1b2428f8e310e1d195e1b984f48cab045c68e4653822e167222ccc7908b214da0eac8690992218a0d0c1d50341194616b80148c972224264888e8c933bdc38f40158b1e049400a4647904a10cc37646458c8a133476541a184120682087c30d021d19163b984c90ed9190e41b84c910790f761ee83df079518fe6348c9b181118f641284d310410f662c0857f10690c1e5238ab1127a2ad452c89eb08720c1a0d9c3d903e1006600c81b31a2d18ee3ca880c8c73166c31ac5610b0215fc7038635102d18de2c087b68c6b349c41a4633917610cc391463190f610cc37f462d87f61722085c10b058113d62bb82a5084109c61518270822f045c27a84d909a220f467a872489eb045c31684f50c5f21440dc8283160e186a27ac4d10c5a045c27a8b2706aa18bc318461f80e6187a318c59b1c16381a27ac4d109ae045c45a876b0f4622941ad88a509ea3742316c11709a218b4317c42f086a1c32316c4d1022e18b46ed84d1022e2c3c4118b0d1bbe382a316c4d109ae2c3c41a46279032212a2c4c1710b11189632f890b12aa0e3c4ae45f19282250c1c58abe868f15f46d441178be23ac408b834709b220943ef8dcd175217c230fc0fb00010c7e742831e8c2710bc3dc4365820a00021a3c613085a17c45d48d43009e0d945aa83470c3d184e2f88ba9038217c47208ba9022e068c3094117885e045a30fcd430686164c21041178be2350c1aa8e0a802b045c00a853116dd184630882328be317c426b84d90c3e10bc72088b68c3f136426b86251c8217c22fbc35b114d17c630f85f70be210cc313462b863e027c0eb8e4c8c4f135c6d24625961e20da30fc4d7194e147e21a842f0e15130628f83750981186e6df81f08c3314b41d546179cb2040a28cc5191ad9184e6538b0d0fc518466e782348c1b2d7c72c44f59772235a0cfc19f09e908ae11585588c17117c2aa45fd88ce15522fdc3f50ab917e60278e0c8bef135c45d45f189ae1c8a2f6cc2b05e517960d18b0c8bb709a4320454b85ae27841508b49036a06fc2ed854b090617922a5c0ed1be10ff61fe854a8bd7061c5b745e585422d2416b81bf16a627842f1c0e30205176e15082d71989175e0be8d3a8bab145465845d388ca0cda2e7c4fb1ca1173675f846e8a5314a429580aa8977145c04b84bb084d17260988b14875b09a41d645c584e6170e14080aa8b6b028405381888b67116405545a9922a29522d3c1730855167e0f981ef01962cb2138c021058904d613881348a7f0a2c29f4589953204e41548df88adf061c05545259ab2115c2924411818a020200ac015082103ce00a80f2802300540084253802a094a08bc015022d066600a81988ab700545ff40ed802a03b22a5c0151c71017600a805c826b005409a401f802a007a116c0150459151e00a8cfe8a7f00546004539802a265a13ac01504e914de00a89ec8a6300547434525802a3772289c0151cc9144600a8c888a1f005471b450b802a3382281c015163113be00a8b32815700540554027802a009a276c5890b3d13a62448e1c89bf28cc72244db88661672267ce9b0a9913166508598897f111c6ad44bd802a3bb4645855a8977096c0cf83b517c5109e62f84271d4912d625e842903610ed62b78351076a3192254c42d11e9129e1b08d7289032bcc57584391495118e2ba8aab09e5118610584810039011e0418049008e0252226c5271d45112e00a8e468877115463244278912112220fc517196110762938d5688370bbc09d44198382324a17ec2fd1d022c2207ec0fd1b7110464f68116851f0a3c4b48ea115f10fa609e8ae087c713c427b825d1d890a3e49c828f12c50f865708ad709be2a7a09ac13513da31e21eccbdb04650f565328a4b028227e21e9c4d510e10f4646e88df09aa23aa1e6c07300010f2e2dd831e878f0df457b43c595e22bec1bc8afe876b0f8c1a843ad94ae26b40a18a4481e715cc07943a98212041c24f43a7803a0f9464a430784f6175401642f9841608d2176cb311ca104de0b782ed026d074618382f90ea107361da84e080ab014c02a8a1c80b3016401f8ed280c702c460f402d805a02d40938062827b07440e640f1827a04ec55280f10046029c1bb842a871305c409d4387990a27640a6436f82d23b42101c4d704050d9e0988bce868b06f414184a10aba031c11c4341874213d2172c2fd05c90cf609188fc86771cec789876501f21f8a183c73d05f30be43ac83070e7d00c6018870901fe1b52195c76f09aa1dea191c3231dd203ec07c87e086471c4c36180ff0db903ce0798922863b15d47284101816a0402189ca910ca62a7a184c2fd18850be618082fd0e950b864f28e9f142d0b5658381d904c23aa2166c141185d0b2e401880485930c045e642ab8ae215dc262419d88b233a2077c5750ae215dc0ce8bdb17ce12fa068c0ef0279004606880108127092c049428f87062412002c0d30009))))) (q (q (q (ReplayFast.packedGroup 6 0xc64493800f01a22fb44ca86c480f72a9420a8119013a01ec23383fc87c734b41f181c118ae168470443e38dfa005418c849f07c6194c4eb80350ca10f8e24f842d0dda01e42338217081a067c2098cbf069e0f8a376c01501ea0c641df80350cba1c4c6db87068cbb16742d3c4d909ae1c7a1dfc2cb077e275a24fc021002a0c643878415171e03842ba82bb014e040c00d83ab093e194c4eb84670709127e04e85a7093d195e2b886568ca3214c365415b892613540ad84948bff00543878b8f0576152c0fb429f8df21bbc14f85f78ca6003c36586f91a1e1ca22f5c8591146052443b45e782f6019c0658238833f0ddc6b88cbf0152067a03cc0790906145473e44f58046122408182c113c215c42d3834b09e9169e73384f08a97029404e82928a0b04e466044f9954a2f7417943fd86320ff40e883848967029410780791a81127e052829303ed0f2e2c8843a8767238c27f88de86d322b4113877c866b15c42bb81770b4d0cce0fd850509c50c7e24484f885af22ac47088e702d6230a0bfc8ab02fe238413ec361118509e626984cd0e3a22d45ec88c6845f1edc471417f918623d4469417b98762cb401f82c6802b0b5c0bd801503ce1d4419c417b802a0b1c5de8339002a31c416341378e7a1c42025c5f7116d005616b81370672061c025817b036a06fc0bf82c101da00520bfc2d7026e05ec19c8187009615dc00ac0151c9904de146804b863e0b5c09b8339030a1e2402582c10aee15c415282a3111a0b5c28783730665012e09b831f00960b5c19c81850f1206d407683330b260eca09bc17f05ae0b042f58279063e0a942878335065e04dc0e081db04fa278411781a30642127c696836301361c44147840f082a32fc49385ff0e7e125c3928391143e282a19ac5710aee0cd40c280ab0f120dc4446417f863e07041b182d7063e0da419782790382012c15d822f034634b4190870f0206038c259854b0616026c1e586ed0e7e125c0bf88fb1262050c49244b385ae0c7c1b485eb0de2127e76083f707be30245f8436984f20b5c2f581c100960cd460a81850156113c081802306d20f2c3a9842287971964378431f85ae05ec13f831e82f70afc2b88577058e0ce40bd8c15076712cc446431f85ae1e5413c82c7166e0afc1518e770aea15c41e586170e96006c24f82d7166e0bec15f82951a5a1e8c328865d0bce0c7c1d9825f12c21ee468787d38f4e13543d547b987a621921e5cb3704f217ac15f82a30aea15c42bb82c70c2e006c1e586510bce0eac1f1479584f20b5c16382bf0bd615c42bb8335182a061444680ab06ea1e523dbc76f119621941b38838896707dc02582bb036a009c25981f484bf097c42246ed8dda251a3d1c2d70f291e66747828e8f2b0afc0f982a303b11e2660a8e8902311cf639e83688203256c5678a6515261d9408042e185c21d9e0938121139917fe4b689110bfe24c23a6c789051d19363268c450e231d9c3a6839f07260e644ab462b941e280c6cb8710870b0e14315837f07222b4a1c2cacb12920e1456446bf8d7e247a3c8cc0907be18fa3b9c95f086210d43b1476b8906009a261c59309061e2426143fd933223cc1bf814500021dac0a189d2804f24dc1fe80268d8b1b0c65386c48ed7276c1bf89dc8bff24944b285ff123d1d9e3a6839b87360e541c689688737256c1cd8aee8d931b243ce84310d951d965328da312b51d4677c875082b3264c0ac89a08e9b1d343b2838f072225aa3b2c967072e2bfa1d7c3af1c3631b23afce9f123d1d4e236828e8d7f28d41c88a2c8c57252c1bc894c84bf23b43bc886f06ce2342115c6bf126900566528185051a3b640da817504be005431582a10a2208ac0ba46c18e56135439043cb8d8214dc296831108aa0f2a376ca3f144505fe1cb817e8d8339dc2f38beb09e505fe1bf8a67149e05fc4de46bf95060e145434003800613ca35ec6ed1029125e36086bf0d86125c35e4751977a0b1a3a6caf115da0e744ac474b809a185a39fca65149626dc0bf895a82f70afc151817a8e7b0d0c326473b8046006c081473398ae0b1a312c13d0a6a2c0a18fc263063d0cce0fa817506650a3e312828e82f705ec19947258e4a0e441ce89b68e4b27041cb89b28e23280c6c446f18de21c441ce838f127d1c464a38391157917c62f88724842f085c388899f12851c964a38ac5070a2b02388ca1906f224fa2f3c0a90bcd1c3e15f82c100962caa37ec04d0322008c08146f1958a250c1cb8aba838b32dc0e285a18e220b1a2b2c35f080a1594248458b8b1616822cbcd4d0b2d0b3616482cd16811ba6217881284c309842de46358c6a165a085cc7702150a9e6478b87190e092470a4209854e082432ac2f70dc6033a329c6530e1e045c32a86fd06361664378855f181213ec37484e107461b9237ec4350ca51aee639842a827f1aec09f86fc8e472d7c6d647178382126c23f8b271d160142306c60d020516ce22d85b28e2b099c5dd441b82de106a133c5910339028e05184f282bb0294133413382ba04ca2e5c06f0b951c460268c568e1b10bc21a86fc83db075c13981ec8e171b8c6d7470995aa25441bf8ace8e0b0c6c37946ff81de0b1232ec65d1d1a199e08b87050b391976758865c8c573784146862a8cbb197433385250dfd1c1608b870f0a3e10bc21a84751bde) (ReplayFast.packedGroup 6 0x1bf41a780f50e22095c21684af07fa0ecc12f815f07cd042e18c800f0dfa164c07a84830cae15e40e283f90ee6179c2e684090e250346002802f05b2005415080d100a206d40dc81bf03ca042c08a8b5306c62a941d8802708e217fc09b846d05c20f443e9815905f60bc40fc85650766138a0acc21d11c233c444541379662119448e411581a20562085c02f05b200140688051037207740f281bf036a068c1508015026e10b42618593004e2d4c32f8471154a0ec40ad82f103f2324408a82e107a21f4c0bf810b09c5056e17d815b0201034615080150dfa0344233862b06ea10d417980cf013a0fda21ace4f07ed0ec62e6872b0e021b2c134807b15510eb6361872b0e020eb436540d1805e0a8427c86fd0e760af400a82d9000a1c44147825706ea10346398603090607c4068807b07a210d423482170a0637cc1d8856589aa225c424830311dd0ec647088a907de0ec2281ca27062604844a4443585f6040410ec4d50ac904063b78d651115034638882a109f21afc0688469042e0402068c503042e2bd43b28624800b0d8c002404b80f6136426b80d0800b001432981590cd6005418c802f05b2003c1a781c5082a0b64234821d00f6136426b804b0c7908762d0865c82b30a8402881b5037e1daa002c02f05720af407a80150ca6120c16c86fd04ae10d417d821d05e60bc427c80050416078423385e3008a02e40ac4435805e0054329848305721bf432b843506320714335c66b09b21c1221ac653090600bc37e82d90572195c15e800503c210d232bc46704ad10d632985d109f2120c37e825700421dac022846b02b31bec03d84d909ae10d40ac87a484af1d34388400585720af400a81f10cae095c261862b0e221964002820b0dc5195e2418e508c7b27bc4a4812714b918ee3bd872b118633f446943b3876623822d4c72d1c0a1bba0acc159126608842d446258e521cac27f872c8bff179c3b945f78e521c842e68d4e8bcf10c446288270bae21fa2e6c72106be1c4a2e1ce4f092e0fda2d3c09b0b31168e329862485c30b843af89108b4325443b38a5e8047008c28245658ef614f66b28896869f0d3c38444f59876079c2fd434f869e25241c58ac8869f0e5c1be894a862729741cb8928858f194c3d6865311da21cc44c8d9f10990b0629a865306320d3a0e8c31901ea08741638b590e1101960328312801f0744160800f043912ce1ae86e106be1af43ad88a106ce226a1e9c4d707a61354477884906ce234a1a7c9d706d1003e07d800e833f051c3614143997e067c1a78142819b0334377872d093f0c0c3804497815236aa202c86b10e50b2e1658d3f0c750c1e0dc85e7048d0b1e18382c715920e3c569430795aa0c1c56c43bb93622b641dd8ace8803102c20084048897027c050853c8843095c14942459cf6091466043c5885e166426884d711690e361e28ae3071a2bbc1c08ae6878f119c14743c5878a0f1c576838315c90e361c6837b15f1104e31e882687fb254c568839115b50fa604d8ae087cf230c27f88c487c73bfc119436981360fa210ec2cb05820da40af4217842e087445c43d587aa0b2c18c836301360f8c567842f04390f8e1f18da511c50f8e6a287b687ab216c3b088bb115e0d9c41043719dc2230a1b4c9d7085e0b0642f884f06020c0c400424783ee091c0f942238ca604f447488911b2a20fa10ec35b06be22a210bc35d06be227a0cdc4d91a39050e1b8819a8217151411140e986d21eb2068c8c9116e33dc3b640cd8e5628f43934065953e2a9c10e89b0805f0054017817b00ce1d44065809d00ca393c06682c10e6607042ae8363042e1694399810b03460344007814281a3085c07480d1086a275a160c02f02f6027400a80650e6607040668e4f1a5a0b02183c379159d0b1e1c1837d1595050e24b807b14be26c40a18a488583085c21680e8842f0a844f081ed8bc63302074c363077e03465598ab7071e2aba03dc5a70d8100be01782a113c213e459b81bf002a01ec081873b01c633041798e7b02d2104c237407b805e0a844f08b37037e07040da8cc5002a040c39d819101c62d4c660876b014e0ddc2338216806b02942a58254805f00d40178cc5037234dc74885770ae20a9439d807b084a114c21083e71ce607b42e181f680f70f8c5c78c67013a1732017c03500f60b042b885a300f60b0416381bf054a15c42bb81c1006a00bc6128420805f005403d82c7058206fc2898295036a00d406880e9005e13d42fb40e985820a942b8857706322a941f18c6709ea10843298b4b13ae0c1a068c0150382068c18c871101d200bc00784970cae109404d80d108ca0f544a88395038903a61528015023202942a5865704a901ee03d81c10b42128203dc73b032234b439d803500f603a41f18465082503a603d873b006a03a41fe845f082710945988423089624dc63743fd802a0c6401080350e1e2e3c14a82bb0966194c4eb81c50d920e1421885f6870b2304687885c838b2b344a7839715b903a603d873b006a17fc22f80e9084a108c598844b167a396203dc711006b01ec2348d2d037216840e28e91085a005418c83bf08ce0ff41c2841500690ff61fe865d0e410ff61fe84d70d810ff632e85650e250f8e0b3878880f711a469683e305820a9416381bf038210b400a83fd06c601ea1fec2c1058e)) (q (ReplayFast.packedGroup 6 0x54002829f0df21bbc39086cb00f2008c39340d780b6001c06b81b901d21bcc09bcb0f1076080c40e40e981d20d1c3758db50dcd03a667a8ed50dea36d437b40d7800a194c02d800700f2035c074883b17162102074c0e9024604dc5c58776826f347418484c90262233a091c633161d03a64368bd110cd035e002800700b6194c03c8ded064a03366e585ac80b7016c00a802f05b21d5c0038855113220441b3888280b7005402d87030eb22214440870d19f9016e00a857d0e1a166a019c123064d008e23985850b5a3a7417e84a50925001e003800500b618ba003c05b002a04dc0118419000d008e15080d7015205640668270800f00bc16c8137002a0a84002851b0e1607e427d805b0286001c02881a303d207944ea8f0b0046085c01987730bce03a42d4849f0ddd00ce48e80330e25008e6f683c51cc5001e01782d9026e016c00a82a1028603d439d82451ae239bc00380150542050c122805b026e1cec6b88e6f1cc5001e09e800706be008a09ec72102be040209bc02f000a016c00a82a10286155c2aa85fd0c160794028873b026d033e5a880a5019d04de637842280b7001402d813703720a0c11c805100ce01140f884b70962185a09bc0150542001402d85210e1604f464882710421016e002805b03720a0c02880bf847202fc2ac405b805e0b6400a813d0ca61c5c150805b0b2639442b984871a1a04dc21680a5019e01440d182170ca6001c20088f51195029605282110dc504de1508593027a001400a805b1ca215cc686812f098200bc16c87170ca60d8c0a182ed088e39ec2ad80cf0a0a15640288017197a11940f48217026e001c2ff8b690e3104de09b89b514c6067c4fb413d805e001428a84831ba63942002c1d1005e0b6400a81c50ca6001444b88ef109204f46ca4005802a00bc16c81c50ca606b400281c103a2075c0c48015035a00bc16c81c50ca6275c0e881e283af194c4eb81e3058d06b60eb802f05b2071432981e10e5a1df40be88ed03a204f4474847906521eb45b081ac83c300140e08051054200540e2802f05b207440f0804d0bc60bcc17d81e398f6088a0d0c7270f5206843ba41e1964e00120ebc015038a194c01782d9112a07444488479113220442c284ff054216b417d82f103f211da0e8ceb10009071620c8004835b06e415080150e1609cc11941a182fa0ca20c6c309026223320c4c87311323b54426417f8f4e3844445415b84f219241b88bd9119a13244644143954a1982085c48703410336648870a817b05f4397409380e6089202dc1d7120e1c2a02ac74f0df2359442a403388021c82003c0071189008e59f840b000f1d8c413887f0bae1c4a002c02f05b2001404d80150046194c29a82c1027a0a84019896f00ce07ac0f481e313862ab40288a79152e13e401f818d000e28e459680931c9e0da2019c015000a00bc16c802305820a84329813d0a6a026c0198af50dfa014450881b916a60334552811d147100ce329813d0a6a0e541bf83910b462bf4580834d18dd008e01782d9000a026c00a82ad00aa008c03381eb03d2078c0288319047200cc1aa804302860b2c5968ad514ea26c45538a9108960634003805b07d100ce18c800f14ea27c44d88aa715222b3c01c82210162063411f81ad0c1e178431480330661019665f8b2309e1008e1b18055005e0b6400280150136019405e82a11d82330455280230c5610b423682e11cc60332011c02318dd02f618c809b001e2b3c25983d480cb026c03282a1051e1c4404d839b04ae122420a83770b6a0b8431a80cc80cb0c640078951159e0e4456c4055805e0b6400280150572015401f8b2d013a028437e809b00ca07b40e840658e760dda02ac02f05720af416c8005002a01540f08b0700ca011477d808280cb2c1c04d8235001a1bf458380650f32170c1788787069d019639d802106ee02a40ec4055805e0af40f88055008a3bf202ac02f05b2001415e81f10572005403286fd01320864025846908ce0a3c207842d0632026c39d83bf1ae20ddc20a8a7514be0ff41dd8a9113622b6456f83c300aa02f40ab824d0bb9019637e804b00ca119c3cc406580ca02841a6837680cb32fc21082930152094418f8376809718ac38883db1d850016017800503c607a40f5806705b20054032804b00a2042c37f82308217005401782d9000a07ac0f481e300ca194c025805113ae0c6403382c5054a0c74742853b18ee062408c899502160cac4f88a290236297a025c015005e0b6400281eb03d2078c0328067007e0ae4596809f013a0284727853b0472012a08ac4d50a79012e0f682130ca6275c7288d610096056a032c067047205fc02882c50aee15c418e852b1d8a019c251831909ba003c032804b809604520bfc03f05722d6459683630142120c261873b0c2e2cf41c6415f911620e418188e282b70f8412f41598152125c6f4411586560f4c117410b80f60eb2068c2a1090606e42e88c9504160a043718528800b0d8c0ac810b002a034418c802f05b20014007811508d6085c31e41598216005401782d9000a0344007831906c60d3c3888115082a11a4170863d06260e5c1c78d84822b01ec2e68ace8217005401782d9000a034415c810b0dfa04542338319001e07143b9822f07a617fc2fb4115805e0b6400280d1002a0ae40858319001e) (q (ReplayFast.packedGroup 6 0x306c0b9854b02de009c152833506e612e428781ee804f000416181b5037e009a01fc005000200547208c0918d213ec29382fb1836027401f82bd04e22e9c05e80b7816e08da05ec015001e03d4073804d01d233c4006405b817a039a026cba9000100fe0028c69002a306c0b9816f000200fc0da81bf056e009e0798026807f00146348015183605cc17d80011812149c27d84511c82003c1628335084a0dcc25c842d0a2600fc74681710c360994192802e807f152c2fc849d001a02f431d40358a4e3b6c20e8e1f040e05fa017c877110638a444a402182be0a22006c79711162154783889480030034017800d00022cdc0da89e1037e03b41508cc50caa36b454a8c0880030034017800d000233141518306800300d402d804d001a00042c8860d004206fc01f817503e500060078e23009a085c1b1845118d2164405f8015183604340a4809d01020002026c591001a07046578b27093601342ba8348806b31a400a8c1b013a00340bd8034814b09f445540898262139a02ac4f709e214bc67c404b82021c82006c00d0372015402882a1041218bc27c804b000a1644228863f0f221cec1338e8f085615cc02c825680ab012c0068005002a18bc09d404b801a06e4025815b00a1012e006862f001e00340dc82d9000a012c15c80f5002a039c0108c9309d216440888c0908a206340ba810d09f636b402c810303e211bc13289d0809700340dc800505b2003c00a82c5011215d4649813d160e186c0f581f906c60154025400d801a0a8405280e3019f008406740e3802a003c16c8005001a0a8405282bd1812145c649809b01c5029600682a1000a01440da81c1032202945a98145027106460068051037e06d415080050b2200542748547031b15cc2c88c0918d211442758259034105161ff872281071e7444f80730ec500360028c69035a003c16c8015183605bc0b980a70b2211440868083001a016c1b182170292000415c80210e7618342458377007e36b4081842280030514763800082931d8c3b4876f0ee6389a006c083001e0b640028c69035a005460d809d1812098c17d84210322063407a82bd004203a40738149041e33c400684c7112106360c680bd0ef6067c46141ad800a31a400a8c1b02e611442c881c1093615cc0d0cb310e2a10aa044c28310a23a9c04482aa82eb07640ba8260833f03ec00080e900e617aa0c8c72b0e0e1c9c38984a70e4106363cb875710ee187c43f41498ede222c465814910c905c60b8888a81072fb42088baf0102020c0f8809f1cb905fe22b8316817305e405c85ec82e3232c3b7886505ca20e2086c10d02d216fa09dc63f18d211440538c3880ab15c414a845d0b7e0bec171805481c70b5c071888b112221dc0b5887e81c702f417d82f301c604e473d85c109f606840bf8e111a7e1e6c1b0879c817b33c405e832681cf1dec438872b01ce225a074c7970f261b2c39781490f41039e0a488d2817f04ec0b781710b7d02f605e86ca801f194c00284b5001e06e405f8d37057e0a8c399803f048d02fe0078653000a06e4074815b01ce145c14180be82b73c04022809881cf039c074873b03220ae407a800f002a194c00281b90b2a302463484510a5e0c5c04e836f016e08e411b826503d6123c081846f07da056c2a881898c4e1662081c40d078d03a600a800f0ca600140dc8051058a15c42ba8103001e06e416282a501ce001463484511792109421680e8827b0f8c27b84f300361862081c517012e3a9462d85ba801f003c073c1c10047324c329400f801e008c002400f827a0a84002800f166e194c0df89e10caa178c08182f301ce123c604413d800a194c25a8595027a050e1ec85a6827b00540028653096a0624322813d0286134c264818d0c85062668e85990abe15fc703849106c2205a0afca771dad056641b84cd1069050e32584d3099a221a09ec86103a9016e28b8591097616ea007c005001e008e06b8652801f005432985950046001402d851f0b36160400786eb0e8a03ec410405b89be194c2ca813d0c8e16442288c69083a043417d817300b63474193815b0252192209ec65309a616642bf858108a2302420e84fb101e38443c540e98b3615fc2c088350afe1604519883c801f16542b0800e8047001401180d78a2e3022011c005054200540118051036a06fc0038639085a16442288c0918d213a42a38b31152a096202dc42d0c62114460484230afe132423984fb06da12aa011c2a10caa008439d82bd01ea00142c88451181231a41e5841d152a0c54247850b03a601641fc800f085a236c0f8400f8b3a166c20385810825001e0ee8288800b001c00780051d6218ba003c015005e0b64003800f0382324c32989d7093611c40db8eb109420c6410a80490046016c3d6877d1cd222b403989a880b7194402d80d71aca1de4199877481af3594397405b900e10146ca40238ca61e5c448889511320ccc42a400f802a008c003802f05b2003a011c015000e00bc16c805b01ae008c0dc805501d23b543a48831104e10c467e40e99daa1bba011c0d700b6008c01782d90e5a35943be402381d2016c01782d901ae008c6b28748804703a402d802f05b2001c06b8005002a008c02a8d650ef2266c397402385b201e409e8d650e5e1dbc0118774827b35943a740e9805e0b6406b800700b6) (ReplayFast.packedGroup 6 0x24d4059822b0852103c5428a8b005617845cf816781de27a400b841502cd060e0568bf282ab10a40aa8467150d05561f680ad020e08aa057c15501de27a40578017038100b6077802d13d1004605684ef151603bc4f4801700220f7c52982530176055c521814108720604303827a82cf17bc50d412b95120e4c546410985760422094c1b9126904761c08a8681830304543406195060dec5444017802e2a1c030846b14a504660708a81015a3aba00bc0ad01c22a0400b8a1b020e24d408e80ef13d1005e0308a5302ce02b408c8b8f002e27a40948415151204ac59689348253018452981670232005c1f680ad165a08aa070c38f151901860308a1b023603844f4406180c224d407089e902522a240568107151a2a0420a837d1505041e021859f03ce3932070c061126a02b45ce406182f2018409681831512105407040ef80020412070c06102f2049c4f4818301c200040838d3881a70e4449a40cb86f22a1a056c0d3150e02b454480c187322a32056c0d3150e02840df8a8d073a0e3c49a8a81019603040648343081e29f44d28a5306ee10542068a8b0a92055c50d8053015a0904121823d14fe2a3c53d8c7305d603ba056c0d3150e0f2403480ad07e20edc2148a8481df090411e8a7f14f62ddc29380ee8383051c3028668837f034c5438a8307062a320dcc38b151906d61cf8a8c81a7034c50941b385de29ea0d7ccc90ff906b673c861083430e8c6fa419f8bea068c1928dc7188d0656105807508c206bc4f983e508962ca4308418d907e00043fc87751a361c9a0c4ccd909c5053e2c385831099013e000804e804b0f946b183ab0932009400d8f08809f053c028818d0312013c3264189829e01440c68710829f06240a7855d03ca16920c6c1e70ab9053e0a7848d042e06340ca875d114635ac44f4195829e123410b818903460c8c0ca41978e9203fc4134195832a354c6f5419599e62db44608515117d06360a787ed0faa1f8419183fb1bd5053e0c4846f02f206343f987390faa0c8c0a781bd0f090646458835b114506360c4832318e906260c484a109362ea4591856c831333bc1b18217020a0c8c4fc89f7073227d20bfc00103bd05ee67886c6826710e4099417782221e120bac1770a1505c65858598809711f4025809482df06f4011415f8b0a0b42076c0a1014e03b20adc6b90d8e072c36940eb832e03aa0a4ccfb0aad05166b88c6f0aa904f60ca820f19f63c3c5ea413b832a00040e3411f835200043dd4115923a271408a811f0252244a08ac9c5067a2402001c47d000504463ce80ff0e5d043609887ec821704c45e640f386be0d7443a40ed80ba1552066c295034603b205fc20b1d4614ac385405b874207e427b40518002194c01180d500a2016c07980bf019a38d467184d9116d033606b8103052e347c06688ba8207328c41040bf8f6a02fc06b80cd0fe903ce3b080f309b21db2079c0d71afe1dc202dc0f300b612d4080c3d90b31016e18d88bb00b61fd2079cd1d0e890146000802300a203543aa88790f9603fc028802301aa375a076c6af01d32dac2e84035889a00d2066c581060603345eb40d589ae03a400080d51a3a1d044ff80f90dc903a626b835d0989035668e87ae817b0c0c5ba407b88e606a42494051800201ec0118051017a02fc26c88b70eda338c41b40bf89b21fc205ec4d700a3000401180bf017a03b400080d500020c6c4ff833b00a228ca06ac1df06361664074858100ae38fc06a87310f6218b43d740ed9aba27fc3ed86d70866165a05ec0bd096a0c6c0768001067627fa076c001017a0c6c25a80e98dbe136c3f140bf80f6062205ec001017a16642b1857f0b02381c68f8746817b18dc2cc4045808a046203dc023051a01ec08b8ea7196214547758e6280f70a3405f80bd142a017c74c806707ea0fcc28a8521015601ec18581b2817b02fc074851d000202f203dc07b066d03a6146800101d202f618d80bc817f3bc405f8523051a31a42fd853681d315641fa83f30a6e174c2e040bf98123bc205ec023020a0cec05e836313ce27e405f81a906ba1f5a073c09d0c21038e1758462818b031411640d58f821f0c71087be81a3082c0d78a36819f07e41a040bf8d9a1e3c3cf84331c0102f641d86331c0102e67828d66816f11f427b85191d51028e72c83a880f706142b7405b81fe27fa02cc1251ada06c2028c0511a3a1ba2028c3ef1c850136186847d1bfa100c19b404b8416028a022c3ff0b2239546d6403f9926045a017c71907461c1a013c5b70b7212f200ac89f07462302007c30f0a6500360fc83a1189d001e04f827704b61842002cc63022d00060028e23001a0a84002800709f2000401f8e8d001a0a8424281b90216003c0688655040a163c00a8525181231a4092802709f60bec18a80ab0b8a15cc0768059008a00bc195807b022a012a017c65503f2012c0178e2b01aa28ec475402f809602e4017403f801a0a84000858f019e120c29385790cca105c20e4007800200341508005090a278402881b90a1e001c5a983ff154a009e2c78c0908a21aea006c0010b1600fc013800d198a00540008005054606e46048c69006a2f9c60d809d016d003601380f5000a000400780151c82302463484b509f60bec00681c10099003602d800c804f00fc69b8005000200547208c0918d2)))) (q (q (ReplayFast.packedGroup 6 0x1b434c8cb50d45038634b8a4d0d01036e000867c81a7163406940d980d601a464c814d01f600a2069c06b00de1ac464286ac819701bc03489b9134d031e08687c48143000441c8d1b0fe500ae05085910a7200ac29785b281831ed407f8744816f0dc47718ee6800711f42798003089606b2022c45106de15b4022842281430284296802a816b08f40c78ce4814f000416e405b86062f5c193826b00b501fe053807e815f039408440ad80861ff2054c5890711009e22b802681030e24078407f81520f7203bc581007f32e40d1803e80cf068c011403f807e1662032cee51925016e14b8d9516ce32e45ab83d702ae2e4a027c077192500e6113805b1ba100de0d4826904520ad40a38328805f1fb43b48d1b106100b6033878c805300a401680390dad00b601680150db500b60168cef0db900b60328029022e133401e86d8805300b436b80d50dba10dc01686d701aa1b7436f86d3006e1b6c1f7802900fd00b6016842d0da600dc36d802f009e331c36e8023000a068c0de835501021b1a027c6d1006e1b6c36f86cf060605ec36886df0d9e00dc36d8e8d1b3a1b62017c6d3006e1b6c36f804f0db2140405686d11c2200ba056c6df005a10b402786d90b06331c2cc86dc809f1b7c05686d105b6013a056ce8d0d8e00dc36d80ad0dbd00b6677802c815b09a45eb86ce81031ae40ad8549199d00de3698015010200dc36c40818dae035436e8437183101fe60c86d880cb3474367403980ca1b6401c8c090a3a1b6a032cb6d0da500be01786c6809f0c6c36e402f8db200bc72b803796da1b5a017c1df006e13f427083a30da900963c2879d02ee36e200accef015e00540128d4309320a3c23f8144804b019405a804f015a005401280b700020c8c237842d06aa01fc01787d51846227a03fc1df18462302017c3a3081622c2012c065000200542aa855d004a02d41918105015e00ba012c9cb1bc60092017ca09140a0e744844015809e02b405a807f00ca00bc00081050646020406080b7018e33f400a40c78fda064461188b0818302cc4e2812d154a278c21c89ce810302d40008323020a019403f802f015e02b4027890f08ce243408a80b3154a10e447f407f80ca36f405a8001015e01fc0828323121101fe0328dbd016a0004027807f020a0c8c4ef407f80ca000405a83ed00fe36f40408127024204b41c58105140e27ec20a89c881031ca43838719072e0ef203fc04f00ca36f40608a69015e25941fa80b500020d1404089bf00fe049c0828a08818302bc060804f00ca02d40178001016e031c0828910818f24c407a814105c22a9449240c180ca02d40178001015e02b402780c101ea049c1708a6b154a02dc52080f91de9030602780c101de2792060c065016a00bc000812d08ce041450640b78ef21da41d1875c805f00bc39440b580ca194a059c719086222c2057c4f50936128423f8f48815b02b422f855c815b113c229855a8123065c3dd404f88d2013c2328198809f11ac027855480ff1c1c75e86c280cb11f403f80911d9232ac2a98c930932079c20180650be102461a983f301d901fe23e8ce706a6348403f800119de11f427b8cab041a17ec02e855d0932303412a8091030a0b72048c08705ba0952043c30b066d01fe23e849908fa126c23e80b7184e04f203bc1491d51019e08f8838801f061c0c2800f024a02aa030c5291d450166191836480a706f402540438c261f7a01ec05918c500e660484fb1a5e1b4a01bc47508f21b5c74686d8805b1b7458786ce8057116461a40178afe053a008c017126a00445298a8d00562a1c1cf846d151100ae5468017073a24d200bc01702322a1a00bc01114a611b460680168023004401589a5008600440708a86802300b40438a8100c200dc54280ef13d200444d283b900ee17845cf803902ce2a0a008c01100722a0a008c02d002200dc5428061079e055c03780ad082a059c50d8b3900a617a405a8c2d126900e604380b2805b021c00bc12b150100460088a1b01de27a400b80db148605b4065826c802f004450d801714fa08ec0438a81005a2a3c1278a7f02e619640338a82805b00dc5428061079e03bc4f4801f02da290c0a08132802f02b4120824314fe305c5474011812200dc542808715020cfc07789e9007201840ab806f002e03643348c49005a24d405789a5007a004453e403d807a079c536818f00fe29ea008c037150a090411e824314fe29ec0088a8e805b2ce42ec802c810f031c50d80ef13d219a45cf86090182005c069808702a1034e03080c7143603bc4f480d9006e2a141e7815700de005c5c880b5181a24d2065c0ad047602ac1ef8a8f049e09240d98a7e818f303449a8a8d073e0e2c54484151505030607789e9028e031c4d2406180c22a240da8935019600ac06040cb80c22a240da89350196303454040cb82560186545840f15060184059ca8100cf0df45464061951602b42078a83020e04a2015c0ef13d2051c015403780c226940598a5301de27a40a380370055018601b8a8700c22a0403380d2806f119c01b40c180ce2692059c061150200dc2148a8308da032a030c155006d010e0c18a80806f10a45448a8300c22a0458e811c805700ac0608a8880572a1c056802b006e2a0c1bc8107150100de2078a8b02ce17cc2ef80371502010c622402b950e) (q (ReplayFast.packedGroup 6 0x77a01fc35b01f900f60d482ae806313ec280806c805f00c40178cef005100be022802f007a00fc03b880a807f011401f804d0e86328c40f404d808a00140048068807f00f400a804500ae00fa022c00500d2000401787c901aa1f9400a87eb0f660c0c6c08cf10fce3a343bf403199de000401880450fd900c60268001006233bc02280b317d222c2026ccef0ed2011602b8da8804f009c041403d805e00d406a882a805f00042c6802f003e01a46c6858d007a011446980d51191011601e804501aa013408b85d509a2231a026c01f063601a2022c0010b1a00be0178028807b00f4022858d10621da468d8028808b00f400f80690afa005401fc03f105d00f6000858d0fd61fb406a80150fc900d606a8051034600d40008cb90f9500d606a8035000a048a01ac5810b3200d465c81a300a100d632980d501e2000401a8bd704ca34843f7403597ae0c0c01a80d5000203c418186530b2a23640568483052e057c0e485cf017900e61b08494806b15145ba402b8602067a013c58308e615ec6ca8d1906060b4c1938bd701ba1424283811b00f100266ce8008800b0004013802b0ca600d40028599096a18da002c001002a1654056847d00a2068c00284cd007a0d543c187d100721cda01ac0d50ca601440d18001003e1e043e587350f9e072c13282691d4e010a015c0510ca6068c25a80d7006a00ac0b84035885e179402840278b22194c01a80971dda145c2dd8457004e109c04f850a806b05bc000801f0b2a194c01a8045019602dc3228ce30fed01160b780d5003e000432980350f6a2084060815913fd00ae26884d91179003e007802b065a31a2020c86503521f12015c02b008206dc16a804d03e90106020827f191a0c3c12a802b819200aa020c01f1af6063420f84dd00020c84022804d1a922a8c02a806303ea2ebc02089af038e04ec058818b153a34d430e40638346064c53b8a611a6a1e9c56187aa80ab2a8c0fb81ef14e62ebc53b89af00c62a72026c28b0055011620f8d7b0135007e053816f0b22029c0008023009a007c23e8055076a02e42148579089203ac675401f809a045c2c8801f08aa03340ce807f01522464022401f814e005431f8c690a62029c01180d30386007a069c451022e02a648c846e803f029c6048c690622007c01185310672077423d8a01188a1262026c591061a16f40668df7014e115c0ae80a901562d3c0c3804c819b16fc1f585bc8197035408040a7814e04d414885fa814f165406a81431812149c333408f84ea0a1422b8538811b05a472440858aea309a00cc61100322f9a041cd9516ce0f5c1818297064a0c9c65c8b570176055c042405b80b621f4677887f09b23474404405b802a21e402d887b00021f1c1b180f3020a04fc26589f880b733bc43f801510f2135c18d8e411101013e63482fb009e21fc00087e119e2016c461404f80021f8410c808d1186023c25a818d1c5e22e4041804e811f00043f08827052e31a417d8e3f0709023600087e100b7005406b8e41117223040c684cb1bcd0026004805a811700245bf408580122e4a03cc00911ed004e004801280e700242e3406f924e00a2036cedb031901ae186844d032901a667788d51c321c6c459406786aa357a014c6c3000200a43898ce30ddd013e0238058806711dc6658cc28023347c0668c4a80171f5439c80730f09002606980090336002402780ef00ce002c3488053196619ca005c0010cf6002407780d300ce0c845c584d31aaa1aa45748695006a19ca004c0d300121a4c005869117161aa4720868d1b6a1a52005c009002a1a4a004c0ef01a6019c19085950b02166403483031b2a13ec00484a3094a01ac7548b07014e0042004c06701a62c3c07784dd00160024047808b011a14343278b9f0c2a073c1678033022501ae06985810b322e2c2528e0301f101a606985810b3201a426886a880d3034c02780ef00d21adc000844d008619dc6ea80770d6501a607780d3009e0214720867901da375403b86b4809f034c033806900d61a242c085990d3a03bc036832505f601bc34c851716e2013c3548b8b0d2d01be069806900d61a242c085990d3a03bc26984cd0d2e1aa4746802080db03bc03380d304ca3a9c34c826909a619d472b869680d701b40338b090002293433d406980d201ac0368cb500cd01a606980670d120c6c6ca832100de01a45eb8545002a0392037c0d300ce1a2418d8d9509f603bc1908b8b09a61aa40728a3100f101a600080e080cf01a403380da80d303d4069806701aa1aca033c0d300ce000407a80690d0632e4349406981b2034c6928cb102de03ec0348117000a175458e8b2517621aa475a80ca80d3036469280d302de03ec658806f00d201b473f89ab043e26fa07dc02301a503e6000868081eb034c6c180d30b0203d4000867a81eb034c2bf86a90afa16042b080d900d601bc526868f0d2a1a240878447088903c62c084d10b31036e06980d901aa1a442c080db022e13442ea86a881b7166406940038416000a06cc0db0d16034c06c80770d410366069868b0b02036465686a281df194c06940d981a6005406a86a081a70004035806901a60364338867f19321a9a069c0d300d601a433680ef0cf90366000806b00d203c40a580d902fa198a078cca90cdd03be64c869e81db000434340e580d6) (ReplayFast.packedGroup 6 0x8da023c01d1972068c0058023008e041c1d18d3d0209011e14b83fb0285007600081210002033a006c00d0016001400e811b008a02946dc401d803a03c408381011af20044054401d80a6007402380ea80a703b46e280ca808f06940d581a309ba007408f84d51ae605ac0fe8359009a010c017829d00e618841008d91013603a4068401d8362107422683a1088e00bc0988c6b0135003607c8077001600146e2805a801700bc2c881450016011c006801d009d011e000847d0b22028c03b810f01f204240298047079a0302006c00b028a1644017800d003b019c00e80c980da03fc04d401d88fa0074025cdc10095019e23e82b1056a0a540d1801d012a019c04d400d8016000423e85910146011c00680f501de046c1e680c8801b000423e8591014600342df82fb19e202aa006c047005e11f4223845f087a0e8462781f9160a040407680cb022234146dd400b805e000400780ad01ca021402780630016111c1348225001a10f20a2c001005e0194007805701ca021402784be826331ac22081310099050e69981048283037418180e48103020465c8102827f0004072413d9926001209dc11f026f0d746b941359972034a099c45b0a7d013e1fd804f019504b660581028253350c08f41059752047a075cac3023d00fe09485ae805300042c68029018e00fc07d80eb01b500fe2c68029020a040c01f80d2822f3464059410d86be0012082c0c71a3103ae2188db6819f02b468c8078818f163400081148187020c07f8068817f33cc011408f81f600541ae800480b3003c0478049801603ec06d835b00b2045408280490186276a047c179011e005400280bf08de00bc21680db023223d205fc08f002a0014007800b01f60fb41ae83c0811f003c07d806300ae02b41f78ccf01f60d6c06d4085801e018c04780ad19e20bec64b80850105023e02f8083011e0214193408f801e0054002800b01f605e41ae80db07820fb423784a9005d003e02b800f01ca00bc00c80bf01c1003e017800301f6006407080570262036c2c88e0f03be10ec00180dd003203840078591011e059419b40bf82620c2406e408d889a02fa035c05f00d5022e197808c803303ec00c8023005e0e8c04580051b663024001408b80aa03ec001805f015a0064011803189fa344c017401980061134029811f00be02b400281191ae5000e00180ad006213ec00c8117000e01d200cc08b000602b400c80e501060384180803109f6015c06d802f018e0fec17380cf0885022e0708023005e036c1fd80570b9203ea042c30301b900c600180ad003203ac0724003800600142a080310046007c26a84ce8063022c041808501c200c40458085021900c601881f902590436070810d010504b656380dc81d703ac041410d9dba0372045c0830006001410c810d023e13542c184730a0207fc2568c7b1b0e1534125816301d6022a042c0fb0a82000c0028d2f09f63a8c00f4003802a02b4746812d010615040018023023e02145b9412d81f600bc06d83fb00ae0454063838682572c2406e41298b0a037208bc023002a001423a811703f200bc68880fa824f2d9c06e411780be001423a8083000e0bc414a80dd0b0a15ac01783fb01b503ae6ca80dc81cf346408140d98002020a06bc02b00d901ee07d807b020102ae065807f1c4a00a2043c0dd01c2018c6cf80e480bf035c2768023002a0014720805f023e132c68a405f80460004604802f09f6017c714808181f606a4080405f9c82047c265802f0b221144634848d000e02041d7811706c61202003c28300be001c288855c80bf0a0c00a800501ce07e410580231c66155a00cc02f002a0014143805f1d3206ec1f983f5022e0d8c12e80ab030a0cdc043841b02ea00645288515023e132c240402381b203ac0118ce302fd0156746811e800b001402a4031800a00c2020c0050081013e002804e80170014005406f800a01ba048c005012100a60028028818f0014063402d800a00b202cc00500b100960028024824b00140bb4123800a065a090c005035d047e002818c823b00147354111800a044208dc005199104660028ef2814b00140524117800a085a08ac0050645044e00289d6821f001478a410d800a1a12084c00510a9041e002889e8207001440d4101800a1e6a07dc0050fa903e6002887681eb001445540f3800a1a92078c0050eb903be002877a81db001439740eb800a1de2072c0050f99038600287c481bb00143dd40db800a1f8206cc00511810356002881081a7001441340cb800a1e72064c0050f5503060028796817b00143d640b9800a226205bc00510e502ce002884c8163001446240a9800a2162053c0050f2502860028870813f0014403409b800a217204bc0050d35020e00287fe80ff00143c64079800a212203bc0050ead01b6002874e80d300143be4063800a1e1202bc0050e7101460028748809b00143b14045800a230a021c0050d55008e0028844803f00143ff804501590016021801f000a17940114005885e010c002804d00a23734414404d803e0054026857d1b062092026c0770087001400080431ca600043de4043809a00046c68042803b15e41d38351003901563b780a10051013600a801f81aa007a01ac6410436396a00fc01f000200d43a281030f69007e06a851f194e007c09b404589fe))) (q (ReplayFast.packedGroup 6 0x3c06b8068801f000400680ff000a36e41aa809502190036005800f03460034000804d000a000c00880cb006e04f2007c1350001003600082ad0136005400580b0800304fc0008085088e002c04340058016001400080e5021e003c5a08108800b000c0068019001e004c0028001003d001606c8005060216c422380010109004e01180f1003613fc009401b9af202da009c0ff056a006c1808305012e347c6dd829d1d9a06242b3803b09c20cfc2e580130c02188c66b856319322d1c2d5401b8b5a158c68f40198162000c00c400d8006003405880198032026c000801580b6013416680da801b000c011800d09fe0054007809700da00040708d1f0192312c6dd829d0ad20a6c00d818900760d5c039854f0c4202d200dc4090562159c0e64019802200b200ac003001a005403b8d79027d00560118301034200ba006c023017201a400680b71e1a02f46bc8046801b02e400880bd04d2024c0fc80b319c633c45508082800b000407040038042000402f800301b6001406580070036026a002c0030002036c00a8005001a00f2001c0210002017c00c808300060384180805f01060164223803e8007017c001802c8033003402f80270042009416f800d0a8203f401880ff003200aa018cd5f005d00ae14c8c2f0c820b2472d80bb02a608f4137893b0301009600a8005001a000402f8dbb055e01b40d480070049009e6dd806880430054002800101ca0084084805f017200340898c4703f2009c24a8161017d009e00a8005034606a46e480c08043017c007c00700590036000800f01ca017c01080c1000e003408440218002003c072821900b601dc6bc802d0211006e02f802b0161006602f806900da006414c8034801f006c007800100be02c402680db059a00b404d400f8002017c003800f003602c404d82cd0099006e00a810c803317d406482b4801b043c5a0400b80be002c63482fb005e00040568019021603ba005c00d0016008c017801b000a00cc00080fb0042006200dc0190002006c07d8021814a2d0200dc02300620152006c00b001a0064010801b16820004092401b804200bc011801903f60ba473682fb00362c5c27280f301f20e9417f8c9d0652069c52d40218002039400c82df023a04aa006c00b0019006e27d84fd009e16f2006c0190002008c017800d03f6006c07d808900ad0036063801900022d04031400b80160004007800b0042086402f800c80430004005800f0037006c00c400b8052002a00dc0c71681002e00d80190002017c07280210016001200dc01b00ca006200dc001000a12d408f84d5026e01ea005c05f0015006600c802d0002009c07040198032006c054802300be028401783a31a7a047c7468e3d0009006e71f801b005d00ce1d18e3c8037008c01983a3181213ec5c38d13003500ce02f80f50086040a00cc21900be0004019801900d60032019c0a900020384017859101360fec06480671bd60012013c09f00da338c04d401b80aa0012003c007005d005e0878d1901a9001e0008007025e00cc00280170046006400d8475022e2f0c58a812c800f00440198005000e28bc00c82f3052a0ac400dc091021e009c04740178022001c1058017013a0a0c308401780ea012c02e40118022082c00d84971c9e00e400b811f011a120c03084f7066a0d2c1d540398036393c008820b0c22012400d849705f600441058001018a00642ba84f309f600e42d680450161012600d80110416026417c808b1c921b8c0b981e703ca02bc037401b8022082c230807505e20f94024807508c20f94025807d00360eaa025c20b05e20aa417a809d0271012604c82f903b62ca42ba820b09ee10a432d40118046000400840478002000a019c015008d00460088032808f00040088019008e012c06f40478066008a022c0ff022d00ce022805b0162385c0694011801e00e407f8d19056201e406a80330022008a01cc05101dd00b60248015000a017c02382ad0072014c038809101a600b41b0836b056501c6156829700e2009c05e808f1a5501c615680c1021e34aa029c2ad010100e60248047055a031c0388015015600140d480530ace0a5c01c80d280a700140d480c7056501260248079008e046c68c4049808e0124051805300fe02f400480c080a7028c029405180d201440048076814701242a08c6905f6010c03f8cf101a9012671f804900a7028c02380c300a6008a061c2b5034606a409e40a5820e03fc07840a3808e0ab408a408f818602c2029c04700a600ce2b382950ac600ca029c2b1008d00ce14b80330165012603f804702223462023c00100a601240bc80470b22384c1868d7d019a04ca023c053005e011c2238058808f031c06d80471abd014e072808508a2014a043c1270105014e06e80830b0a014a038c0e701f5014e04180e5028238b4042402181f602b409d82df064200840438022809f163c08f404781060d5408c808f000a02b46c3812880870004017804300ae03ec072800f010a018c027844704d210fc6ad8b1b012604bc070802303f20bd407182f6808700bc02180470009010e14b804300a6347c078405380860d840178cb90352003401183a31c420ef42a18b8680870a5c0178001009a016c0218107006e32e4158800d024a068c0d580f700463b5423a83a31a220a9c0fc835900e2) (q (ReplayFast.packedGroup 1 0x1e00280010012048c15a40058016003400080050346001c01681a3055a003c6bc8dbb014e0d5404a8040801f01a403685db01d9001e0058001000e) (ReplayFast.packedGroup 0 0xcef0052000c00e8001055a005c002800b001a00040038c4b00d1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21754 : (runProg 6 (evenMask 217) (s21754,get4 s21754 0) p21754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h64 h69 h76 h84 h91 h94 h100 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s21754 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5421 u91 91) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z7155,Z1046,Z1046⟩,Z2145,Z3446⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),(R Z5616 u106 106),(R (R (R Z297 u69 69) u78 78) u102 102),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨(R u84 Z1220 84),(R Z7589 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 Z2542 121),Z4291⟩,⟨⟨Z462,Z6733,Z462,Z462⟩,⟨Z1557,(R Z7848 u116 116),Z1557,Z1557⟩,Z2830,(R Z4836 u76 76)⟩,⟨⟨(R Z780 u48 48),Z6892,(R Z780 u48 48),(R Z780 u48 48)⟩,(R u36 Z1823 36),(R u57 Z3022 57),Z5202⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5467 u91 91) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z7248 u28 28),Z1088,Z1088⟩,(R u107 Z2236 107),Z3521⟩,⟨⟨(R u71 Z322 71),(R (R Z5716 u102 102) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),Z7668,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4447⟩,⟨⟨Z551,Z6764,Z551,Z551⟩,Z1606,Z2858,(R Z4892 u76 76)⟩,⟨⟨Z859,Z6942,Z859,Z859⟩,Z1871,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5290 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5502 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R Z7305 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3696⟩,⟨⟨(R u71 Z361 71),(R Z5784 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z7752 u28 28) u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R Z2662 u116 116),(R (R Z4748 u76 76) u78 78)⟩,⟨⟨Z653,(R Z6841 u28 28),Z653,Z653⟩,(R u1 Z1672 1),Z2878,(R (R (R Z4955 u78 78) u91 91) u102 102)⟩,⟨⟨(R u84 Z905 84),(R Z7029 u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z3261 u125 125) u128 128),(R Z5330 u106 106)⟩⟩,⟨⟨⟨Z141,Z5572,Z141,Z141⟩,⟨(R u71 Z1174 71),Z7461,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u112 Z2485 112),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u65 Z415 65),Z5860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z7796 u116 116),Z1461,Z1461⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4799 u76 76) u91 91)⟩,⟨⟨(R u7 Z723 7),Z6866,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1729,(R u57 Z2940 57),(R (R Z5015 u78 78) u106 106)⟩,⟨⟨(R u84 Z1001 84),Z7078,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2016 71),Z3375,(R Z5380 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5433 u91 91) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1054,(R Z7161 u116 116),Z1054,Z1054⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3471⟩,⟨⟨(R u7 Z306 7),Z5640,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1224,(R Z7593 u28 28),Z1224,Z1224⟩,(R u121 Z2550 121),(R Z4315 u91 91)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z6742,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1579,Z2843,(R (R (R Z4860 u76 76) u106 106) u109 109)⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z6896,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,(R u36 Z1827 36),(R u121 Z3045 121),(R Z5209 u91 91)⟩⟩,⟨⟨⟨Z35,(R (R Z5472 u91 91) u106 106),Z35,Z35⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z7263 u116 116),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u107 Z2240 107),Z3547⟩,⟨⟨(R u71 Z332 71),(R Z5741 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z7710 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2632,(R Z4571 u106 106)⟩,⟨⟨Z559,Z6784,Z559,Z559⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2863,(R Z4899 u76 76)⟩,⟨⟨Z882,Z6973,Z882,Z882⟩,Z1897,Z3231,Z5305⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5506 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R Z7368 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2423 u43 43) u48 48),Z3757⟩,⟨⟨(R u71 Z365 71),(R Z5825 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1352,Z7769,Z1352,Z1352⟩,Z2668,(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6848,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R u65 Z1695 65),Z2897,(R (R Z4964 u78 78) u91 91)⟩,⟨⟨Z917,Z7047,Z917,Z917⟩,(R u7 Z1986 7),Z3322,(R Z5344 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5578,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R Z7477 u116 116),Z1197,Z1197⟩,(R u112 (R u110 Z2493 110) 112),(R Z4030 u76 76)⟩,⟨⟨(R u65 Z424 65),Z5868,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7803,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2757,(R (R (R Z4805 u76 76) u91 91) u109 109)⟩,⟨⟨(R u71 Z739 71),(R Z6876 u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1762 u100 100) u106 106),(R u57 Z2947 57),(R (R Z5034 u78 78) u109 109)⟩,⟨⟨(R u84 Z1010 84),(R Z7097 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2022 71),Z3386,(R Z5393 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5441 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1072 u69 69),(R Z7172 u116 116),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u107 Z2222 107),Z3498⟩,⟨⟨(R u7 Z312 7),Z5645,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1228,(R Z7603 u116 116),Z1228,Z1228⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4347 u91 91)⟩,⟨⟨Z514,(R Z6746 u116 116),Z514,Z514⟩,Z1589,Z2850,(R (R Z4865 u76 76) u106 106)⟩,⟨⟨(R u1 Z823 1),Z6900,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z1831 36),(R u121 (R u107 Z3056 107) 121),Z5222⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5486 u91 91) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1123 u94 94),Z7275,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u36 Z2257 36),Z3610⟩,⟨⟨(R u7 Z337 7),(R (R Z5766 u106 106) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7735 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2652,(R Z4643 u109 109)⟩,⟨⟨Z609,(R Z6791 u116 116),Z609,Z609⟩,Z1649,Z2868,(R (R Z4937 u78 78) u91 91)⟩,⟨⟨(R Z888 u20 20),(R Z7007 u116 116),(R Z888 u20 20),(R Z888 u20 20)⟩,(R (R (R Z1922 u69 69) u102 102) u109 109),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z5317 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5515,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),Z7407,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u112 (R u107 Z2433 107) 112),Z3822⟩,⟨⟨(R u71 Z369 71),(R Z5833 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1363 u28 28) u155 155),Z7775,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u36 Z2674 36),(R Z4786 u76 76)⟩,⟨⟨Z705,(R Z6854 u116 116),Z705,Z705⟩,(R u65 Z1703 65),(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4978 u78 78)⟩,⟨⟨(R Z942 u20 20),Z7059,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u7 Z1993 7),Z3328,(R Z5368 u102 102)⟩⟩,⟨⟨⟨Z247,Z5584,Z247,Z247⟩,⟨(R Z1207 u20 20),(R Z7520 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2507,(R (R Z4091 u78 78) u109 109)⟩,⟨⟨(R u65 Z431 65),Z6713,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7813 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4812 u76 76) u91 91)⟩,⟨⟨(R u71 Z746 71),Z6884,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u107 Z1802 107),(R u121 Z2957 121),(R Z5046 u78 78)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z7143 u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z2054 u48 48),Z3422,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5461 u91 91) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z7211,Z1076,Z1076⟩,(R u107 Z2232 107),Z3505⟩,⟨⟨(R u7 Z317 7),Z5652,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),Z7636,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4411⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z6757,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R Z1601 u91 91),Z2854,(R (R Z4881 u76 76) u109 109)⟩,⟨⟨(R u65 Z847 65),Z6925,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u36 Z1835 36),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5246⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5497 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z7292 u116 116),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2310,Z3647⟩,⟨⟨(R u7 Z341 7),(R Z5777 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1317,(R Z7741 u28 28),Z1317,Z1317⟩,Z2658,(R (R Z4735 u76 76) u78 78)⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u109 109),Z6832,(R (R (R Z647 u69 69) u78 78) u109 109),(R (R (R Z647 u69 69) u78 78) u109 109)⟩,(R (R Z1658 u94 94) u128 128),Z2874,(R Z4950 u78 78)⟩,⟨⟨(R u84 Z901 84),Z7016,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1931,Z3257,(R Z5324 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5540 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R Z7444 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2444 107),Z3854⟩,⟨⟨(R u1 Z389 1),Z5854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1435 84),(R Z7789 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u36 Z2683 36),(R Z4794 u76 76)⟩,⟨⟨(R u7 Z716 7),Z6859,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1718,(R (R Z2927 u116 116) u118 118),(R Z4990 u78 78)⟩,⟨⟨(R Z969 u91 91),Z7073,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u71 Z2007 71),Z3355,(R (R Z5374 u106 106) u109 109)⟩⟩,⟨⟨⟨Z270,(R Z5611 u106 106),Z270,Z270⟩,⟨(R u84 Z1213 84),(R Z7566 u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u57 Z2518 57),Z4251⟩,⟨⟨Z452,Z6727,Z452,Z452⟩,⟨(R Z1499 u125 125),(R Z7825 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2771 u125 125),(R Z4824 u76 76)⟩,⟨⟨Z758,Z6888,Z758,Z758⟩,(R u36 Z1819 36),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5052 u78 78)⟩,⟨⟨Z1023,(R Z7150 u116 116),Z1023,Z1023⟩,Z2083,Z3428,Z5410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5425 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1049,(R Z7156 u116 116),Z1049,Z1049⟩,Z2151,Z3449⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R Z5630 u109 109),(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨(R u84 Z1221 84),(R Z7590 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 Z2544 121),Z4303⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R Z6738 u28 28),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1560,(R Z7851 u116 116),Z1560,Z1560⟩,Z2832,(R Z4837 u76 76)⟩,⟨⟨(R Z783 u48 48),Z6893,(R Z783 u48 48),(R Z783 u48 48)⟩,(R u36 Z1824 36),(R u57 Z3029 57),Z5203⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5468 u91 91) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7249 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u107 Z2237 107),Z3524⟩,⟨⟨(R u71 Z327 71),(R (R Z5730 u102 102) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),(R (R Z7695 u28 28) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2613,Z4459⟩,⟨⟨Z553,Z6772,Z553,Z553⟩,Z1614,Z2859,(R Z4893 u76 76)⟩,⟨⟨Z864,(R Z6957 u116 116),Z864,Z864⟩,Z1879,(R (R Z3120 u122 122) u128 128),Z5298⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5503 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R Z7322 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3752⟩,⟨⟨(R u71 Z362 71),(R Z5786 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1338 u122 122),(R (R Z7757 u28 28) u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2663 u116 116),(R (R Z4749 u76 76) u78 78)⟩,⟨⟨Z654,(R Z6843 u28 28),Z654,Z654⟩,(R u65 Z1689 65),Z2884,(R (R (R Z4958 u78 78) u91 91) u109 109)⟩,⟨⟨(R u84 Z906 84),(R Z7036 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1977,(R Z3263 u125 125),Z5334⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5574,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1175 71),Z7464,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u112 Z2487 112),(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R u65 Z418 65),Z5862,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7798,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4800 u76 76) u91 91)⟩,⟨⟨(R u7 Z725 7),(R Z6867 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z1759 u100 100) u102 102) u106 106),(R u57 Z2941 57),(R (R Z5019 u78 78) u106 106)⟩,⟨⟨(R u84 Z1004 84),Z7079,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u71 Z2018 71),Z3382,(R Z5381 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5435 u91 91) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1058,(R Z7165 u116 116),Z1058,Z1058⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3472⟩,⟨⟨(R u7 Z308 7),Z5641,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1225 84),(R Z7594 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2556,(R Z4319 u91 91)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),Z6743,(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,Z1582,Z2847,(R (R Z4862 u76 76) u106 106)⟩,⟨⟨Z811,Z6897,Z811,Z811⟩,(R u36 Z1828 36),(R u121 Z3046 121),(R Z5217 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5482 u91 91) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z7265,Z1103,Z1103⟩,(R u107 Z2241 107),Z3548⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5750 u102 102),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1282 u91 91),Z7713,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R Z2634 u179 179),(R Z4581 u106 106)⟩,⟨⟨Z561,Z6785,Z561,Z561⟩,Z1637,Z2864,(R Z4901 u76 76)⟩,⟨⟨Z884,(R Z6980 u116 116),Z884,Z884⟩,(R (R (R Z1919 u69 69) u102 102) u109 109),(R (R (R Z3232 u61 61) u64 64) u191 191),Z5310⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5507 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R Z7375 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2426 u43 43) u48 48),Z3800⟩,⟨⟨(R u71 Z366 71),(R Z5826 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,Z7771,Z1358,Z1358⟩,(R u36 Z2669 36),(R Z4782 u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6849,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R u65 Z1698 65),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z4965 u78 78) u91 91)⟩,⟨⟨Z935,Z7049,Z935,Z935⟩,(R u7 Z1987 7),Z3323,Z5346⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5579,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1202,(R Z7486 u116 116),Z1202,Z1202⟩,(R u112 (R u110 Z2495 110) 112),(R Z4042 u76 76)⟩,⟨⟨(R u65 Z427 65),Z5869,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,(R Z7806 u116 116),Z1484,Z1484⟩,Z2758,(R (R Z4807 u76 76) u91 91)⟩,⟨⟨(R u71 Z740 71),(R Z6879 u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5042 u78 78)⟩,⟨⟨(R u84 Z1013 84),(R Z7128 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u71 Z2023 71),Z3388,(R Z5394 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5454 u91 91) u102 102) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1073 u69 69),(R Z7192 u28 28),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u107 Z2223 107),Z3500⟩,⟨⟨(R u7 Z314 7),Z5646,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1232,(R Z7610 u116 116),Z1232,Z1232⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4359 u91 91)⟩,⟨⟨(R Z515 u43 43),Z6749,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1594,Z2851,(R (R Z4866 u76 76) u106 106)⟩,⟨⟨(R u65 Z840 65),Z6913,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u36 Z1832 36),(R u121 (R u107 Z3058 107) 121),Z5233⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5487 u91 91) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z7276 u116 116),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2258,Z3613⟩,⟨⟨(R u7 Z338 7),(R (R Z5767 u106 106) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7736 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2655,Z4683⟩,⟨⟨Z621,Z6802,Z621,Z621⟩,(R (R Z1654 u94 94) u128 128),Z2869,(R (R Z4944 u78 78) u109 109)⟩,⟨⟨(R u84 Z891 84),Z7011,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z1923 u69 69) u109 109),Z3254,(R (R Z5319 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5516,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R Z7413 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u112 (R u107 Z2434 107) 112),Z3823⟩,⟨⟨(R u71 Z370 71),(R Z5835 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1364 u28 28) u155 155),Z7777,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2677,(R (R Z4788 u76 76) u102 102)⟩,⟨⟨(R u7 Z707 7),Z6855,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1704 65),Z2914,(R (R Z4981 u78 78) u106 106)⟩,⟨⟨Z943,Z7060,Z943,Z943⟩,(R u7 Z1995 7),Z3351,(R Z5369 u102 102)⟩⟩,⟨⟨⟨Z267,Z5586,Z267,Z267⟩,⟨(R u84 Z1209 84),(R (R Z7529 u28 28) u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u57 Z2509 57),(R Z4195 u91 91)⟩,⟨⟨Z436,Z6715,Z436,Z436⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7815 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2767 u118 118) u125 125),(R Z4813 u76 76)⟩,⟨⟨(R u71 Z748 71),Z6885,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u107 Z1805 107),(R u121 Z2961 121),(R Z5048 u78 78)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z7145,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u112 Z2064 112),Z3424,Z5406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5462 u91 91) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z7217 u28 28),Z1077,Z1077⟩,(R u107 Z2233 107),Z3506⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5709 u102 102) u106 106) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1244 57),(R Z7641 u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4413⟩,⟨⟨Z547,Z6759,Z547,Z547⟩,(R Z1602 u91 91),Z2855,(R (R Z4882 u76 76) u109 109)⟩,⟨⟨(R u65 Z849 65),Z6937,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u36 Z1836 36),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5266 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5498 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,Z7298,Z1129,Z1129⟩,Z2313,Z3649⟩,⟨⟨(R u7 Z342 7),(R Z5778 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1322,(R Z7743 u28 28),Z1322,Z1322⟩,Z2659,(R (R Z4738 u76 76) u78 78)⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u109 109),Z6835,(R (R (R Z649 u69 69) u78 78) u109 109),(R (R (R Z649 u69 69) u78 78) u109 109)⟩,Z1659,Z2875,(R Z4951 u78 78)⟩,⟨⟨(R u84 Z902 84),Z7017,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1937,(R (R Z3258 u125 125) u128 128),(R Z5325 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5545 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R Z7445 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2446 107),Z3866⟩,⟨⟨(R u1 Z392 1),Z5855,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1438 84),Z7790,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2688 u20 20),(R Z4796 u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z6861 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u36 Z1723 36),(R (R Z2928 u118 118) u128 128),(R (R (R Z5002 u78 78) u102 102) u106 106)⟩,⟨⟨(R u84 Z997 84),Z7074,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2010 71),Z3357,(R Z5376 u106 106)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R Z5612 u106 106),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u84 Z1215 84),(R Z7568 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u121 Z2535 121),(R Z4255 u91 91)⟩,⟨⟨Z453,(R Z6729 u116 116),Z453,Z453⟩,⟨Z1553,(R Z7828 u116 116),Z1553,Z1553⟩,Z2825,(R Z4825 u76 76)⟩,⟨⟨Z769,Z6889,Z769,Z769⟩,(R u36 Z1820 36),Z3018,(R Z5054 u78 78)⟩,⟨⟨Z1032,Z7152,Z1032,Z1032⟩,(R u57 Z2089 57),Z3441,Z5413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5426 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1051,Z7158,Z1051,Z1051⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3469⟩,⟨⟨(R u7 Z304 7),(R Z5631 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R Z7591 u28 28),Z1222,Z1222⟩,(R u121 Z2547 121),Z4305⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),Z6740,(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,Z1562,Z2836,(R (R (R Z4849 u76 76) u102 102) u106 106)⟩,⟨⟨(R u112 Z794 112),Z6894,(R u112 Z794 112),(R u112 Z794 112)⟩,(R u36 Z1825 36),(R u57 Z3031 57),Z5206⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5470 u91 91) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z7253 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u107 Z2238 107),Z3545⟩,⟨⟨(R u71 Z330 71),(R Z5738 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1271 121),Z7698,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2620,(R Z4545 u102 102)⟩,⟨⟨Z555,(R Z6777 u116 116),Z555,Z555⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2860,(R Z4895 u76 76)⟩,⟨⟨Z873,(R Z6961 u28 28),Z873,Z873⟩,Z1885,(R (R (R Z3123 u116 116) u122 122) u128 128),Z5300⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5504 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z7351 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2321 u61 61) u173 173),Z3754⟩,⟨⟨(R u71 Z363 71),(R Z5788 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z7761 u28 28) u116 116),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R Z2664 u116 116),(R (R Z4750 u76 76) u78 78)⟩,⟨⟨Z657,(R Z6844 u28 28),Z657,Z657⟩,(R u65 Z1692 65),Z2885,(R (R Z4960 u78 78) u91 91)⟩,⟨⟨Z908,Z7038,Z908,Z908⟩,(R u7 Z1981 7),Z3319,Z5338⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5575,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1182,(R Z7466 u116 116),Z1182,Z1182⟩,(R u112 Z2489 112),(R (R Z4018 u76 76) u109 109)⟩,⟨⟨(R u65 Z421 65),Z5864,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7799,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z4802 u76 76) u91 91) u102 102)⟩,⟨⟨(R u71 Z733 71),(R Z6872 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),(R u57 Z2945 57),(R (R Z5020 u78 78) u106 106)⟩,⟨⟨(R u84 Z1007 84),(R Z7080 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u71 Z2019 71),Z3384,(R Z5391 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5437 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1064,(R Z7168 u116 116),Z1064,Z1064⟩,(R u107 Z2217 107),Z3489⟩,⟨⟨(R u7 Z309 7),Z5642,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1226 84),(R (R Z7595 u28 28) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2560,(R (R Z4331 u91 91) u106 106)⟩,⟨⟨Z493,Z6744,Z493,Z493⟩,Z1583,Z2848,(R (R Z4863 u76 76) u106 106)⟩,⟨⟨(R u1 Z814 1),Z6898,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u36 Z1829 36),(R u121 (R u107 Z3047 107) 121),(R Z5220 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5483 u91 91) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R Z7270 u116 116),Z1105,Z1105⟩,Z2242,Z3550⟩,⟨⟨Z334,(R Z5752 u102 102),Z334,Z334⟩,⟨Z1288,(R Z7732 u116 116),Z1288,Z1288⟩,(R Z2635 u179 179),(R Z4583 u106 106)⟩,⟨⟨Z564,Z6786,Z564,Z564⟩,Z1638,Z2865,(R Z4903 u76 76)⟩,⟨⟨(R Z885 u20 20),(R Z6990 u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z1920 u69 69) u102 102),(R (R (R Z3233 u61 61) u64 64) u191 191),Z5312⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5508 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z7378,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2427 u43 43),Z3818⟩,⟨⟨(R u71 Z367 71),(R Z5829 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1359,Z7772,Z1359,Z1359⟩,Z2671,(R Z4783 u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6851,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u65 Z1700 65),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4966 u78 78)⟩,⟨⟨(R Z938 u20 20),(R Z7051 u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1990 7),Z3325,Z5350⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5580,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u20 20),(R Z7491 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u112 Z2498 112),(R Z4071 u78 78)⟩,⟨⟨(R u65 Z428 65),Z5871,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,Z7808,Z1485,Z1485⟩,Z2761,(R (R Z4810 u76 76) u91 91)⟩,⟨⟨(R u71 Z742 71),(R Z6881 u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1765,(R u121 Z2955 121),(R Z5044 u78 78)⟩,⟨⟨(R u84 Z1017 84),(R Z7133 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2030,Z3390,(R Z5395 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5458 u91 91) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u69 69),Z7198,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u107 Z2224 107),Z3501⟩,⟨⟨(R u7 Z315 7),Z5648,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z7613,Z1235,Z1235⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4367 u91 91)⟩,⟨⟨(R Z518 u43 43),Z6753,(R Z518 u43 43),(R Z518 u43 43)⟩,Z1595,Z2852,(R (R Z4867 u76 76) u106 106)⟩,⟨⟨(R u65 Z843 65),Z6923,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u36 Z1833 36),Z3071,Z5234⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5494 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z7285 u116 116),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u36 Z2262 36),Z3644⟩,⟨⟨(R u7 Z339 7),(R Z5774 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7738 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2656,Z4691⟩,⟨⟨Z625,(R Z6808 u28 28),Z625,Z625⟩,(R (R Z1655 u94 94) u128 128),Z2872,(R Z4946 u78 78)⟩,⟨⟨(R u84 Z892 84),Z7012,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1925,Z3255,(R Z5321 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5519,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),Z7440,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u112 Z2435 112),Z3824⟩,⟨⟨Z386,(R Z5837 u109 109),Z386,Z386⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z7780 u116 116),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,(R u36 Z2678 36),(R (R Z4791 u76 76) u109 109)⟩,⟨⟨(R u7 Z710 7),Z6856,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1712,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4985 u78 78)⟩,⟨⟨(R u84 Z947 84),Z7061,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1996 7),Z3352,(R Z5371 u102 102)⟩⟩,⟨⟨⟨Z268,(R (R Z5598 u102 102) u106 106),Z268,Z268⟩,⟨Z1210,(R Z7537 u116 116),Z1210,Z1210⟩,(R u57 Z2512 57),Z4199⟩,⟨⟨Z440,Z6716,Z440,Z440⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7817 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4816 u76 76) u106 106)⟩,⟨⟨(R u71 Z749 71),Z6886,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u107 Z1808 107),(R u121 Z2962 121),(R Z5049 u78 78)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z7147,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u112 Z2076 112),Z3425,Z5407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5463 u91 91) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R Z7225 u116 116),Z1079,Z1079⟩,(R u107 Z2234 107),Z3517⟩,⟨⟨(R u71 Z320 71),(R (R Z5714 u102 102) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R (R Z7650 u28 28) u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2610 u116 116) u122 122),Z4419⟩,⟨⟨Z548,Z6760,Z548,Z548⟩,(R Z1604 u91 91),Z2856,(R Z4889 u76 76)⟩,⟨⟨(R u65 Z854 65),Z6938,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u36 Z1837 36),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5500 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z7299,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3651⟩,⟨⟨(R u7 Z343 7),(R Z5780 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1328,(R (R Z7746 u28 28) u116 116),Z1328,Z1328⟩,(R Z2660 u116 116),(R (R (R Z4741 u76 76) u78 78) u106 106)⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u109 109),(R Z6839 u28 28),(R (R (R Z650 u69 69) u78 78) u109 109),(R (R (R Z650 u69 69) u78 78) u109 109)⟩,(R u1 Z1663 1),Z2876,(R (R Z4952 u78 78) u91 91)⟩,⟨⟨(R u84 Z903 84),(R Z7020 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z3259 u125 125) u128 128),(R Z5326 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5549 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),Z7453,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u112 (R u110 Z2481 110) 112),Z3868⟩,⟨⟨(R u1 Z396 1),Z5857,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z7792 u116 116),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,Z2719,(R Z4797 u76 76)⟩,⟨⟨(R u7 Z720 7),Z6864,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u36 Z1724 36),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z5010 u78 78) u102 102)⟩,⟨⟨(R u84 Z998 84),Z7075,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2012 71),Z3372,(R Z5378 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),(R Z5614 u106 106),(R (R (R Z295 u69 69) u78 78) u102 102),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨Z1217,(R Z7578 u28 28),Z1217,Z1217⟩,(R u121 Z2538 121),Z4263⟩,⟨⟨Z456,Z6731,Z456,Z456⟩,⟨Z1554,(R Z7832 u116 116),Z1554,Z1554⟩,Z2826,(R (R Z4828 u76 76) u106 106)⟩,⟨⟨Z770,Z6890,Z770,Z770⟩,(R u36 Z1821 36),(R u57 Z3019 57),(R Z5056 u78 78)⟩,⟨⟨Z1038,Z7153,Z1038,Z1038⟩,(R u121 (R u107 Z2123 107) 121),Z3443,Z5415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5429 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1053,Z7159,Z1053,Z1053⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3470⟩,⟨⟨(R u7 Z305 7),Z5638,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1223,(R Z7592 u28 28),Z1223,Z1223⟩,(R u121 Z2548 121),Z4311⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z6741,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,Z1566,Z2842,(R (R Z4857 u76 76) u102 102)⟩,⟨⟨(R u112 Z804 112),Z6895,(R u112 Z804 112),(R u112 Z804 112)⟩,(R u36 Z1826 36),(R u57 Z3033 57),(R Z5208 u91 91)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5471 u91 91) u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z7257,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u107 Z2239 107),Z3546⟩,⟨⟨(R u71 Z331 71),(R Z5740 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z7703 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2623,(R (R Z4559 u106 106) u109 109)⟩,⟨⟨Z557,(R Z6783 u28 28),Z557,Z557⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2862,(R Z4896 u76 76)⟩,⟨⟨Z881,Z6965,Z881,Z881⟩,Z1894,Z3211,Z5301⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5505 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z7353 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2401,Z3756⟩,⟨⟨(R u71 Z364 71),(R Z5823 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z7768 u28 28) u116 116),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2667,(R Z4768 u76 76)⟩,⟨⟨Z663,(R (R Z6846 u28 28) u116 116),Z663,Z663⟩,(R u65 Z1694 65),Z2888,(R (R Z4961 u78 78) u91 91)⟩,⟨⟨Z915,(R Z7043 u28 28),Z915,Z915⟩,(R u7 Z1984 7),Z3321,(R Z5342 u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5576,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1191,(R Z7472 u116 116),Z1191,Z1191⟩,(R u112 (R u110 Z2491 110) 112),(R Z4026 u76 76)⟩,⟨⟨(R u65 Z422 65),Z5866,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7801 u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z4803 u76 76) u91 91) u106 106)⟩,⟨⟨(R u71 Z736 71),Z6874,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1761 u100 100) u102 102),(R u57 Z2946 57),(R (R Z5031 u78 78) u109 109)⟩,⟨⟨(R u84 Z1008 84),(R Z7093 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2021 71),Z3385,(R Z5392 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5438 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u69 69),(R Z7170 u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u107 Z2220 107),Z3491⟩,⟨⟨(R u7 Z310 7),Z5644,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1227 84),(R Z7596 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2576,(R (R Z4339 u91 91) u109 109)⟩,⟨⟨Z499,Z6745,Z499,Z499⟩,Z1588,Z2849,(R (R Z4864 u76 76) u106 106)⟩,⟨⟨(R u1 Z817 1),(R Z6899 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u36 Z1830 36),(R u121 Z3055 121),(R Z5221 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5485 u91 91) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z7273,Z1114,Z1114⟩,(R u36 Z2256 36),Z3609⟩,⟨⟨(R u7 Z336 7),(R (R Z5762 u106 106) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7733 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2651,(R Z4631 u109 109)⟩,⟨⟨Z599,Z6789,Z599,Z599⟩,Z1640,Z2866,(R Z4935 u78 78)⟩,⟨⟨(R Z887 u20 20),(R (R Z6999 u28 28) u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R (R Z1921 u69 69) u102 102) u109 109),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5316 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5511 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R Z7381 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u112 (R u107 Z2432 107) 112),Z3821⟩,⟨⟨(R u71 Z368 71),(R Z5831 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z7774 u116 116),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,(R u36 Z2672 36),(R (R Z4784 u76 76) u91 91)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6852,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u65 Z1701 65),(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4977 u78 78)⟩,⟨⟨(R Z940 u20 20),Z7053,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1992 7),Z3326,(R Z5367 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5582,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u20 20),(R Z7510 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R u112 Z2505 112) u128 128),(R (R Z4083 u78 78) u106 106)⟩,⟨⟨(R u65 Z430 65),Z5872,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R Z7810 u116 116),Z1487,Z1487⟩,Z2764,(R (R Z4811 u76 76) u91 91)⟩,⟨⟨(R u71 Z745 71),(R Z6883 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1791 u43 43),(R u121 Z2956 121),(R Z5045 u78 78)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z7137,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u36 Z2042 36),Z3412,Z5403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5459 u91 91) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u69 69),(R Z7200 u116 116),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u107 Z2226 107),Z3503⟩,⟨⟨(R u7 Z316 7),Z5650,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z7632 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4399⟩,⟨⟨(R Z519 u43 43),(R Z6754 u28 28),(R Z519 u43 43),(R Z519 u43 43)⟩,(R Z1600 u91 91),Z2853,(R (R Z4878 u76 76) u109 109)⟩,⟨⟨(R u65 Z845 65),Z6924,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u36 Z1834 36),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5245⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5496 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z7288 u116 116),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u112 (R u107 Z2274 107) 112),Z3645⟩,⟨⟨(R u7 Z340 7),(R Z5776 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1316,(R (R Z7739 u28 28) u116 116),Z1316,Z1316⟩,Z2657,Z4727⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z6811,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R (R Z1656 u94 94) u128 128),Z2873,(R Z4947 u78 78)⟩,⟨⟨(R u84 Z894 84),(R Z7014 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1928,Z3256,(R Z5322 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5532 u102 102) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R Z7442 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u112 Z2437 112),Z3825⟩,⟨⟨Z387,Z5853,Z387,Z387⟩,⟨(R u84 Z1431 84),(R Z7785 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u36 Z2680 36),(R Z4793 u76 76)⟩,⟨⟨(R u7 Z714 7),Z6858,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1717,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4989 u78 78)⟩,⟨⟨(R u84 Z950 84),(R Z7072 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1997 7),Z3353,(R Z5372 u102 102)⟩⟩,⟨⟨⟨Z269,(R Z5606 u102 102),Z269,Z269⟩,⟨Z1212,Z7547,Z1212,Z1212⟩,(R u57 Z2515 57),Z4243⟩,⟨⟨Z446,Z6724,Z446,Z446⟩,⟨(R (R Z1498 u94 94) u125 125),Z7823,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2770 u118 118) u125 125),(R Z4820 u76 76)⟩,⟨⟨(R u71 Z751 71),Z6887,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1814 u100 100),(R u121 Z2963 121),(R Z5050 u78 78)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z7148,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R Z2079 u100 100) u102 102),Z3427,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5465 u91 91) u106 106) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z7244,Z1082,Z1082⟩,(R u107 Z2235 107),Z3519⟩,⟨⟨(R u71 Z321 71),(R (R Z5715 u102 102) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z7658 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2611 u118 118) u122 122),(R Z4431 u106 106)⟩,⟨⟨Z550,(R Z6762 u116 116),Z550,Z550⟩,(R Z1605 u91 91),Z2857,(R Z4891 u76 76)⟩,⟨⟨(R u65 Z856 65),Z6939,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u36 Z1838 36),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5501 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),Z7300,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3670⟩,⟨⟨(R u7 Z344 7),(R Z5781 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7749 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R Z2661 u116 116),(R (R Z4745 u76 76) u78 78)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z6840 u28 28),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,(R u1 Z1666 1),Z2877,(R (R Z4953 u78 78) u91 91)⟩,⟨⟨(R u84 Z904 84),(R Z7025 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z3260 u125 125) u128 128),(R Z5329 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5550 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z7459 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u112 (R u110 Z2482 110) 112),(R Z3915 u91 91)⟩,⟨⟨(R u1 Z398 1),Z5858,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z7794 u116 116),Z1447,Z1447⟩,Z2735,(R Z4798 u76 76)⟩,⟨⟨(R u7 Z722 7),Z6865,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u36 Z1726 36),(R u57 Z2939 57),(R (R (R Z5013 u78 78) u106 106) u109 109)⟩,⟨⟨(R u84 Z999 84),Z7076,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u71 Z2013 71),Z3373,(R Z5379 u106 106)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z5615 u106 106),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u84 Z1219 84),(R Z7588 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2541 121),(R Z4283 u109 109)⟩,⟨⟨Z459,Z6732,Z459,Z459⟩,⟨Z1555,(R Z7844 u116 116),Z1555,Z1555⟩,Z2827,(R Z4833 u76 76)⟩,⟨⟨Z779,(R Z6891 u28 28),Z779,Z779⟩,(R u36 Z1822 36),(R u57 Z3020 57),(R Z5200 u109 109)⟩,⟨⟨Z1044,Z7154,Z1044,Z1044⟩,(R u121 (R u107 Z2125 107) 121),Z3445,Z5417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21754 ok21754)
