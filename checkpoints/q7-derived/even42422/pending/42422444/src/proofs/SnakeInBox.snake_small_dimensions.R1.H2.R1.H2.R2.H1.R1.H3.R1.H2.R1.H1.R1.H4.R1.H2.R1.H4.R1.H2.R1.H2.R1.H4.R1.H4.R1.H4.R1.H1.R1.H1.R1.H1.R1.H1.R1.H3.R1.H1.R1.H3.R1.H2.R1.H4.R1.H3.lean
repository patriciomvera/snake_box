import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s33753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506539) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 85767678656540) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 738667312957390860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261609002) (lf 909828289865531414) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 79791760605869319544422404) (lf 900805696441352220) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390243469) (lf 864791188308672552) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 6051207670890045292552) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 101166479114282) (lf 8523800663) (lf 8523800663))) (node (node (lf 1712273) (lf 109960491614280) (lf 1712273) (lf 1712273)) (node (lf 101717107957927) (lf 1117018063457157164) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 7453340364479616499720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293449)) (node (node (lf 10404368998033136959498) (lf 100059182333976) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551833775) (lf 1144024264971305032) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967070879) (lf 7453367388276404027404) (lf 14967070879) (lf 14967070879)) (lf 3424567))) (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 7379517370382741323804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 134702926594110) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 7969903249436533407766) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1155085) (lf 109955994943495) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 954873077803057192) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 7231817306008113594376) (lf 16040714439) (lf 16040714439)) (node (lf 136905775325369) (lf 891820490707484740) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 1117009265149542484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 954863182332723254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 909801898499457032) (lf 14564368585) (lf 14564368585)) (lf 3277079)) (node (node (lf 10537361557) (lf 864791188308672536) (lf 10537361557) (lf 10537361557)) (node (lf 12953526449) (lf 116555346788436) (lf 12953526449) (lf 12953526449)) (node (lf 1859683) (lf 7305649324896429572116) (lf 1859683) (lf 1859683)) (lf 3260743))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 900805694495195164) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013061) (lf 134703328591940) (lf 119311039013061) (lf 119311039013061)) (node (lf 15973613744) (lf 7969741127546529169444) (lf 15973613744) (lf 15973613744))) (node (node (lf 647215) (lf 1035922479140667403) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 1035947767908483112) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 6494001586253917896712) (lf 14698586323) (lf 14698586323)) (node (lf 1941693) (lf 891817186803892286) (lf 1941693) (lf 1941693))) (node (node (lf 85771907383428) (lf 1035947767908483083) (lf 85771907383428) (lf 85771907383428)) (node (lf 104466222563482) (lf 1144039661892517942) (lf 104466222563482) (lf 104466222563482)) (node (lf 122610245066907) (lf 7305577262904345001996) (lf 122610245066907) (lf 122610245066907)) (lf 3440925)) (node (node (lf 6375858207) (lf 109956934729752) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 126459138850902) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 891813891221798932) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424597))) (node (node (node (lf 73735) (lf 116553869885451) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 8486484144393913319452) (lf 26941055131685) (lf 26941055131685)) (node (lf 113263322349706) (lf 7674476113383164837896) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023651) (lf 909828290939273254) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 1116992772475125814) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 417811) (lf 900814489246040108) (lf 417811) (lf 417811)) (node (lf 117112149942421) (lf 7305703361494888349704) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 7969930297422576746566) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 136348770959466) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732417495893667069982) (lf 981890278997311552) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853205) (lf 6125057699778824273932) (lf 14832853205) (lf 14832853205)) (lf 3326251)) (node (node (lf 105563720745104) (lf 126450683002904) (lf 105563720745104) (lf 105563720745104)) (node (lf 8412670170696942895236) (lf 136354743648362) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805189808295) (lf 936830093333495828) (lf 135805189808295) (lf 135805189808295)) (lf 3244383)))) (node (node (node (node (lf 548869) (lf 3260783) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 85769020833820) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 738671711003901972) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 101165136936982) (lf 1941613) (lf 1941613))) (node (node (lf 900799099506311300) (lf 85767678558219) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 981884780365135912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 828744803935240200) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 101166881767472) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 1035937872303685643) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 1144008871808679980) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 7969876220142187741192) (lf 48934106603593) (lf 48934106603593)) (lf 3326221)) (node (node (lf 14698127515) (lf 5771690008) (lf 14698127515) (lf 14698127515)) (node (lf 175926223028272) (lf 1035953272043389000) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144036915530023070) (lf 909804097522712588) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3309887))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 8486322014807327686684) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 134703731900490) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 8781623039076013375510) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 9060401192) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 1117002666804314152) (lf 7449600047) (lf 7449600047)) (node (lf 14027448521) (lf 8191047997842755108872) (lf 14027448521) (lf 14027448521)) (node (lf 136905573990584) (lf 936857586492899398) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5704425491) (lf 15301926998) (lf 5704425491) (lf 5704425491)) (node (lf 136352328261814) (lf 954863183674900534) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006204616) (lf 8191327221019652587528) (lf 136354006204616) (lf 136354006204616)) (lf 3408153)) (node (node (lf 10537312397) (lf 125356539822104) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 9150566961834990714964) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 6494001592850987663380) (lf 7181459523) (lf 7181459523)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 9060401163) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929636) (lf 1026937273742688284) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 972891882211819716) (lf 134704133898320) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974931) (lf 7969786163542802956324) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 864791193341919286) (lf 1302673) (lf 1302673)) (node (lf 11215841098488869093392) (lf 139653278580776) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 7453232278088559411208) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 8191246189211708604484) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954848892909928580) (lf 126459138850827) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581245) (lf 900825484362317888) (lf 1581245) (lf 1581245)) (node (lf 999920078253867162) (lf 8191020978444014092300) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162407)) (node (node (lf 1826975) (lf 109958276907032) (lf 1826975) (lf 1826975)) (node (lf 5704851525) (lf 1117019159478976598) (lf 5704851525) (lf 5704851525)) (node (lf 57731273252903) (lf 999900282278887444) (lf 57731273252903) (lf 57731273252903)) (lf 3359063))) (node (node (node (lf 1122439) (lf 119855827861528) (lf 1122439) (lf 1122439)) (node (lf 59926672416805) (lf 1035953269090598940) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436432453) (lf 6051198663690790535176) (lf 5436432453) (lf 5436432453)) (node (lf 1859763) (lf 101166210678822) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 105562176667712) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 954857684774584364) (lf 1466531) (lf 1466531)) (node (lf 9003002018649834406084) (lf 792708308187611144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 972886378143219782) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 774704900767711256) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575599) (lf 1144039662563606592) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 7969732107153134878732) (lf 14832803997) (lf 14832803997)) (lf 3211569)) (node (node (lf 2886000675) (lf 125358956036120) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 9372063008604333998182) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108012517094375590) (lf 8191048005539336503318) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 7822194192156302082076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 101165137092630) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 855766399552307222) (lf 1941733) (lf 1941733))) (node (node (lf 106507) (lf 125354795687964) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 1116992771199516712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 7674521149379438624776) (lf 14027448523) (lf 14027448523)) (node (lf 17114783975) (lf 7969885249331675054128) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 1144024265575612488) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 864791191127326774) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106505241) (lf 7674737322161552801800) (lf 48934106505241) (lf 48934106505241)) (lf 3260687)) (node (node (lf 8043492070650799079562) (lf 136347495235608) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421873) (lf 1035937872572366920) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967054545) (lf 7305586274501646270484) (lf 14967054545) (lf 14967054545)) (lf 3440961))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 864776896133988380) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745161) (lf 122058139721822) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773452463) (lf 8191210137324945391642) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 774704907479523466) (lf 126452897726504) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040468655) (lf 125358553333800) (lf 16040468655) (lf 16040468655)) (node (lf 14027399313) (lf 6493992579054663139336) (lf 14027399313) (lf 14027399313)) (node (lf 1007725) (lf 1071965575314260038) (lf 1007725) (lf 1007725))) (node (node (lf 1677893637) (lf 126453166162006) (lf 1677893637) (lf 1677893637)) (node (lf 16644571321) (lf 1035927976699150390) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961242) (lf 5682263784414951669772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162395)) (node (node (lf 14832345229) (lf 900825483422728216) (lf 14832345229) (lf 14832345229)) (node (lf 97322144410151951708749891) (lf 1144039663905783892) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007363) (lf 747678908983590932) (lf 15504007363) (lf 15504007363)) (lf 3342667))) (node (node (node (lf 13221568645) (lf 85763786211339) (lf 13221568645) (lf 13221568645)) (node (lf 58826892337187) (lf 9371900838335818137628) (lf 58826892337187) (lf 58826892337187)) (node (lf 972891882211819656) (lf 5682227753418909384712) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 811091) (lf 828755801064947750) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 954863185621057590) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 7084369473998944649260) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995624981) (lf 747672311913824264) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310388959) (lf 7969930296323065118788) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47830836387863) (lf 136354743648267) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559197) (lf 954868679890862144) (lf 12953559197) (lf 12953559197)) (node (lf 1810525) (lf 6272568601973985820684) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 12819095703) (lf 981901273039798296) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 1117018066544164954) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 7453367392674450538516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342681))) (node (node (node (lf 1122313) (lf 126452897726488) (lf 1122313) (lf 1122313)) (node (lf 11068532857727317475340) (lf 9150620974244193681436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436383245) (lf 7231790284410349322248) (lf 5436383245) (lf 5436383245)) (node (lf 2007269) (lf 7969876236634862157862) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 1035933476472012864) (lf 9731940489) (lf 9731940489)) (node (lf 169328146415636) (lf 125355868995628) (lf 169328146415636) (lf 169328146415636)) (node (lf 9003002018649834291348) (lf 909828288926007304) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3449251) (lf 972891875701358672) (lf 3449251) (lf 3449251))) (node (node (lf 1261056275853262868) (lf 954848888546885656) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 140200686117047) (lf 8486457146985404858440) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364451407) (lf 7453250294686092181516) (lf 69825364451407) (lf 69825364451407)) (lf 3375413)) (node (node (lf 11476967587) (lf 136354743648280) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1103489669972656136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 828753600967917590) (lf 66527500754985) (lf 66527500754985)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 8486276978811053899804) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 134702523777060) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324327) (lf 7674737329858134196246) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155211) (lf 94567328481320) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 105558888153128) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 8781325793804024987656) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264484952) (lf 909831590682116158) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013723795) (lf 125358553333771) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8486403093894271664182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 8781541966586139164680) (lf 66526426865689) (lf 66526426865689)) (lf 3195157)) (node (node (lf 1279072873654468628) (lf 94563771711512) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953575601) (lf 1144024264971468872) (lf 12953575601) (lf 12953575601)) (node (lf 1810649) (lf 6272631656766815633428) (lf 1810649) (lf 1810649)) (lf 3195205))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 900805693153017884) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 134702925938750) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906513073) (lf 936833391868379162) (lf 15906513073) (lf 15906513073))) (node (node (lf 385035) (lf 139647037456424) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 15301525544) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 7969732104954111623176) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 114361558171728) (lf 2007277) (lf 2007277))) (node (node (lf 5704425477) (lf 139647037456470) (lf 5704425477) (lf 5704425477)) (node (lf 12819259547) (lf 1026940574022451254) (lf 12819259547) (lf 12819259547)) (node (lf 122610379350171) (lf 6493920523659648335884) (lf 122610379350171) (lf 122610379350171)) (lf 3293467)) (node (node (lf 4228112411) (lf 1035933474257109016) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 125358956036182) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 7969786154746709934100) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244369))) (node (node (node (lf 11074183301) (lf 100064618266648) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 85769021210652) (lf 11745468587) (lf 11745468587)) (node (lf 7181262915) (lf 7010393326728413020168) (lf 7181262915) (lf 7181262915)) (node (lf 2023669) (lf 792724800862027814) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 125356539822091) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 1026920782141767724) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544200349672429731860) (lf 7305676339897124077576) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204243271870) (lf 972885278631592004) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84023517546408279848181766) (lf 126453166194790) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356211743) (lf 125357211172928) (lf 35738356211743) (lf 35738356211743)) (node (lf 761941) (lf 7453160222693544607756) (lf 761941) (lf 761941)) (lf 3162411)) (node (node (lf 1581215) (lf 1117009263874179096) (lf 1581215) (lf 1581215)) (node (lf 125908377182341) (lf 1144034160576118874) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 7969885233938512265236) (lf 127008828350631) (lf 127008828350631)) (lf 3473755))) (node (node (node (lf 40134926082057) (lf 136348502523928) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460059301) (lf 900814488306286632) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285802430476) (lf 7969660047360073564168) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8121147495) (lf 7969930279830390702118) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187977) (lf 1144019867529101376) (lf 1187977) (lf 1187977)) (node (lf 11437512784544503578662) (lf 1026940573351362604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 101164197412872) (lf 48934106488855) (lf 48934106488855)) (lf 3178761)) (node (node (lf 1269787) (lf 1035913683047514136) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 125357748043848) (lf 12819292319) (lf 12819292319)) (node (lf 12913288357382309134366) (lf 972878683977744396) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3506485)) (node (node (lf 12013854883) (lf 819740897712603164) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 134699302060040) (lf 127007083520195) (lf 127007083520195)) (node (lf 1621353597059530792) (lf 6494019608349008805910) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3359083))))) (node (node (node (node (node (lf 90117) (lf 3539307) (lf 90117) (lf 90117)) (node (lf 2751766563) (lf 981870486713860124) (lf 2751766563) (lf 2751766563)) (node (lf 1035937878814244998) (lf 134702523580428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133265261412394) (lf 936849887629803542) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 79791760605869320014209030) (lf 954848891969896476) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130304007577741) (lf 900819985864507432) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 6124994647185017716744) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 891806191687614506) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 125357748445256) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 1144039661221429292) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 7305793433487435923464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326217)) (node (node (lf 87421711769747) (lf 105557411561496) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551833759) (lf 1026940575230410824) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587343) (lf 7969885229540465754124) (lf 17114587343) (lf 17114587343)) (lf 3522871))) (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 7822239228152575868956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120437257) (lf 134703329247300) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361574202983892762670) (lf 7969930271034297679894) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 24740957921293) (lf 109960223064104) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468971) (lf 109956934729768) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 7453178234893030866952) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437720) (lf 909834889216999492) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1220629) (lf 1144030862645379156) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8043735279319965663286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 7969930263337716285448) (lf 16711885013) (lf 16711885013)) (lf 3293463)) (node (node (lf 10537361549) (lf 900819985864507416) (lf 10537361549) (lf 10537361549)) (node (lf 869299194305118384) (lf 1117009263874195540) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181492323) (lf 7674584206371291693076) (lf 7181492323) (lf 7181492323)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 9150485866255372320796) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 1103496271203270726) (lf 114912455598217) (lf 114912455598217)) (node (lf 15839396016) (lf 747687705076613156) (lf 15839396016) (lf 15839396016))) (node (node (lf 81605370723245044590002182) (lf 94567328989228) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055115281) (lf 126459138850856) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295916739) (lf 828753600028393480) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 7674755366246876266558) (lf 1810621) (lf 1810621))) (node (node (lf 954848892909928580) (lf 119853881704459) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466222497946) (lf 9150620988537844842550) (lf 104466222497946) (lf 104466222497946)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (lf 3490077)) (node (node (lf 1302683) (lf 981894675969933336) (lf 1302683) (lf 1302683)) (node (lf 15235375299) (lf 15301689430) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 909828289731313684) (lf 1892455) (lf 1892455)) (lf 3473749))) (node (node (node (lf 188423) (lf 116557561364504) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 981870487788011548) (lf 26941055131661) (lf 26941055131661)) (node (lf 119860593516682) (lf 8190984947447971807240) (lf 119860593516682) (lf 119860593516682)) (node (lf 2023635) (lf 936849888703545382) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1144014369970962486) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 1026930677746565164) (lf 1499315) (lf 1499315)) (node (lf 121510599237829) (lf 7674638242969750470664) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 8191291226307494019142) (lf 3195139) (lf 3195139))) (node (node (lf 100065692762246) (lf 1144050653854679160) (lf 100065692762246) (lf 100065692762246)) (node (lf 96114251527134608588390430) (lf 1035953271506518080) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853149) (lf 6272631652368769122316) (lf 14832853149) (lf 14832853149)) (lf 3391789)) (node (node (lf 1335331) (lf 7114244120) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 139653278580842) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720846534) (lf 972858890352525332) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277151)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 1144000075715117084) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 134702523645972) (lf 44535120453701) (lf 44535120453701)) (node (lf 893035) (lf 1071957876451164182) (lf 893035) (lf 893035))) (node (node (lf 109960827576454) (lf 981870486713761803) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709976289488486564) (lf 125356539822120) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 7231799291609604079624) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 7305793455477668479024) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570207763) (lf 109958276907019) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 7379562420672666271798) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 8191237149027105013768) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 10671579283) (lf 15301148696) (lf 10671579283) (lf 10671579283)) (node (lf 21475369022) (lf 125357748207688) (lf 21475369022) (lf 21475369022)) (node (lf 14967087321) (lf 6051207677487115059220) (lf 14967087321) (lf 14967087321)) (lf 3350935))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 819740901202378780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333810761) (lf 134704134553680) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718415) (lf 6272631660065350516762) (lf 17114718415) (lf 17114718415))) (node (node (lf 6346382602072256233604) (lf 15301148679) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 1144024264971190312) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 693629116385280008) (lf 14027448521) (lf 14027448521)) (node (lf 1040507) (lf 972886383511928902) (lf 1040507) (lf 1040507))) (node (node (lf 15944596496389) (lf 15301959766) (lf 15944596496389) (lf 15944596496389)) (node (lf 136352328261814) (lf 9150539923744552026166) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 972852293282758664) (lf 1794139) (lf 1794139)) (lf 3424537)) (node (node (lf 12684861589) (lf 1035927976698888216) (lf 12684861589) (lf 12684861589)) (node (lf 5033746499) (lf 1035953272848695380) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 828753600833699860) (lf 15504023779) (lf 15504023779)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 126452897726475) (lf 9463472261) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 8486457122796149047324) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7969930299079227113608) (lf 134704670769240) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 974899) (lf 792723701350400036) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 900819985864507399) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 126450951569448) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 981901281160872082) (lf 7674593206973476683784) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 14093884496544902529118) (lf 891820485338775620) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 116558702747780) (lf 126459139154022) (lf 116558702747780) (lf 116558702747780)) (node (lf 1548461) (lf 1026930679088742464) (lf 1548461) (lf 1548461)) (node (lf 999920078253801626) (lf 666609717644263436) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211559)) (node (node (lf 10671579287) (lf 1117002666804314136) (lf 10671579287) (lf 10671579287)) (node (lf 11953868501719538221060) (lf 1144040757645852758) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 56631493189671) (lf 101165002719252) (lf 56631493189671) (lf 56631493189671)) (lf 3408215))) (node (node (node (lf 1237127) (lf 15301926936) (lf 1237127) (lf 1237127)) (node (lf 59926672416781) (lf 125354795417628) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436432397) (lf 6124985639985762959368) (lf 5436432397) (lf 5436432397)) (node (lf 1728691) (lf 1071957877524906022) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 105562445103168) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 1026937274816430124) (lf 1466515) (lf 1466515)) (node (lf 9003002018649834406036) (lf 855785093397463048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293443) (lf 999907975907491910) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 819740897712504856) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575583) (lf 9150620994035402981440) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 8781388846397831544844) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 3422871587) (lf 119853881704472) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 1144050653250650218) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720617126) (lf 6125057705276382412822) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 774704903586414620) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852103) (lf 1103475377529241626) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941677) (lf 7453367393773962166294) (lf 1941677) (lf 1941677))) (node (node (lf 221195) (lf 1035913683047514123) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 1144014369366392872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 7969669054559328321544) (lf 14027448519) (lf 14027448519)) (node (lf 17114783927) (lf 891809490222497840) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 116557292945492) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 7822320307239519846454) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882073) (lf 7969885227341442498568) (lf 66526426882073) (lf 66526426882073)) (lf 3293455)) (node (node (lf 1286173) (lf 819749693805658136) (lf 1286173) (lf 1286173)) (node (lf 12953575613) (lf 9150620998433449492552) (lf 12953575613) (lf 12953575613)) (node (lf 1827033) (lf 7969669061156398088212) (lf 1827033) (lf 1827033)) (lf 3522881))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1026926278626246684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877828) (lf 16443179112) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1144045712428351662) (lf 7674728324857902694426) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 774704907278172292) (lf 126453166161960) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745452199) (lf 1035944469373550632) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 828752500516749320) (lf 14027399313) (lf 14027399313)) (node (lf 1007709) (lf 936859785516154954) (lf 1007709) (lf 1007709))) (node (node (lf 5704458261) (lf 7114244107) (lf 5704458261) (lf 5704458261)) (node (lf 12819341483) (lf 100062672371766) (lf 12819341483) (lf 12819341483)) (node (lf 104576584825608357357895706) (lf 6051198665889813790732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195163)) (node (node (lf 8117414155484147122316) (lf 954868679756480536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 9150621005030519259220) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 6494019607249497178132) (lf 15504007331) (lf 15504007331)) (lf 3440973))) (node (node (node (lf 10000375941) (lf 85771235328024) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 981870486714236956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 972891882211803272) (lf 6051162634893771505672) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 811059) (lf 828759099599880230) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 954863182198259723) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 7379517379178834346028) (lf 12953460909) (lf 12953460909)) (node (lf 51133264076821) (lf 8781397851398063046664) (lf 51133264076821) (lf 51133264076821)) (node (lf 140204310257855) (lf 8191291225207982391364) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47832447000599) (lf 136354743804024) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 8043735284817523802176) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 6493929530858903093260) (lf 6241869909) (lf 6241869909)) (lf 3326247)) (node (node (lf 14966579351) (lf 125358553333784) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 1144039664308437082) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214755541699262988326) (lf 7674728321559367811092) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359067))) (node (node (node (lf 40133852209157) (lf 126450682494987) (lf 40133852209157) (lf 40133852209157)) (node (lf 11068532859376786243596) (lf 9371981903129110954012) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249052440094292082700) (lf 7305577260705321746440) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 2007253) (lf 7674737338654227218470) (lf 2007253) (lf 2007253))) (node (node (lf 1187981) (lf 1035933474257109003) (lf 1187981) (lf 1187981)) (node (lf 20669825044) (lf 1035922479141011500) (lf 20669825044) (lf 20669825044)) (node (lf 48934106587207) (lf 936849886690279432) (lf 48934106587207) (lf 48934106587207)) (node (lf 3514795) (lf 999913473465630800) (lf 3514795) (lf 3514795))) (node (node (lf 10330573011789929414664) (lf 85767678558232) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117039) (lf 954873079279550536) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364418639) (lf 828759097855049740) (lf 69825364418639) (lf 69825364418639)) (lf 3391797)) (node (node (lf 12013838499) (lf 139653278580760) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 1103490769484300296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273269289) (lf 7010510428015306260502) (lf 57731273269289) (lf 57731273269289)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 774704904928591900) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 101166076616740) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324303) (lf 7969885235038023893014) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 100064618266664) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 981890277923356712) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 6125012661583527231496) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 936853188446388286) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161207443) (lf 1035944471588290644) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 900819988146356278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 7674755336560062316552) (lf 66526426767385) (lf 66526426767385)) (lf 3162391)) (node (node (lf 1279072873654468620) (lf 125355868651544) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115557171377) (lf 981901273039814740) (lf 106115557171377) (lf 106115557171377)) (node (lf 1810641) (lf 6493992585651732906004) (lf 1810641) (lf 1810641)) (lf 3162439))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 8043681221830785957916) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013063) (lf 1103490773510832196) (lf 119311039013063) (lf 119311039013063)) (node (lf 15973843152) (lf 6494001601647080685604) (lf 15973843152) (lf 15973843152))) (node (node (lf 385031) (lf 125355869397036) (lf 385031) (lf 385031)) (node (lf 16040452263) (lf 126450683002920) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 8191093033839028895752) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 118759604682840) (lf 2007261) (lf 2007261))) (node (node (lf 83418980732527781374738436) (lf 139646433148939) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819194011) (lf 1035953270835429430) (lf 12819194011) (lf 12819194011)) (node (lf 121510733439179) (lf 828743704692031500) (lf 121510733439179) (lf 121510733439179)) (lf 3326235)) (node (node (lf 6375596059) (lf 105560230330392) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1035947767908483158) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 792714905257377812) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342673))) (node (node (node (lf 13221666949) (lf 105562444922904) (lf 13221666949) (lf 13221666949)) (node (lf 11611234467) (lf 1116978477548617756) (lf 11611234467) (lf 11611234467)) (node (lf 7181393995) (lf 7231754255613330292744) (lf 7181393995) (lf 7181393995)) (node (lf 2007267) (lf 855785095410728998) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 1035927976698888203) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 819749697295401004) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 7453250292487068925960) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204243140798) (lf 999906876395864132) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 84023517546408279781031942) (lf 1117019159478976523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 105560230510656) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820701) (lf 7674521151578461880332) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 1286289) (lf 1144030862041055256) (lf 1286289) (lf 1286289)) (node (lf 1026937276696404162) (lf 126459138883686) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135805726941383) (lf 8191246162823429537812) (lf 135805726941383) (lf 135805726941383)) (lf 3490139))) (node (node (node (lf 79790579942186610048679940) (lf 139647037456408) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 94563771711528) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 8191020976244990836744) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 972868785957175334) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 1144019867797536832) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 981879283881033772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 47834326425623) (lf 1071957875511640072) (lf 47834326425623) (lf 47834326425623)) (lf 3211529)) (node (node (lf 10404098780955983101962) (lf 85769020735512) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114325175) (lf 1035937872303800392) (lf 17114325175) (lf 17114325175)) (node (lf 105785658223678075989245982) (lf 101164465848332) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522869)) (node (node (lf 15235080355) (lf 864776894657396764) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 1103463281961631756) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757367775272) (lf 7969786155846221561878) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3391851))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (node (lf 3020234789) (lf 125354794876956) (lf 3020234789) (lf 3020234789)) (node (lf 1035941177416278150) (lf 101164466003980) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288167125515646877738) (lf 972878684648833046) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 79174032212100) (lf 954848888546885643) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460010125) (lf 954863182198259752) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 6272568599774962565128) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 909820590197129258) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 125357748478024) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 1035922479409578028) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 7453367386077380771848) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195149)) (node (node (lf 10537361555) (lf 109955994943512) (lf 10537361555) (lf 10537361555)) (node (lf 9371810785588483047582) (lf 981894677043822664) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587295) (lf 7674755338759085572108) (lf 17114587295) (lf 17114587295)) (lf 3244351))) (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 819740899860201500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 134703463465030) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718439) (lf 936831192845123606) (lf 17114718439) (lf 17114718439))) (node (node (lf 3020136461) (lf 116557292929064) (lf 3020136461) (lf 3020136461)) (node (lf 4228243495) (lf 125357747929128) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 7674539163777948139528) (lf 1712209) (lf 1712209)) (node (lf 136905708437688) (lf 936856486981271620) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1677893651) (lf 119855827861590) (lf 1677893651) (lf 1677893651)) (node (lf 136902151184567) (lf 1026937275487518774) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762026697) (lf 8191291192222633558024) (lf 136903762026697) (lf 136903762026697)) (lf 3326231)) (node (node (lf 12684861595) (lf 954863182198259736) (lf 12684861595) (lf 12684861595)) (node (lf 1597507) (lf 1026940576035717204) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 7969732111551181389844) (lf 6913024067) (lf 6913024067)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 9059893259) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 954848888681562140) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 1103500669249847366) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007735) (lf 828755800930730020) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 1116987274916986924) (lf 1187979) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 15301689384) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916691) (lf 7231871349203642138632) (lf 14295916691) (lf 14295916691)) (node (lf 134156258083004) (lf 7674737355146901635140) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 116558702747794) (lf 1117012563684425818) (lf 116558702747794) (lf 116558702747794)) (node (lf 103366039781530) (lf 9371981917422762115126) (lf 103366039781530) (lf 103366039781530)) (node (lf 120410684874907) (lf 7674512144379207122956) (lf 120410684874907) (lf 120410684874907)) (lf 3522845)) (node (node (lf 1302679) (lf 125357747929112) (lf 1302679) (lf 1302679)) (node (lf 1613893) (lf 136354743648342) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 936849887495585812) (lf 61029942616135) (lf 61029942616135)) (lf 3490133))) (node (node (node (lf 319495) (lf 9060401176) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 9150566931048665137180) (lf 24741897609229) (lf 24741897609229)) (node (lf 119860392116362) (lf 630578721601978376) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023603) (lf 972878685722574886) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 900825487650652224) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 8486403088396713525292) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 7969786148149640167432) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 936857581124190278) (lf 3227907) (lf 3227907))) (node (node (lf 100066162565254) (lf 1144050654123114616) (lf 100066162565254) (lf 100066162565254)) (node (lf 11732696719070564040734) (lf 125357211336768) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1810645) (lf 828752500785184780) (lf 1810645) (lf 1810645)) (lf 3457325)) (node (node (lf 2617548835) (lf 136347495612440) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276696404100) (lf 1144050660095803512) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108016365720846502) (lf 999880488116797460) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293535)))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 6715389547731715719196) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964805) (lf 1103486372243030036) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 7305766419586253045782) (lf 7315742765) (lf 7315742765))) (node (node (lf 109960827576452) (lf 981870490002604060) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707655931444491223180) (lf 1035927976698888232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 7305586267904576503816) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 7969876242132420296752) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 1117002667811340360) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 7822284278442500816950) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603545) (lf 882780300735184904) (lf 48934106603545) (lf 48934106603545)) (lf 3211535)) (node (node (lf 14698143899) (lf 126450682626072) (lf 14698143899) (lf 14698143899)) (node (lf 175926223028272) (lf 1117018065336205384) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967087313) (lf 6124994653782087483412) (lf 14967087313) (lf 14967087313)) (lf 3375425))) (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 7379562406379015110684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 134704671424600) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718383) (lf 7453223280784909303834) (lf 17114718383) (lf 17114718383))) (node (node (lf 702640716170477700) (lf 15301148683) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702695) (lf 116554004594728) (lf 11879702695) (lf 11879702695)) (node (lf 1712335) (lf 6125057697579801018376) (lf 1712335) (lf 1712335)) (node (lf 1007723) (lf 999907981276201030) (lf 1007723) (lf 1007723))) (node (node (lf 1946361877) (lf 126452897726550) (lf 1946361877) (lf 1946361877)) (node (lf 16644513974) (lf 9371900852629469298742) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 999873891047030792) (lf 52232909840411) (lf 52232909840411)) (lf 3490073)) (node (node (lf 14832345237) (lf 100062672109592) (lf 14832345237) (lf 14832345237)) (node (lf 5570617411) (lf 125358553514068) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 7453232284685629177876) (lf 15369789635) (lf 15369789635)) (lf 3260747))) (node (node (node (lf 10000343173) (lf 136348502523915) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 954848890023739420) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 936859236700815496) (lf 5460866824533992112136) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007699) (lf 909828290805055524) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 900819990092513334) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 1117019159478976552) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 7969741112153366380552) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529086) (lf 7674755369545411149892) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237015) (lf 15301689355) (lf 1237015) (lf 1237015)) (node (lf 1548445) (lf 8486403099391829803072) (lf 1548445) (lf 1548445)) (node (lf 990912328639266970) (lf 8781316788803793485836) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227943)) (node (node (lf 12819095707) (lf 1144024264971190296) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 1035953273251348570) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 7969849205141493235732) (lf 61029808136231) (lf 61029808136231)) (lf 3178841))) (node (node (node (lf 1368199) (lf 15301017611) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 1117018062383415324) (lf 59926403915789) (lf 59926403915789)) (node (lf 5033730061) (lf 6493920521460625080328) (lf 5033730061) (lf 5033730061)) (node (lf 1108019663920054450) (lf 7305793449980110340134) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957257) (lf 125357210992651) (lf 5435957257) (lf 5435957257)) (node (lf 20669939748) (lf 954857686116761644) (lf 20669939748) (lf 20669939748)) (node (lf 9002984002601856041108) (lf 882806691161735176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 1071965570348154950) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 864776894657298456) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114341567) (lf 954873077937373256) (lf 17114341567) (lf 17114341567)) (node (lf 52232909938767) (lf 828753600296828940) (lf 52232909938767) (lf 52232909938767)) (lf 3260721)) (node (node (lf 6644097059) (lf 126459138850840) (lf 6644097059) (lf 6644097059)) (node (lf 56630687883331) (lf 134700107522068) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 6272631657866327261206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 8043555121041219354652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 134702523695130) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 7674728322658879438870) (lf 15906676909) (lf 15906676909))) (node (node (lf 352267) (lf 1116978478823964700) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 900825483422728232) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 8191029983444245594120) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 882809992917844030) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 116554004594699) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 900819986804178998) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 8191246156226359771144) (lf 66526426865737) (lf 66526426865737)) (lf 3326223)) (node (node (lf 15944730714125) (lf 900814488306286616) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 9371981927318366765128) (lf 106115691389105) (lf 106115691389105)) (node (lf 1827025) (lf 675621314945531924) (lf 1827025) (lf 1827025)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 8486367050803601473564) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 134706147819630) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960177) (lf 882790196339834906) (lf 16040960177) (lf 16040960177))) (node (node (lf 253969) (lf 136348502523944) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 116555346772008) (lf 12819226795) (lf 12819226795)) (node (lf 1712273) (lf 7305649318299359805448) (lf 1712273) (lf 1712273)) (node (lf 893021) (lf 111063023288394) (lf 893021) (lf 893021))) (node (node (lf 1946329093) (lf 136348502523990) (lf 1946329093) (lf 1946329093)) (node (lf 12819341467) (lf 1116992771199778870) (lf 12819341467) (lf 12819341467)) (node (lf 104576584816600607743361050) (lf 6124985642184786214924) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244315)) (node (node (lf 1302559) (lf 105558888153112) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 9371981933915436531796) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 828759098391920660) (lf 125909316706469) (lf 125909316706469)) (lf 3457357))) (node (node (node (lf 11074117765) (lf 9060024344) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 125354795253788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 6272523563778688778248) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7305703377987562766374) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 100064618528822) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 7822239236948668891180) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 6494019600652427411464) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773386943) (lf 936856481612562500) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84022336846697872777953286) (lf 139653278580747) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1026937276158607424) (lf 1564735) (lf 1564735)) (node (lf 761947) (lf 828744804203675660) (lf 761947) (lf 761947)) (lf 3375401)) (node (node (lf 14966841503) (lf 1035944469373550616) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 9150621008329054142554) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526599) (lf 7969876226739257507860) (lf 131407143526599) (lf 131407143526599)) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 126453166161944) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292645) (lf 1144000075715657756) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285802479628) (lf 7453151213295266594824) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 2023543) (lf 7969885243834116915238) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 1116998269764829248) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 94565114232876) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 972878683709308936) (lf 52232775721031) (lf 52232775721031)) (node (lf 3547567) (lf 999917871512141912) (lf 3547567) (lf 3547567))) (node (node (lf 1261056275853262856) (lf 981870486713761816) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 140200686117023) (lf 9150539933640156676168) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913148743045081579550) (lf 882806691430170636) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3424565)) (node (node (lf 15235063971) (lf 1117019159478976536) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 1103496267042521096) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500509225) (lf 7969741119849947774998) (lf 66527500509225) (lf 66527500509225)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 9371720694350722990108) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 134702523793446) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 891795196571336726) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1400971) (lf 100059182333963) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 125357210992680) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 6272586614173472079880) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 972881985465417790) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013756563) (lf 1035944469373550603) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 9150485880549023481910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691760790363645214744) (lf 7969903241739952013320) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211543)) (node (node (lf 10478164980977407000588) (lf 94565113888792) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559225) (lf 125358553350228) (lf 12953559225) (lf 12953559225)) (node (lf 1777873) (lf 828752501322055700) (lf 1777873) (lf 1777873)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128487) (lf 1026930676672823324) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614601) (lf 1103496271069052996) (lf 114912455614601) (lf 114912455614601)) (node (lf 15973843120) (lf 828753601907441700) (lf 15973843120) (lf 15973843120))) (node (node (lf 385055) (lf 125355868651531) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 136347495612456) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 738665112659066888) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 130854232637544) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670547) (lf 125358956036107) (lf 117108525670547) (lf 117108525670547)) (node (lf 12013887643) (lf 125356540248118) (lf 12013887643) (lf 12013887643)) (node (lf 121510733373595) (lf 7010429357724455305228) (lf 121510733373595) (lf 121510733373595)) (lf 3375389)) (node (node (lf 4228112407) (lf 1116998268757737496) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1117012562409111638) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 855785094202769428) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375445))) (node (node (node (lf 13221798021) (lf 109960223064088) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 1144000075715493916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291233317385788735498) (lf 7305541231908302716936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 882806693175001126) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 1035927979182309430) (lf 1695903) (lf 1695903)) (node (lf 450611) (lf 9371765739143089799212) (lf 450611) (lf 450611)) (node (lf 12544200349672429617172) (lf 8191120055436793167880) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140203706269886) (lf 7969903275824812474438) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 100615985488019) (lf 1117019160754192486) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956079) (lf 1116998268757917760) (lf 69823350956079) (lf 69823350956079)) (node (lf 761885) (lf 7969669056758351577100) (lf 761885) (lf 761885)) (lf 3244331)) (node (node (lf 1581213) (lf 119852807929880) (lf 1581213) (lf 1581213)) (node (lf 954873085387358340) (lf 1117019166726881382) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805726941351) (lf 891794097059708948) (lf 135805726941351) (lf 135805726941351)) (lf 3539291))) (node (node (node (lf 79791760533807327459983364) (lf 85771235426332) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 125355868651560) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 666607518621007880) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 828759099868315690) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 954873081225707592) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 1035953270164340780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 7231979435594699227144) (lf 52232641372183) (lf 52232641372183)) (lf 3227913)) (node (node (lf 85232590831888008332066826) (lf 1116978477548142616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325167) (lf 109958277021768) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 7453340366678639755276) (lf 14967070927) (lf 14967070927)) (lf 3359031)) (node (node (lf 12013887651) (lf 900805692213231644) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 666609718919331852) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076604459) (lf 855785094336987158) (lf 61030076604459) (lf 61030076604459)) (lf 3441003))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 286725) (lf 286725)) (node (lf 10773096719422698307588) (lf 1035913683047612444) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035941177349128326) (lf 1103472078591655956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176132714901618730) (lf 999900282413105174) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 900799099506311300) (lf 954848892238331932) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 100061329932328) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 6493929528659879837704) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 972878686393663536) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 1035937874518523976) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 9150620983040286703660) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 7674728314962298044424) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 120407060603027) (lf 116553870016536) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 9150566955237920948296) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 7969903243938975268876) (lf 140202699612319) (lf 140202699612319)) (lf 3277119))) (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 1026920781068025884) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 108864000188486) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911055) (lf 972859989864153110) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 116557561364520) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 109958276907048) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252492816) (lf 7969687068957837836296) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1121531563521802424) (lf 972885284000301124) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1946329107) (lf 119856096297046) (lf 1946329107) (lf 1946329107)) (node (lf 12886417590) (lf 8486457137089800208438) (lf 12886417590) (lf 12886417590)) (node (lf 16711885001) (lf 936823496263729160) (lf 16711885001) (lf 16711885001)) (lf 3375385)) (node (node (lf 14832345243) (lf 100061329932312) (lf 14832345243) (lf 14832345243)) (node (lf 4765294659) (lf 981901274113589332) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 738671709728833556) (lf 6913024035) (lf 6913024035)) (lf 3408201))) (node (node (node (lf 4630683653) (lf 116557292929035) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 8043735265026314502172) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013001) (lf 134703462809670) (lf 119311039013001) (lf 119311039013001)) (node (lf 974947) (lf 828759099465662500) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 864791193073483830) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681343016) (lf 136354743648296) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698569923) (lf 7305658325498614562824) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 7969885260326791331908) (lf 2089087) (lf 2089087))) (node (node (lf 116558232961156) (lf 1144034160575987723) (lf 116558232961156) (lf 116558232961156)) (node (lf 104465551409306) (lf 7822320312737077985344) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253867210) (lf 7969660049559096819724) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309861)) (node (node (lf 1564831) (lf 1035937872303685656) (lf 1564831) (lf 1564831)) (node (lf 46734143692867) (lf 139653278580822) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616103) (lf 972878684514615316) (lf 61029942616103) (lf 61029942616103)) (lf 3539285))) (node (node (node (lf 581639) (lf 5771558923) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9371927859933582409756) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982089117834) (lf 5534689829625983565832) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 999900283486847014) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 954868683179196480) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 900814490588217388) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 8191147077034557440008) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 8191327255104513048646) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 85764591550488) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 1117018064799334464) (lf 12953575607) (lf 12953575607)) (node (lf 1810589) (lf 7453223273088327909388) (lf 1810589) (lf 1810589)) (lf 3178801)) (node (node (lf 2885984291) (lf 139646433148952) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1117019159479009382) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 7010456384819777716246) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 7379472334386467536924) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259987013) (lf 134702523662358) (lf 57729259987013) (lf 57729259987013)) (node (lf 892973) (lf 8191210135125922136086) (lf 892973) (lf 892973))) (node (node (lf 1138699) (lf 125354794778635) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 100062672109608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 7453160220494521352200) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 7674737344151785357360) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1117002668079775816) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 1026926280371077174) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882121) (lf 7453376393276635529224) (lf 66526426882121) (lf 66526426882121)) (lf 3244303)) (node (node (lf 14698111123) (lf 7113867288) (lf 14698111123) (lf 14698111123)) (node (lf 21475369008) (lf 1144039663100477512) (lf 21475369008) (lf 21475369008)) (node (lf 1827037) (lf 828744804740546580) (lf 1827037) (lf 1827037)) (lf 3408193))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 7822284264148849655836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 134705074077790) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452495) (lf 828753601236353050) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 774698310208405636) (lf 15301959720) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243183) (lf 981901273039798312) (lf 12819243183) (lf 12819243183)) (node (lf 1712329) (lf 6272631650169745866760) (lf 1712329) (lf 1712329)) (node (lf 1007707) (lf 108864000032838) (lf 1007707) (lf 1007707))) (node (node (lf 46731190542357) (lf 126450683002891) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261814) (lf 125356540084278) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 5534689831825006821388) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522841)) (node (node (lf 12684861581) (lf 1116992771199516696) (lf 12684861581) (lf 12684861581)) (node (lf 6644359235) (lf 1117018066141511764) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 7969741118750436147220) (lf 15369789603) (lf 15369789603)) (lf 3293515))) (node (node (node (lf 11074084997) (lf 85770966892568) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 9150539909450900865052) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 5534653800828964536328) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007667) (lf 101166076461092) (lf 1007667) (lf 1007667))) (node (node (lf 1302667) (lf 900819985864507403) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 1144040757645852712) (lf 12953460911) (lf 12953460911)) (node (lf 48933972369429) (lf 8191102041038283653128) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902398014) (lf 909834883848290372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30238650343447) (lf 136354743771256) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559213) (lf 900825485704495168) (lf 12953559213) (lf 12953559213)) (node (lf 999919527894007962) (lf 6051207673089068548108) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260711)) (node (node (lf 14966579355) (lf 116554004594712) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 125358956167258) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798918) (lf 7305793440084505690132) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277145))) (node (node (node (lf 1630343) (lf 15301959704) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292772) (lf 1144039660147687452) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6241787973) (lf 828743704423596040) (lf 6241787973) (lf 6241787973)) (node (lf 2040053) (lf 7674728331454972461094) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 125357211607104) (lf 5436219409) (lf 5436219409)) (node (lf 20669939732) (lf 9150539918246993887276) (lf 20669939732) (lf 20669939732)) (node (lf 9003002017000365523092) (lf 891813890416492552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 936859780147445834) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 900805692213133336) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372703) (lf 1026937276695478344) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451415) (lf 828755799320117260) (lf 69825364451415) (lf 69825364451415)) (lf 3309873)) (node (node (lf 11208532131) (lf 15301689368) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 134702523547656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 6493992586751244533782) (lf 66527500755017) (lf 66527500755017)) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 1026915283509805084) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453641) (lf 1103492969715548186) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7969876227838769135638) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 1144000075715018763) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 954868679756480552) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 675614717875765256) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 891817192172601406) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 981901273039798283) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 1026930678417653814) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972287513) (lf 891787499989942280) (lf 48933972287513) (lf 48933972287513)) (lf 3178773)) (node (node (lf 1279038238836817932) (lf 954857684640038936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575609) (lf 1117002666804592712) (lf 12953575609) (lf 12953575609)) (node (lf 14832836817) (lf 6125057704176870785044) (lf 14832836817) (lf 14832836817)) (lf 3359043))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 7822320292945868685340) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 1103489673596534846) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040730801) (lf 7674737332057157451802) (lf 16040730801) (lf 16040730801))) (node (node (lf 647185) (lf 136348770959400) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 119852807929896) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 7453223270889304653832) (lf 1728595) (lf 1728595)) (node (lf 208915397443676) (lf 972891881070067792) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5704491029) (lf 136348770959446) (lf 5704491029) (lf 5704491029)) (node (lf 12819259563) (lf 1144014369366655030) (lf 12819259563) (lf 12819259563)) (node (lf 104576584825607806998102042) (lf 6272559594774731063308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277083)) (node (node (lf 2080595991) (lf 125357210992664) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1144030862041235540) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 7305703368091958116372) (lf 130307497435301) (lf 130307497435301)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 9328459800) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 1035913683047989276) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7181295691) (lf 6493884492663606050824) (lf 7181295691) (lf 7181295691)) (node (lf 13651140118577370775602) (lf 7969786164642314584102) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1433735) (lf 981884780365135883) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 819749695953223724) (lf 12953460881) (lf 12953460881)) (node (lf 12544200349672429731908) (lf 828755799051681800) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204243271902) (lf 8191327254005001420868) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 84023517438318590189256710) (lf 126450951569419) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356211759) (lf 9150539929242110165056) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241869853) (lf 7231799293808627335180) (lf 6241869853) (lf 6241869853)) (lf 3457321)) (node (node (lf 1302685) (lf 116555346771992) (lf 1302685) (lf 1302685)) (node (lf 125907571875973) (lf 1117012562409242714) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 7674737328758622568468) (lf 131407143526567) (lf 131407143526567)) (lf 3440987))) (node (node (node (lf 40133852274697) (lf 9329000472) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 819749693805658152) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285399777292) (lf 7674512142180183867400) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8523817079) (lf 891803992664358950) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 1116998270033264704) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 1116987273641639980) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 999900281473581064) (lf 52232775720983) (lf 52232775720983)) (lf 3383707)) (node (node (lf 1261056275853246472) (lf 125354794778648) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12819292335) (lf 9371900862525073948744) (lf 12819292335) (lf 12819292335)) (node (lf 12913288357382577569822) (lf 909828289194442764) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3473717)) (node (node (lf 11476983971) (lf 139646433312792) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 1103500665089097736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598311496) (lf 747680008495218710) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 7084369465202851627036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852101) (lf 134702523826218) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538449985582) (lf 7674755344256643710998) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1663115) (lf 105562176487464) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 105560230330408) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 6493947543058389352456) (lf 14966972615) (lf 14966972615)) (node (lf 206716307046488) (lf 104465953521726) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14161240211) (lf 1117009264881107028) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 9371846809433940754486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048106303450790821912) (lf 8191264170624869285896) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3227927)) (node (node (lf 1279072873654419468) (lf 1116987273641295896) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953559217) (lf 1035944469373567060) (lf 12953559217) (lf 12953559217)) (node (lf 122060556402896) (lf 7231862348601457147924) (lf 122060556402896) (lf 122060556402896)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 8486403079600620503068) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 1103500669115629636) (lf 119310502125705) (lf 119310502125705)) (node (lf 130857723101360) (lf 7305658340891777351716) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 647199) (lf 125355869429804) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 125358956036136) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 6272640657369000624136) (lf 5839151171) (lf 5839151171)) (node (lf 1941725) (lf 7674737351848366751806) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670533) (lf 125358956437594) (lf 117108525670533) (lf 117108525670533)) (node (lf 104466222563498) (lf 1117018064128245814) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610245066955) (lf 7231790286609372577804) (lf 122610245066955) (lf 122610245066955)) (lf 3391773)) (node (node (lf 6375596055) (lf 954873077803057176) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1144034160575987798) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 882806691967041556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391829))) (node (node (node (lf 1105927) (lf 116557292929048) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 1026940572277620764) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 7453115184498247565320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007219) (lf 891813892429758502) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 1116992772206690358) (lf 1695919) (lf 1695919)) (node (lf 417827) (lf 1026926279699988524) (lf 417827) (lf 417827)) (node (lf 121510330785941) (lf 828759097586614280) (lf 121510330785941) (lf 121510330785941)) (node (lf 1148553160883421374) (lf 909835983359918150) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 819742003734659206) (lf 1144040757645852683) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956063) (lf 1026940574693539904) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810651) (lf 7453178237092054122508) (lf 1810651) (lf 1810651)) (lf 3309867)) (node (node (lf 1581201) (lf 15301525528) (lf 1581201) (lf 1581201)) (node (lf 1026930679425286276) (lf 1144040764491153510) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 7674755343157132083220) (lf 131407143297191) (lf 131407143297191)) (lf 3211615))) (node (node (node (lf 79791760605864921497911300) (lf 819740897712504843) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511141) (lf 1035922479140667432) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 5682272789415183171592) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 972878685991010346) (lf 8523800679) (lf 8523800679))) (node (node (lf 1450129) (lf 109960223178824) (lf 1450129) (lf 1450129)) (node (lf 105015777091763) (lf 125355869159468) (lf 105015777091763) (lf 105015777091763)) (node (lf 65426780905495) (lf 7305766411889671651336) (lf 65426780905495) (lf 65426780905495)) (lf 3260681)) (node (node (lf 10404368998033204142090) (lf 1144000075715018776) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 17114325151) (lf 1117002666804428872) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 7674701295563557027852) (lf 17114587355) (lf 17114587355)) (lf 3408183)) (node (node (lf 15235113123) (lf 954848888546983964) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 1103466580496564236) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133265261609034) (lf 891813891356016662) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p33753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x382385c06101861c2c41486f900fe001c10b505d85aa03827f3c0c31fce055a233c09f08cd416e03682ad01c1415e0dc809320ad416617b8fcea0af043482ac2f71ffd118e24884628e27030c38987e7101a1882824c0eb090a4122829c47d00c20eac20b83f0a0a303ac24585c920911c3e38780c2a09f027c24e84628e1f1c3c37e807e8e2b1c54061504d8d920d92825c5fd08b94126123841d0dcf018437350478e16030a822c42f094d085e10b8220a07740ec06148159062205432b504380b20502820c061046e00fc03d503f8dfa1daa81ec061008210a403e4fed8d9218827e7c0611fda1f9c3a8821f0022001c7e74fed80c21c043918fec8e931d2411143638d920d8a81dc7110f0f202c3c3475f8fce1d7a81bc10f206d40e6158863282c701ac0b1503780d6074c0b0503180d6043c818503583e20a3a819c06b206307140b047a58f161e92817c7e70e711c3638680c29fab030c7ea817aa05b0e84198502b856218ea814d019071d3f7e0f78fdea04f1a5c196502380c2039481150258d2e0cc2811c0a700fa1bf43835021821a05527ddc06d1f75407e22d8bcc84a70254129501d85820e3a7adc069009a3d6a80dc3a106350ffe037849307660ffa7f8c09901ea0a047f85019903e1e4280bd017025a04cc526501793ae04dc4bd5015855a08aa809c69b20231adc40e8831105d1d5e4088756a01f01a40268faaa01b01ac08781628bdb185c2f6500b897614642a98fa08de71bcc3e24fbb855a3eea804c6770d351f5641887d4a00f19f434d82f9047a0e22802c71f0eb9207e410881ea0071c4c06147bf90621efa7dec0f31f7920ee41e883b1f351c6638c882b0df5400624b80e09f8b01ac0e88fc48eb320a43ac474d90321d3237ec8190df9059603581649fef019411d8ff69fff018c0618fe702b53ff604f84629ff70bb43b4cf970d3502be04c80ae8eb71d6c3b482c89ff301340434ff7807a01ea382c82b0e091d9e3b382c89e33195c35b8f1910251bde37b8f9a9fe301540554fe58e963f86415875a8e933f943a646ef80ca3fc2376c7a501861bbc38a46e18e921d4437086ed0df21e8c7f0479f8e1e030a373c0c30e161c3c37086e70df21e7c7f0cfe100fd3fd606183f10e1e3fce40c879e9fe307a41104fef875613f41fb4fed80f600140aa4feb820218fa3b4c82b0ed13fa604f849101c13f8e7f180c28e3f206438f4fe78e3e3f9640c870e9fc71c447a381548edf1bb43b74fe180120fc27dec09903523ef238dc8290e353efe03d80c31f7e1be27efc2b91fbb01b4182822a8e6f202c39b4fdb813202b27e5cfcb0e913f660db81549faf20a43a4473390561cca3cdc8290f353f56399882b0e193f4e06482d89fa303c404247218e42202c3a74fcf82aa01ec7e6c71b1f9720a437c4fc990561c627e3c6ed0ea11fee41887fa9f8b0c1c0af42178ea2030c3768712841f083c00f82169f8707a410f4fc1858a1d9e06187671f7f20a43854fbd80a602aa7ddc1ef04553ee627281469f6f19dc3668f070d313ed603783b308053ece0108fb1806a0832792c0511e493ebe36686f790761bdc416c82d0d6d3eb64cc850f13293eae07c80849f53127c2c44f098cee3c227d3c6771f4b141c34e47838c4a1b6237ac6f50f053e8e0fc81fb0cd91a8e33785250d453e8626c8f9f8f8a1a74379c6f310493e7633986c49f3719dc7c64f9985de3e5e40e877390621dca378c81f0de21e441c44f95857e0e227c9c68f0cde0c943524f918d0a0fac2804f8f8d1e19bc19286a683e707cc01b46cf8d061b3a3bec83d0ef93e3635586ce8eeb1dd41c586f10f213e2e41d883d0ee13e2617781f58d6e07d43ba4f8782a60bea40bc8170cad3e163a087c190421f023e9c7d3107a1cf27c1c68b0db11cb6379872c9f0320f43e94f7f81fe0b627bec66f0d453dee2808f798f7a1f2641e87c89eef0d041a182e904b93dd63a08f7390421dd27b8c2d7059e03827b7c1ff056e09727b6c2b304b93dae33885b90d7e13a27b4c68306b60be27b3c5091ecb12e426b4f63803a00cc1ee4f6186820d1404e81f1056a09727afc36d06813d760348f5b81f602127acc11302813d5e04f84990776119a7aacf551a4610546894f559e9a349c20c8d109ea7050401882129ea30d2c1a24f4f869e1b127a6c42b0826345a7a5c06f07fd021e03480f9010d00060048005000211fc20984f907de055c7a4c7a11e8f202c3904f4581a6036401b41f5904220ca0f9c1f303ea19b27a1c06f09320ffa7a0c06f0d461a342034f3f80d2040422380869e7b18ec32182b11e77128c0704f3981f23cde03480849e6b03e4799c069088a021a354c5270d513cc633786a89e5f19bc34586a69e5b01a407d80889e57166c362445f813e0ed422f4f29892601bc21a83b308013c9e0348493087a1002792c06901fa110c043445f8922117a791c493087a0ffa790c6b7071220bc418878e9e3f1554357845b0c163c762978f1b8d6e1f4c78cc83d10593c5e357860b08b6180a78ac6af0aaa183c789c26f1e231adc3b2881110693c3e357855508b614d2786c5df1ded3c2e25484b101c13c2634d86cd1e0f206c782c83d10753c0e33d85130d393c0608f81909dff199c33185e90bc60aec1154efd8cfa1a7277dc4c3098a00da77cc64b05d93bde0fb82b30465) (ReplayFast.packedGroup 6 0xc3621d8163061a42f22eac5d50bb619b2882c0ff22094426360863aa20f15a4362430d86060c341dfc3bf077a19b27eac09505423f527e5cfcb0441408617b90210e42087a882c05320f9423e0d790da9d33423c74c510387720f72880c39f0d8943fe0d786c4a1fb0a0c05750fb9e72071400e8160a1f318ac36b50f7855e03fc1cc82d8a1eb3f2c10f50f38df212043f550f180d6074407050ef80620502876c39b0d8943ae17a8164a1d310b403e90e78e0643963dd84a6a1c7074c0b34fc59f8a007479b50d1870a0d3486850e185620b62845c06b2115437e06d81e08c7318e436250dd85461e7a86dc6391e55436600c8fdaa1af014c7ed50cb81ea015486550d5838e0782869c38521a30b8c1a250cf86a6184c148436b86d60382866c2af03aa41e2865c281015d3cee0ea8f3aa1930e9c1f750c780ba0f7218ac5590d6d0c4618a83110cd9431624f8406a1870a642e3861c9e770af479d50c1893e101285fc3b3093e3d2a85ec4931e9542ee17687730f1e0e22374c157050f3d1c3744285850e0a1436250b987663d2a85bc3b307b942d63f587150df21e9403f90b380120fba2fdc66f0d890fce110874b0ea61e643d287f707960fcc28585faa16313f40ad50af89aa04ea856c3b3080d42ae013820ca153170c20350a78daa1622852c0551fb5428e25083b3080142860278f36a13f0e9c1f8509d872e0c9a83ec1a91fb5415e0258fdaa0a312bc321504b857a0a3625080e085130a343608288815701540798285035e02aa824c6d5057a0e12823c0f3015d408e0e881649fdf015407b8fda9fdb03dc0574fb780a602ca7a9c6b70f260e2a7a6c1af03621b121dcc3b9076e19b27a0c055050e02ba784c2ed05f220f63be87708eb70a5c13081e70eb60952190c04d1e6d02b602981a901590c6618c8665064115c60e085709073123c7f6421780ca085a3a4c0650e9120de04b9048906b0a6482846ed890a1bb2370c0670dc120ce04b904a90630a9482b482b890e3fba37bc6ab0ded20a6048902290431aac78448198cde3d0240bc0591ea5204e037907c90230164106480f8d563eda367c6ab0d9d20362168f4c8d5319bc354407f80c201fa03dc06100f50206030808080fb018403e408380c2020a303c6ad0c0d180e35686028c0b1ab430246018d5a18022ffc6ad0bfd14de35785368a671abc299452f8d5e14ba0bdc09302f5087e032821e84ab025412a417d812605f20c0c09303010fce03383f287e3019c1f840a78122029a1f7c06707dd0fde03383f687eb019c1fa417f812605fa112c06504490886032822084470194111415b80c6056a0abc06302ad0566031815882ab018c0aa4257812a095a22ec09708b91b2e35586ca8a6b1abc29a45318d5e14c2366c6ab0d99202e41088168fdf20843f7478190421e02395c8210e55201641888128ec720c43b1473f90621cfa372c8190dc91fce40c87f28fd720a48234795905220123c9c7950f251dee3ca877a8e8b1e543a2472f8f2a1cba3edc7eb0fb51f163f587c48f6f1fac3db47438fd61d0a3ffc8110ffd1fc640887f08f6b20443da4657907a195a1d8c83d07611fe641e87f88fdb20f43f6478b8f16203a3fbc78b0fed1fa63c587e88fa31e2c3e847bb8f161eea3f3c7e710191fd63f387f48e8f1f9c3a347e390161f8a3e7c80b0f9d1b8e41586e28f3320ac3cc46b790721ada417c8370d6d204e41786b68f2f20d435b46eb90661ada32bc8130cad0ec63cb83b0802f1bac00b46e98dd2005a372c6e5002d1b8e3718016a13706e415083609f8701947e14fd9821a018c7ec501580da405284cc68d0d453dbe04e8f6e9edb02747b64f5980b23d62791c06f1e4502ce04c80b28b7719c42dd4f0d80da3c32115c06d0455118604f846088cb027c232423380da08ca117c06d045d08b6036822c846301b4118425d813a0972275c67309d51006037840082cf01ac0b3408b80d2022a055c099015502c604c80b082c301ac0b045b98ce216e22e0c6710b8116f633885bc8b7f19c42df44f18ce613c2276c67309d913a633984e889df19cc277408980d20222352c66f0d491a9e33786a69e03026c780419181360642201c06f080510160378404a12f1a347be4f4387763d0a796c04f1e593cd60288f349def01b477b507180d641c263acc75032a317a3b2c8110ec93fde0758ff6a12b0d3c1455093838a059283ac06b038a41d281dc235059140860dc806505ee4082056c09901e602b22b8d03b1ffe056c2b887230f120d9281dc56f0ada40ec1b2440780de101a817c1c90b111e263f387888ea340bc3a850918d860e8a847ce6105ee38027e7c1bd1f9d1ec63c587b08e6320a4398508d8136073c83c415f80da0714184815ea11707140704fab80da013c7d55089819203342c45087882a3fd2842c2b70c651c46034804f0111030e38880c29fa3012c0348fd0a107013c79c508187420c9a83fc04f1eb941f6081849301c141ee25e8f1ea0f3040c83bc49501c10216013801f010941d60af801d1f550236028808ca0e703840158160a0e3012c7e8506f8202190a836c0951ffd41ae07f80e0a0d303fc82d50678f361be2376c061012e1bb482950658e661e72231c09f08c5412e1d5904a8e931d240614fc3853e3f0a831c10320bd41863ce87a990561ea282fc09d0556)) (q (ReplayFast.packedGroup 6 0x12141d583f720c211728ddc0ff07420b628dcc489075617341fb51b78b9a0fd28dac097090e1faa8d9c2471cd146c615281c10f3d35f623484711af946be07a8277015d46b633f86cca35703fc8d4c1c701c1469e07f91a5839203828d1cdc5084636fa8d0c4a1080920ee41d881aa33f4624070809b06894676235919b88d234fa8ccd0111df9465e2d18b3ca32b351c0b68d2ea3270c9c3535191820203cc6a2518f8bfa1d6a70bc42d0846385a8c6c5df046505ee0db810d02f5462e15782d8a15f011c857461f8bfa187a8c4c09d056a038238cc42709aa1c6403e5187820e043469847198e3204ea8c2c613015d460e37186fa9fcf018c7f3518180ba00da8bfc1e704ca094a8bec5b122f71a543365179891a17141f8516d893245b28bbc60122770d54127833ea26b0a0c07a80aea25b1afc2c985489f3b3dcc3c8495f86ce0b8c19f495b8aca1b12449c56509d11bde34786a4828b052c00e8144866b0cd44ad874301221bdc449809303350cd689d895b066a257c355882e92b73e7437bd12d0ace1bdc4ad866f226945d633385b8a2e70ad41c251718afa11828b7c523125d45b61dd8400a2d71d140ce51698c22190a8b3c6110d89459633783e586a6184c36243db87b600841f2513f9efa3e9e33085ba92af0b743bd82ec92931f14417492f8ac2130427546f78dee252229bc56f0a6d247626084ee8def1bdc40e86110faa44fc338891d0aba44d4449491d8dee207c19a895f0d5644ec375490984020bb2439c60d0c0720b43fc86028def1bdc484892f1f4e458c48e89570a3221ca8b1c3d309e13e9e19a8fa712bd3cf607f859f03923cf2497c5510ace44fc44987dd0e8a24ba8b0c2dd06b60bea497c0930122066a484c33512be19dc484892f0d39457e3cb87ff0c09250633385bb0b7201741db83dc925f143c49746f78dee25042ac891ca2bb15ac7cd49418dee25047cec55d112525067ce894109821bdc2a88123066a257c33b8873069a06242a4856b125e3c0c40e881b0ee63c148a691591f193e76091833512be024c04b88731f3a20743b987d505de195429b856f125d3e76781892e8def048c04980910dee25048af915d033a224c2b38609069a45847ce891ca2c318240498097225212ec3eb8f730f820bcc26d8201078a17044a4515d8dee25040918093012e1d048ae873ca2bf1bdc4a08123066a257c3558093012e20b4375915d9f023dcc29a915b8caa0bba37bd12d22ba44ec091833512be1aac41787430abe0cd44af809301220674449915b03121bdc2b58548a2bb048c19a895f0cee12dc260891d125e3e862858fa0a2b70d542af834d03120d0432f86c4a2b30d541a051578ac6236a8aac743105d3dae1e98f6aa29b0b6c17751498126025c89484bb22831f5c895c7c109b1255e19a895f118319dc34e484b8b5e16b401b44738982151a19ac957225a11cc4a0855f0afe212c46085490dae1b7432c8334a0bb198c2a34f1b859a4172239c4730d5e155489d8f1a918311cc3ec87ff225a44ac30688c1129219c4479c34b0d89212e23987d90ffe44b432e86630d8a1b5c89589570c1a0d2c4604473812611cc25b895710963c3c4a0484ba29211cc33186d70c5644fc42580970122025426388f308c2152a479c6630dae18ac31686db0a8a073419d91231ae111ce049809711e624748948473128144a62a9912888e711cc4499149227e236e0c485488f6718b4315914a88e723cc48e80970122156c46d84a5095e24241e484730f661f047b3892e9f4b18b407048dba27e4524479891d0ab6024c048859f0a0e4504896819b1f4a1d0436d881f0d261a2c46d8efd12b5450633889489f4b44fc8a488f3123a156c8a089410a920cd619a86c491e7452489f86731f4a1b6c1aa912d0d8a45342cf83930a0e148c479892f12b619ec8a9c69d22a340641c5514da29a224c8a48fa50dae18ac31686db227e212c04784b501c207342ae8549228225028a6d1491f4a1b5c315862d1096023c8a5c1db03ae03827d2c68b12b61a4c46d892f0ce6452489f914b112644b43628fa5227644ac36e9151095e453448487b30a1e207c77e51518c7e071c1c9914f81fe07827d2d13f22921a2c4ad869311b624bc33a87fd103e3e9425789090a1e3bf27d2c7fd103e3e942cf514d812e0244252855d08e9452e339834d225a1b128a4c093012e15ac2bf8941125e12f429b5147826e06728a2c50b225d450e3ff8796a283024c04b8535097a24ba89fc093012e15442af8565128244a448e513d86aa0e2a89dc60b12ad44e635b86450d3944de8088698a26b0d34362513385a618fa898c1f104b944be808869c8da71b4c1a0512b812e025430b912aa25b18444a4512b8c06255a894c4bb0a69449e03287a31fe63f1c3cf800d0441449604b84890fd5448e04c80f301c138c600e820c9c1f0ecc21b8f4a9bd3015c7ed4de79bce06dc7074de79bd2379c0df8e309bd306f40dc81c11bd1383e0dd81b91c1d44861d5841d223f0fc4833807ea23b070c0ed8540a237072483bc10120ed446603184fd10563d240ad51178ce2084a746c04101d6091c214807e9d173a3474884271d153a36208841b1d1944562af8191222700747ed5111822e058a2a0c5411e01443e0de82f702a9443602b80ae888f111c045510b8c6a1b122edc4f702b5) (ReplayFast.packedGroup 6 0x109c2148ee88b1b1024037858d25624acc76b8c45084e30ea76bc411083a106c76c458d8ad616326edc06f00d23d54695458d8c72167a273c4091bb63ee495692c5082e104420d92c909ce3b5c2c68ed0a593376c7dc92ad258a4afc96452cf83d2085a966c29f22fd4b26204841108364b24965d2b1187d4b2620d841d0822102436292971db14b1e20d841d082e3bc2962cfb9255a01bc6f28fb9255a165496246ef853e1bba962c06f1dce10c477552c1837a4162956cfb91bb610240378069255a4b146898d11083e4b0468152c580d210249628d2308164b0468452c580d21024209840d2582341a961c83b20114b06273929da53a4afe012801903560502956cfb90b2a4ab295ec06f00d24aee68b840d1a194ace037806917ee2fcc2068bf0a49b08d492652b180520064339867107c1139e014801909ce0f72956c06900de345469484191a593ee66ed806f00d24ab47dc85911a2a34b420792af1a153ee66ed92ad25624acc95d840b004a00647dc80691a194aee6ed92ad25624acc95cc0691a4d4ade68d846d18c14ad60c482e306814ace0348415081e4abc68352b1a55a376c03780691a224ac421092af1a054976349925c910f154c44352b1a55a01a40378d16a55b01bc9568423082216742c98ee2a55b4ab46ed52af89ca49c2956c02500323ee403792ad082e164c76452ad8b3a164c76952ab8c960bba954c81d0ee647aa6f2cde5085a10bc7744de59dc210c47724ddb80de01a46f28c731bb6375c952c42f1bb9376e6f2806900de31cc6ed8ddd086216446ec4de5a54a105c20e841b1bc637842c88de4a54b01a463d8069254907b62a1923683d707b40f58656a54f13e443252a58b26165463c841318ed092e3bb875704954a8e2078d0699d316ac2dd4cd199d23342950c2a520b117ae3b982f28bcf17ac33085e6a53f4a7c218841b1d5d4a7e755841d1d75436606390d8a53b00a400c83df22cf19c48b3529b8cee1b2a94cc60910094a5e01480190c220f7a92bc69124ad4a5606c802908c14a4e40e877305d94a46037806919de105467c511f802a001c88f528f80de01ac0348c97082a3232946c06f00d217cc1f58d16a51718442dc52898f321bea93bd27711494a1e10992858c2a1b12941c13309b941063478f7c843b410437c821d0fd542ee16e90baa50308d411b8ce4a4ff0d54191527d847605bc6cd527b990e05ac636527980da01ac0349279190605bc6c6527980da01a40b6816b18d549de48d821b11a1498e42a926310b149d649688d5043622a2939c2250e42056a938c0250032051a937c1691c0549b667b8e0702d23722935c133122549a61ad86cf24cf0e24421c793108533a611a8ce8a4cb1dcc1774e25883a3892931c21b10e14986037806d083a08fc7394883847a32c2427c883109d22ee10288baa4bf158c3624dbb9b7631b411f8da8a4bb01b4035837b05c60c8a92dc87110ba0fac432489b90aa22a40a9889aa4b308ec11b8e46a4af01bc03686250bd54956037806d24a716ac2f451d38d7a474a928cf37249f007c115524d8532085a370c6e10441492e12e924985c6491e1a58340a48b072c0b05243874e10341f7524183ca48fe15382208ec3012c3b0523d804200a401780351df613b291dc4a1080148e606680cb0daa18ca91bc3b508cd48d634986d8a4673e8c11552318a5a0602826c1c105524132917c1b7021a056a916c063037e400a915c3c30cd948a62a18f56a44f0a7c11251e9837a056a3b0c0f10111095604b85fd03d2095411082c3a3d21d4a12ac2c304aa1d848f4c78b0c390b0e16191e90c3948963369223893a0f0c23052218ffe17fa3ecc7ff0fb1487e0b0832292bf0d244af4da19b4225dc0998a489b4304b409b89d2909f213c09b885e910704b409988829b1736846d284f91b1541ce03590729c43144c0a98d5d1c4611ac71047d38fa6066a90ec0a51f09486e3458f7ca4330d2436252178c4a1a4436b52158cf21a62909c6490c96477a908c69306e21b6a907c1c72311483633b8698a41716ac2dc43d78c1e02943cb87b508f10f3e1e783d7006d3e160cf8f8509b548261ad838aa40f015c0595205998639742088e5e9f97086c7344e159f9601fa6b7c55b025e478a3c1c6910f05356e1338d6e9aaf38546ad84691aad3856235846d1c29480e34586a4a4031a3435251ff81a247f6016822aa38f0f248e351fb828e06ca8fcc559225d47962af91e4a3ef04cc8fac2ef0ef6209c34e48c38c16230a8f9c099003602740168213052147c604c809d051e0a2430a91cca3df148427451d1869e026404e82d323a147b616e812d05dd47ae16e82eea3d31f9c801516ba2d61ada8f3c205115d479604f809b0afe152a443c4bb09b1218e04f809b0ac24762429c853025a04dc431485390a604cc4434f878d123e1a8f1c4b90a1a13627bcc55b0d12054c286812f0a063de426c51e188b618128efc4d923bb0bbc8edc77b0f8d4766260854ca3af006c016820ca3ab033c0158166a3a7445c14851d18c260a3a890c4852241473e14891cd803600b41095143a28618028e5c6f309b1472625d912ba2561baa8e3c94909ad471615981f70459470e21482451549470615691bc84db1dcc402826d05e507f60fe81ff0cd946fe04a8297200546f60f7822c9fdb3fb41a98fdaa0c3))) (q (q (ReplayFast.packedGroup 6 0x495434a839d0655246e014801907c2246c92a86a10a51246e03680691a3a246c2e4859d1995246e099891a9a3b01a42ce8d269a2b0e54321487b834a141c02f840900de01b4014801907ba0f7c291886524b621e427e84ff0bce495430b869110f633de3658f070d39329e0f2924c98cb329c0d2840900be105420b92b100d200a400c83df18ca031c00c90d9015e077430a90aa994f017c94a8415082e01a42358d20991b150c0c845978b2e1b12623c20d0b7d21263108395109131163df84d6834b017c6ed805f034a139c0b4859510ca13f402f841d08363bd20d2c4e7034a017c0b592a6834b017c6ed81a500be01a42ca8dd71a510696034805f09ce048c0d28d090816348c2cd859509e234a427e926a834b017c20484e7024616346ed806917ee03540638e37252e347496a85951e5634a495984fd03c206947458ca68b1b139c034858d188a311c0b4816b19e9311e622805f00d601a4644841b1c093116273858d00d2017c0358c451912105c2ce926e988b01a42c684e702d21674623458d8b1a01a46228c47a52233ca622c58d00be01a42ce859519ea33dc27a886490d31d1c103458d80be107420b806f253e167475c456d837e13f40ab405f8ada1634037805f1d5e10bc2ce8ea88adb1634273806b00de017c6ff8169255a3aac2ca8c8d1d59017e2c684e700de311c2b6805f1d2210c4749405f8ada3454273858d10d205a40758123081201bc036805f1bca38dc73984311cee3b7c14c8ff70df216546228eea9ce705a4075806f00da017c73a8edd05323fdc37c8595188a3b9a71bc0290032386696d845e988b06fc8da486980de01ac622456d89ce16342ce8c4701aa031c037806d00be38640b48107108a3afc1cb81e10b26064c760842f1ce63a3c771829901d63fdc0df86f90e361cc43f581570ada05f443481891c6d3b060b4806f00da017c73b8ee51d263bac14c80ed1fee06fc8794ebf9c3201bc0368ebf1cee3b947498ec1053203b411d92c09d7f01bc036842f24c239cc7478ebf053203ac9604e1980de01ac70c4d158b1a01bc7dc859d2519311e87f8c471a2943fe204806f21fe167494b928da58a108c2148ee4a1ff102403792d09a2b01bc09184090052006487f8de51f72436c1ee83df0b3613ac33385bb04fe345287fc5990742035c06a80c703c21b141a991baa157035406381e10b3243fa623c40900de4ac46238429187538760638019015d386670c842f1c39345600c90aa991b13dc432458d80de01a42738cef251a1632424c6c70709163603780692596344c2ce806b191a1634083884919ff0774198484980da01bc0348cc700d6323406a80c70b26078468a83a1072e16740df8ce119fe344414c80ef05ee12044248ffea59701a4037806b191a05ac432528d80d201bc9658d11251a203468952db925e0f7296bc043032a04ea96ac029003215941ee528d80d201bc9658d1100d632346778bf325aa054c0a885990b2634542c692d90d8a184c240806d00de01a466392d7251a0a641538ce10c6a3462946d2dd00da01bc0348cc701ae017c013879f0e9a4a3496d52dd81ae01bc0348027012a4b6e12e8cd8a5af031c0378069003203a40578c5ca51b07a414f8fc3251a08922c6c4090052006429183dd0b194b56965859925aa01bc0348cef17e64b5c36292d9873a0cc296bc40900de01a496b92971a054b5e1e2858ca5ab148c42f840900de01a4014801907ba0f2468152d39efa198c27552cb80d201bc0358c8d0b2a167468a84f71a254ae633384ee915318dc2f3458d80de01a42c692b91a0516366db8d0d0816349a273c8a909ce1634951c06f00d24a8c681859d257334442108d16a54701a4951859d1b6e3432951c59d081e102c95c4db7882a4a8a454cdb70852108c454858d00de16747724db79152139c0378db7258b3b142178ecaa55f18449054dd789fa2192454c41d082e1044273858d0b3a3b52273c58d09ce102401480191bae0f7427288a9082e10742ce8de0915301a4204802900320f74272806b18ce31f427e8523126a17d445452a58f260e226ebc06f00d236dc9578c739bae4a9463952bf83463f6a957d2af0b194af61a68190a53b1dec1794e8b8a9614b44924db78b3a1632638cc6f1b82105c6e2458d8b1a102401480250032159c2b283dd18e205246db4dd58cf61a72638c02500320524037806918e231cc2138dce98e3106c2068c709b6f01bc0348c791bb210446ea458d89ce16342b5859e8b1b102495e858d0822107420d92cb1db2378c94b92bf1e55163695e806f00da163473a84311ced163695e806f00d61634622ce1b086238722c6c58d257a10240378c451b6e4a747454c45a57a08ec27392c518893e667cc869a988b10240378dd9188a4afc36292d1a52e3ee27f3c0eb04760a643f58fe70df2001403d52c589ee22a295ec4e700de01a495e8d1300d6324c27e806d199a16346728d2b047a22a295ed2c5257e102495e929708124af495886c4a57b01bc03492bd259310642128d02a58b01bc03492c4a5670e74362458d80de01a42c692b3258b31cc63c841918f94ace2c692b3083a106c6f152b380de37642188ddc8b1b4afc2c652ada55a106c20b8eb6a55b3aac2168ea88b1b16342734ddb80de01a49638f551bb6104c6934fb99f723b1c2188eca9f73) (ReplayFast.packedGroup 6 0xdec9b3c6930db5240e127936526ba11544818bb1175a2e7498286ab0d02182c5d586b722be180c3bd85a10ca6185c9908baf225e0bbc283850f1d1e12bc2af859e92070d2c481931b8abe17ea982c60b26354bb6283850b0a2a157c2cf84af16f9240e9ae809f0abe4c149b385070b3e040424884af12064bb29b3d3610d5a4d9c09b8a6d14aa182c97253678d5a4d9c5e2860b097244aa9b3c6ad2426182c897536197c22f0c7d08a6aa60b4c149b0517d85c645f29b2c3bb26c7126423053618a9219ac923530586764c129afc44900a211429aec56303124c12869c19121a549ae93586daa6b712ec25c8bb8a6b30b8c1bc833ea6af0b7494953558bea17bc5615353a6321a72948c09f006e0504948535181ba0e129a7c34f0bf5243602f890c91cb017c472515186b64542481c05f12054d360198021028d4d2e09182eea68f27dc0998519268d4d2609982eea65b00a49965029a0521a72805c13320154d1e909900aa68b0cc460c53438d060d6c36653418cfa1a6a996c0d908cd205635685a30cf22054996533f8fb214d2963c82d22be3e04963533d87860ed42dc41ff83fe07c42dd533b8a1614545be5339863a4cde0e5811703214cd634e9333903a1dcc3df915aa663195426c47758eea47aa997c6ab25ed4cb640e869aa65719dc92687fca5572014375881d1ee64aac34d532986aa4c9e0bc9246a64b16ac9905155a2aa067a4a4c94909b54c8e11a85d0a6431a342f1531f8ee20bb298ec21b05f925fe09b813312fd4c6e2d1915ea63317ac40e4de58d1643e2406cde510194c5e97a84daa62b04dc531530fa61e43e24b6c137026625b27d0c4b91f411f5e7b987d6a627008410953118db64c3e32c86c4a61b127431f42d185a20a4a41dc83b0d39173e1f585cea617168c30c8606a613149c2cf4fa1826e3e82983c3eb1bb14c162a4865d11e53e8633d8fa0a60704dc97c52a9a5523bf28a8d1511df94c0635b915f0ef6194c17752ff9ee60bba97ec1c303c14bee0e180e0a5f31bac7b991eaa5ef201440e9008a2bf1ab48af4f759eea0bca440c05f11014bd68ed82f2a5e7017c47e52f1856e18f2977c68b0db54bb612c818d01c1456e8ad84d8a2d704dc8b552eb8d564ba633b912ea5cf404434f52e58cf644ba301c6ad0c054b8e1948c2ca43b156c90e4f858ab63e121ebc55d07ad3f560dc8fd4a3a71ae48e952e181f2022a7e5c5f11f9546c603291b0a5bf12042bc5119837e446296ec2a106c9408615290208ddb03b437650578cd2415a756c4a51d594b5e0e181a6a4a3042496b4fb9855a49426dbc41d1b6d3b5e76b8fb8a46306ec91845db837e176a8c2c0f7230946de24691b6a3570abc8d54f7989723de288ac567222914de25e8536a48b0a841294833890a20ca415c067105520a601d8828a3df15948f74e258ac238927fbc1f91fed32360e78c8ca31b045c922504985764632367c35b0d9d07560ea90489fdb03dc7f651498aa6452287ec0f721f93d7e1a48f5e9187183c4614541839e1502956c27d1acd38ae3098d671c56033405880af258a00842324e2b8c26359c7fe8461258a00840594d67a5464b440574d639c56358c04880970c261844956820f1acd4ab6308861325594b567fe846109824a461da84ee91b73ff423083c111b5358e9488e2b012202543098611041e4ab46b152d1803e008494fc25d01be1182948c6131bae4a7c96880df056e11841dd9290a5a3375c12e803508c2127424c92918d5a182404b80950bce4a4419a52cb8d7e1b5c36e866306761522716c5cd0dc138ae71580f31c594b1e32885349c5b184c30880af00aa02c49568093012e068c7164e2ba58e033423080350042184c95180b30c22085471552c78c2602c4057801f0042015423080df04ba38aa962c6c10d7e4b060c492b18a9219ac1a24e2b8126025430892ad034638aa956c8ad040a22f2953c6bf24b54a8e06580cd04ba00d4230529f8c22253294bc4a3056e0382948c5a322bd4a3e24f8e0ea4df3dd4177526b8cca0cfa379c6f31e05498609182f2a4b714842cf524d903e1a6a712c1891c4948fe0f7822aa44f0b8c18d511f8266478a87fc6631ef943ce260889286e30dc491a50d9855a08c2855c031003a084a82bc341068e0d2c7b74ff7860208ba7b6c1ef045d3d8633485e89eab19ac18f4f198742319277ac0f701611b8688f86e09dd707a49134ee780b20522771c56509d51a16342867b0d022fa2760c69508053afe2b7907a9d5b105c9464eab8d2a16ac2f14de59bca3d52748c34504ea3d82406cde51a4e20346954e8f96de04dc51e4de5a58e3792745c1e5054a087a739c0f120ad38de2af8e25898215226edc38506920d126ebc1f71ed934a65028205142d347630982d8834f069c2af819098cb03fc0f082d907cb159c1f2492d855a08b248dcf4f03c121ee0458087019a16360108f4a89c70b7478c41a58b9a48fa02fc06b09c6069402f858d08361074713458d80d601a46498419192d138e2ce81a509c601ac034928f1921138e02f81a500d6105c71241a580be16342088417083a138c76a859d0349163627192a30349139e2a984bb09ad138e63281a50b1a017c273887b02d23474271806d00d2167466585c90b2624b427e8d2489c7102494b81690812246c29184e3256200a400c86c507be)) (q (ReplayFast.packedGroup 6 0x152433186daa2bf0b7434386568b9f168c30c85ce9f2b1adc3c9877b05da194c16d915f0bfe093c30b833f0c820d547ca502ba056190a81cd0390c854c461718695063d1cae3c8872b02ed4c3e099896e981334a41078da118114b069ab8efc98130bcc3bd86b7028a302268acf9d05e5240e8ee911e83ff240c0ff92c1261e4df49888d1514914e3e34586d69a2b240c0ff92c126fa4c445d6936926ca11549b0860b0d5a485c22a8bab175e157468a5361a42e182c3568aeb17562c942ae80a50d0e20bc3db9360a6fb311c9be531183fe4c3c9888a6b08aa4da49879217271e182c90b86ad14d229b42ac8d14a71f182c271c6ad14d2289c2ac85a30d0e0b7437584e3225e3dcc26782eea61f158c1a6930f11b54c460ff92c126d2240c98881370ab64e040c98aff167a02948f5929f0ef6118435b8033004202cc0a48bfca5db04dc2ad92ed26394c4648181ff26d21154988860b0d5a156c35b882f0ef61edc09b855b26e2029423b83c923d62cfc58b938d8d164e1e2938f7ca6e347ac56c53118c161ab409b855b0d6e1dec8f5931d0a162cba960c349262134562d187970d161ffc29dc6d70c2e17fa0ffc9030a76154468a81ff25824dc429d855914914dc62ae853a9a2b19c4623921926f914ee0ff92c1120614ec68a8a510d562934508860d26ca11543cb87ff23f6292c5248c4708c2124424e93089a2b240c9b8853b175a240c9b8853b03fe240c22a9365271a182c3568bb1105e1e5c3db87ff23f62bac9c3834908aa2ebc5d585fb014a1a3429e84750d4a0d0c2528d14a70f115430586ad0f2e1ffc8fd8805107e4d945d78bab16aa19bc94f846107820f0c8be9321270e2c929c6c60b176219dc575938b8d5a20bc3db80a526c311dc23a84a526c14e2630b914ca6c30f14402881d225e1a6c283842508922dba8a6c2bf0c8114ee0ff92c11206453429d937114d514ee4819371120607fc960914d26c2182c356936508aa1e5c3ff938912be0d245378a6d23f619bc2fd8a690a7614f43468345068619a41b492330bd14e26356860b0f2e1ffc402883f26ca11545378a3314da47ec337929f14d2118434683c1078645f42f18a27270f185c9a15361a5824d829bbc2dd05d94d86356860b26c24dda960c563069a4b028a6c90326e2240c8a69381026e4d9422a8aff014a2f8c355882f0f6e1f1423b8475078a0f242528b8b08922f0c28384b909b148ae1e0922aa6ff4a7435b514d920645349b8cc4726e14dee3cb87ff23f54c2667485e70c823aac7dd514d83fe240c8a65305895e4c228b5c3490bf5453630581370d5a1adc3bd930522d61b0c29e914d068945ae9bd86ad0c1602948b58179256215241a483c126fb4a7c230537b826e1ab430587970ffe20bc3e286b70ef611545818b0123f64dd457e53058abe182c98286ad0d6e1d1498dc137014a067a982cb030cee1ab43059301a25e141c28a859f095e2b8a623c0350042311a94fc0df019a4dea8fdc5a30c3217fa4abd1090c7a0ab408182d88bdb12bc31d41ff92064a7c0ff85ed0aa2255c2ae8a4917db4a7c9688d6723f5255e2ac85ec90e70d340c485490cba1b122f6c5ed12064a7c0ff8bad1bae093c9b284550d5a2bac98288731756185c2f3460392ae1ada2f6d37d0c062fb4481929f03fe375c9b285ed14d5180e2b18189243219742a445ed849e11542af92190cba196432d85490312182c98286030bda29a25f6d37d12064a7c0ff92d1032605245f6930106924c6c5f05301849e115435681370c164c025f6c45526fe4e0409b855f17d94cd61a482e306ce0d025f6d2190cba2fb42a486b702f24cd29c0c60f15fd4dfe09b824f0d5a182c417915f0f8a194426c85070a2a14642af859f095e27128fdc34d031247ea9bec90325464df4230803525e3097415592f0a6fb037c9bdc2d926194d767888270a53f00c4019929ea33f029441787b708ed07fe96881ff006a311e1e183b5188d07fe23081ff1e89240e9ae89030ab2467a9b9c55d149d4db62ae8a2ea33f15749b686711491240e1a5809f26ba240c9be919f0bf614f41a183450cd20ba4171937326f637949bf537ba6fa4dec1c25373819203742308021076a3f6c14885b90425242616e8908a33f467c9c0937317594e069ae919f0696240c9bd938126da19c45aa53859e42185c9c1c2bf0c794dfe23080291e36448c147519f92064d749bf919f26da19c4535519fa6ba0d2c9be855f26da4ac432f8671031a0cfc09b919f17c14dfe1a5935d12064dec9bf938126da19c451953818d5a0d2c9b6865f067e182c1aa8f52a6ff1ab41a589030abe4ac40bc81370c161adc99ac7450331467e98e85070a1614542cf8491095e12d447f919ea63b484c99a4a35a63a28d29bec0cb01be0b34230828f00423f6a9bdc2d326f30a2c14780551fb603dc321477586b61dd29bbd12f0cee29ba9bad0970a0e456a481c90326e719c49b64f979f2e1a629b8c46126df124424e863aa67b4cf4230536d8abe23ca986c49126194dae264818f0a914d862858a54a6230db498886db0a7a48963328f5e967712442304903849e4d741a5845512064da49128b3aa6071de43bd87c50d6e193426d4b3ba42e2cec9b08bac96772cec9828baa96771ab4982860b14d24c0c59d52258cde1a2c97785fb0dae0cdc29d9224a6d3) (q (ReplayFast.packedGroup 6 0x167c248846308c213041da8892a65704b43ba5291855a18f22a2c1ff0ce6027c2a2926fa65a15947fe846501be037401a803300420f041da926f252213bc1a681a10d8a184c12e92a71eee434433290f88b671a542d9866ca643375c19f52a7868a0d0494ac2b504b949be2b281dd25213b2635f863a988f048c7c44bbf86960ce2401c6770cf62efa3cbc42b084a106476245458f2e07fc6e785450ce6158490c86111c4a29b22a2c79703fe13042b08549031a373c3399219226618445f2855d098215842a486732432184494a86130c1205e49b584551602029440191fb17ba151459f89f1105f0b74096926f0339200e40188010e8a1edc76447979b9e4a9c0ff86730ac2486430892950c2618249b58e25105e4c8433b856109821ab433984550dd61e5c7b987ff23f629a42a28c47144d4c8626085610a9206343399219226618447128a6e905f373c95381ff105e19cc2b092190c224a543098609098215240bc936b0d5a11543cb86b70f6a1d1499593210a8a3b2456c53218d5a19cc90c86090f2e1ffc8fd86b70e8a1ed4308861326414cae3758f730cee311e8f58c47225d4c867648afc905f13042b08549031a19cc90c91330c22184c30481790d5a11544178b02a54f07fc26085610a92063433992192266184494a861326d638942ae9159254e15145378677260a141c51382dd0d3a20743b99394a60b158426084e9125e4bfe1da805b07bd4a9e3048e2508aa29bc51e8a690bde4cac8fd529f824647aa8acc4af254d44ce1b693709f3744bc375864b25fd373e0ff8e25098215842a4818d26d63e6a417c82f014a1d0c3db8dce9f373e6c2308035005200849484f9b819a0782764c0a51b9f11dc0ce83c5024613ba623c1230a0e13aa271cf9b02f245620ffc1ff08ca3b242718611188d138e2718dcf1759402e308863a9b9f07fc6e7900b0c223ff42328491093a44cc62350bb8cca17a2805cdcf09c607fc7fe846501be124424e8035006638ac12e860b01ba0d2435681dd03220d1416d8ba50aaa1bac7b98da105dd38ae30991328de31bc434d4dcf83fe118c7fe80df019a12745f6c63b1a3a19025f5c2e3068d236e1ad90ba8ceb12f45d144e383fe138c30888da89c72fac0ff8e2b09c62fac0ff8ffd21f219d45e78be1201627ba271cbeb1b9e07fc94f8bed0ce21844271834b11e63ff4232856701ba43e4986803307860ed433281911d2216fa94fc1ff1c552fb60ff846317d63ff423280df006a3b2412e8beca09f12ec5dec4b917792fb624e90f90cea199422a863b0d7e1b042cf83450a0e05e42ac860b0d5a2fb2764c1ff1ffa127423186130c75138e30884e29c5737947fe4dcf83fe0db482786dc97db20bc40287db103a44a434e8bd097d707fc7ab8bed0c223ff4232849d006600841e183b517d64c1499081471c56373c5e78bc317b62e2c1e4856f07d63b226e7c46507863ff424e8f5726420ed46e7813313e538ae0ff8bed17d6119401080331ffa12441e1849d1eae4c8435f861301be00d412e861101ba38ac3608609013e11549ba9393028e0ce40d981790ab21ab4417882d0fb61fe489491fb17992fae5f681ff1ffa124435f86110c124a7c2cf850717d62f3c5f0855325d54a7e2ac81ff17da182435f86c10c2638ac3088ffd09224e2c356859f0a0e037c232803504ba0084019849d01ba027c22a882f0fb64a7c9c9c1dd03223ddc1cc8640a53f0ce40a381b302f244a494f8bd0a7173ff4248845526eb1ab42cf850717a6154c25d882f0f8a1f6c26c9129024604dc0bc81b314dd4d1e09984d897d72f645f58553268d3be63bd8ef8a6df183441753618cf244ba980c6190cfe1b2a94fc60b25d5434e099931c9f2b008479b4dcf978e2f7c5c783eb0792373a5f6c1ff11b74dbc7fe433983220ce2271cc47253e119a19cd0d3068507fe22a81ff0d721afc309861126ca138c5f693690672236c5d68a4926c22eba5f6c4e303fe18445d681ff0c262fb42718f950c2229227dcc4fd1a913e567dc81ff0c262fb427186110d82182422a86ad15d62ebc2ae86eb1ee63e545aa9393164a4bb66d091ea9f2b1ab42ae882d0ff202943cb87b508ea12947ca92cb840a2ac27dcc4e303fe184430986091f714b1640e812d0bd53ee69b2845517622bac33b855d2715302607d8fb889c707fc30886bf0d72302419c88db09c629ac9768be089c707fc60488db0d7e1ae419c93010c2229b494a809f09c5236e35f92c511b6127496544e3a6d2485c308860909c64b143d992caa6e34a5430986c1013e1b74935849d0c5a4a8c07043398d164bbc6f286d708c2488c1e08549067219b2980c55b0d5a07fc60486110c2618243758f7326ea04dc9b49370981307fc308861317da302453586110c2618242ad8be315fe0294355813722a947768ee84dc981307fc308861317da4c042ac860918114e5e16e93959a520bb2980d30103fe18249ba537d8fea1e8a9bac0a5026e15643569154a60307fc3098bed26fa1ab435f86110c122c0c50b85590dd63dcc41787c5026e4c049ba8b00a603156433b9300a6fb11549be539385c6257c1b3868f064a375c18d537d8d5a1844309860916064df457e5391803e40529bec55926f5151634a809f266a257c2a292d103fa45f401b4bed8d7e2fb496253058d7e4c129abc18d06fe) (ReplayFast.packedGroup 6 0x2b3a0c3c18728c552b606f94aca7e7184495793f319d152ce02880869fa7036c7e954b199be4382a57c6110b7552b606682d89c6300c471854ab80ba16e2a54c3b5006d529e0838156a94b0b4c14954a38c7a52862569492a93f0f742d685baa93b33d4743823b1cc9526e308867129330d341b554978cce1532a29c68528a5525615c822ca9270af431941838306071409051618d064582a34c40f1a252ef62b184c9030e45c42b194690a9211840c38f448ceb19d45de8ba8a4ab199492a82e8a923017c5a888a2a91f17c457245eb8bd61b32a46c695290619b2a45c60b176d522601e807ca4b3183c1394b95972a17c45554b5196a232cc92c8e3c849308141245487863e521608d866ca9070b94a414cdf819603343194b5196a2337aa41c2e7006d52063198640a8ff017c451547d857608b2a01c677280509561538254a8f7036c3194cf78cee33da7f3c0651fcd2d461208235198526f65a889bca8f333e4a3bce89047639a27c8c4bd0ade3e42a3ac5691df600dc09e84ea99bf394c92c8cdea8e7016c0a354718f022102a37c5670bf5044e08981150cd951b634685e8a8d70b9c18d51f9a3f2394c11f8cdea8d3158c2a3546791ea519644f85f111e13e2e7c59342a8c713242a4545f86624f025e5c679179547e611e824719852d5e28591f886d7159c362436986d20daa4dec9bd16ad2d465a8850b16a214644da4b5d96ba142c28c89dc9747517c285851913c52d465a8851313652d764e885131735272e5d189cb0a2e14345bf49bd96ba14344de54618a1e2bd2574c5150a36273a4cccae90a1614644cc4ae995d2144c4cb545f9742144c4eb533ba6762dcc2878ba0a8bb2d1c2878b5097472e8c4ec851116e9272e4e5850913c9516e5778af70a1a267a700c1531c014d7e228935f1e6d15169ff8544a8b31554375545783121532a28c34d09820624953803528a15156807844aa8a719fc5e454518ace38948b8d1710a9944b60c4912ca89f0cc418c544d819603241c2544b8b3e160c8a55449895e1142a23c1531c0951162aa912ea8870dec3c154418d561ab45db543f86b60e22a1ec3270d494ee600d8147277150ee2bf9156a87321049a154378d1e4e1aa1ac68d270d50ce2aa8559175150c61be862d0db14ed62c186dca7631ecc36b4675897619d2623c37d276a0cfa3ecc56909d517fe16e91990a0e311c27545338bfe1f64299527f8d5a15549d84531829a49fa271c56f103a206c3ea8f0509c614c241dc67710754c861bd8693264150be304921890170b74341880aa85b1d8c3c7542b8c4a485c31e90cd0c7550a63568602a0330e2c80c8f02a84f476c26d515985de4564281532185c64c849135425864e480a9a4c2dd26914cc63758f890f824cc26fdc1691bf5508e34093e69f173e2c9bb54218d5e1ab45e74f9d9f3a0bbaa0fc7730e51507610d85d0a8373e0c25192eea83312749158466a82f1f642ff428d80de0a32a0ad377040a2b128ecc56903124762a09c2051549504609992f8a81f266c0a98af0a3271a2c8c953818c164e02a06cb2513a6054c5ce540b877e101aa04c2b704b9501e15d9232a80b0174106536f8d5a4dbaa01c69d1e0e1b32a00c11b02c54ffe24d8ffca7fb05e49ea53fb9f921e729fcc01f0062051a9fbc65527554fd6823805703654fce02e8fb19f620f729f8cdd727df0c1419f5173868a45cc1a053ed8cfe2dea9f5c031006a132a481c133120549a61609268a7d307bc2f453e7900a20fc3654f7786da3dda9f2c49b08c14f8e1e48f668a7715ac29d53e18c5612ac31d53df8a32434a8a2c67b22894f763088ce8a7b70f149ecc6110b814f5e307860b15d9411e82381b2a7ab12ec78753d3803e00d41ee517b8ce216ac8bd4bd98d5a2f629dbd1390ef64edc17653d18ad64c029e7d3cf0bde17c455053cf96e217d455953cd8d5e1ab45d34b278cfa19e459353cb85ba19f417c53c985820e229e3c05f10b94f1604d802327794f0e174833e9f9f38147328cf51d0e371c74e82a505ee05a40758fce968b19dc33e867916894f060b08318a77f3ff424d849d271d4ef61a08343013a0ba29ddc09b013a0d0a174c2e905d600da9dcc09b013206ca7bbc343068202743328f76a44b48949d94bd78d5e1ab45eb5139904e44e29dbc64f0c9644ba7bbc36d1eee0d0c9dac2b70db13dbe19f8f6f0cd94ece1b686daa76320b47c08f0ea75f0ed423051ad8ce20ba42d7866c9613182c3078b08a2ef168c30c917723594e8625b865527414eb630885faa4cf499c366521f86ce0b8c90f53ab840a0bb29d4c56f25354e9e2f485e5274b12847a553a3a6860d6c93353a1a69613ba9cfc2011ff52f6635586af17b14e76171837b06814e6e171837b067d4e661029376a7271e3c1c752ff8b5616f2937c26705e545663b987ca9f370ed42324dcf9f36191432791f483ff027c0ff86731b9e49ba899d3190d3d373e0ff84c10ac2373c291916f0b3e224c257933d25fd373e0ff86730ac213042a4818d1c4a15146e792192266456433985612432184453586730ac2486430893050a0e19cc2b092190c1218449c95395825a4d4a9c9cbe317c21aac33b938b8aba44ba9bacadb23da26729b8c61311e54dae3a087451ee61adc32782eea67b1844996c491267917ae2f5883e8a8b07fc2a285650a46))))) (q (q (q (ReplayFast.packedGroup 6 0x27c04e8cd719e218942fe8cfa99ab027404d8c9d190a3374657c82b20ca48c2630c099195e315c077859d18c132be07380e90b3a338a62ac62501a200b47ee85e697e73154657826719a922be4578bf312a532d606980cf0b11317606880cf013a026c1828dda97e702645f980d1019e006c04e802d1fca3e4c1098cb518ba31941444c5d8132317404e8cd904ca518c44c824319c13f962e180d1005a08ac663801b2b02027466c8239259a3f9437752cd813a336404c92cd18b922be068801b005a560c4575589805e006c1f1845b2b0f218c4a25585805e006c25784512abe113268ccd190b8e331aac1c22d198e08e4ac0c21319694c9606980d12436425c3194d0f813a336404f8d0f1a3217f44b0932512b1092e12582f0aaff184c2fd557d8d5a182c2ae8804824f0b8409382ee9d933b242cf557b8ce655e64d2813712d540fe81f82ca8ed319f43b493768f9b1e6c3e6557783124cd2833d06729f155d637c807aaae703b4937557183e25412ab7c133149d3cf635d86b91e79559e721863a9e7b12bc79e905093cb559c338866f2ada04cc4f2556d8a32277aab5c4b30c8555a6314863caacf19c43398b9caacb25cc09b89cea67f1a5419145338a66116c78b8651267d14ce305845b0aaa14caa0ec68728393e0e308900b1f0618f2ab1d51121b218f2ab0ce691c120bdc74f4f6f8392070c912433d867a15047b747ed85ba1a1c10d93ab0ba21fb43b854cb8ab63e2229fc67306a6441a1e0c3c10a7e119aa43c31b063e0744a4381609ef70db41d14e5987ce3dea187c30f045504f60298037027a02ca725c6150b75390e25194ca99a319c47a68615221932f67218cd11979390e721823b046e392a721ce4304823962aafc3e30a420f7aaaec2df05dd556e33985610d893e0e9c790cd1f05556635f86c3051d03c602580f0aaaf016c2744f7b9eca12e47bd5555822204542a455538ad213baaa8ce970b92396aaa7cbc913ea14345d9554d854a088a716c48d1c59552e072807ea413124c2024e89a412393c74482351cd1482690482430472394a904ce47047a38f2421c84324115526080859eaa8f156c40255458a463df2aa1c021011155061028ad8a3fb47f40705531807e54c2a9fc247010554f601f807caa7708c4116830b1f4554e601d80a6aa6f04340ab4de1821a05f20f6c49b03d937766f084171bb954d62958190858b40fc162553387be00cc0a05531848201eaa97c4f90a3954b621a83feaa5700ec03e552989224eba4cfc0a5133d549600e9524aa4f029453f552580660f7a7e0c095052e09847e055239cbe0bdc74b444781fa111aa90c1f7056608aaa8fc23101b60592a8ec04d028d490624c83bb080d1fde2e392410ea61fdc2fc551ba24e0fc4a8cc00f002a085aa8bc24518d554561da93e4a12b018c03282fc9333184c84a428785fa26640318286aa27157c2bf8548aa230aec118526582664992a87c1370ab64c72a86c6250bc520f641e9376aa1716ac9ee92af1f66542602e93a7044e0832a2dc565095e496a365c6790c321b2a1e1c6670a9215341e193e493330be417e81bd02ad1f7e4cc945a8aeb15d40be87330fbd38ae30b8e2aaa0f1574997550580ba52a2a6ec50b29ba2302a3bc07123f251daa81c5cd0b8e3aba387c0610e1d530e0be94c300f954067fb8407281600d4185822ea9ff122c92154fd88fe13e492154fb813a0acc07054f9890a0eac1f750bf886a42fa38cc03d0e3153de0db815687270e4c36250b1837e42c23d3c7bf0f4d53d673282f71d3953ce075807ea9b70d54a6d54f18312455e33583408da71994331818922ae0d34369545f86aa517aa77c18929db0d341a054eb80be23faa74d381225d539e09b91eaa9cb12e428054e388223b52a70c55b09b951c69a194711ed1460e037806d1cbe13f47334d95a30601fa633cd8d00d601a46ca823f18cd472e8e58698a9bf184c169863ca9bb20743df8f64a9b701bc036806b0d2a52fc3348322a8db16ac037806d28d9536630a92b9a57216fa905c61107a6482a0fec2b703fa492aa6bc5df28f94b760dc92dca8af158ca2b41878ac6061a104c61504110876032821c8ae3018c2b84839855220e27f1c0631fc549f611b927ca727011420c83a709aa0f2a937c423008201f2135d26f0d6209ac1369392a4df2014375878f1ee649bc1c754d58b623d2aa69c04d011118c634886310db15346308942b0f054f8e2ac93e2a99f016c1ee500182024002623c6d9056e311c1a1811d032140e60ef9038a99b04b48fa4fa58c563e9287cc58321f1532e15891a6a0730dd41b980e099eb40e431d42d19b8e33d40b48e04815302a416854c98136027c2a654699dae3424a348d2aa98f18a432054c58cc6199409053c5869a026c04e80cf01a243449e240f181e202ba2d6c5ad07a216e25a9c5550ab22d4aa4fd49f0b812d365a68619169d530e39986faa8a719dca2945dd8bba19b2a60c4bb09b552fe34a85e8841316bc10485baa97b16bca574bcb806e06149de46858d0a2f2aa5dd1711c6d52e62f88b4ca8bb17c45bd4e87a8ba142c28a8b489d03393c6bd82651d0139fe30894989cfb0f4426184ee9c8b026c04e83449ab739f46ad8e449af339fc74382631af152de66f8640a953027ca5454b5809e021aa31c0c501a20b62567c5f50bde) (ReplayFast.packedGroup 6 0x184c4158965107a185c43a88630abe152c49089370ad61564a11487581a2033c017802b003602749e28bbe907b184c011802f0c7612bc85e482b81a600bc312863b095e3d2a343c22b0bc9180e01180d3005e101a22ec6650cd2178a1c8c1691b79043620e928c8047008c1c8810d019e031422e86f705fe39141a681e08b2f165c321445d99f60e461c8810d064d0e4606780d1021a027404d9203070a1a943328346821b033c0688f93013a026c671836d1bb6199445440e7847e091c1228e3a81470d4c8f84023814622dc1228247047e0344062801b013a00b404d80e700462fac22e82d9041a38ec1828e468047028c45b823f048a039c06980d1019e008c062801b005a47f419494771c7a347416c82130d0e21d466c40e781364cd4671836d11c20d544b282dd0d063c22051c0a301ce04341c886110c051eb61718e448c07034c04e809b17d605fca49863c88bb027404d845c8723039c06880c5013a026c1c882d908bb0b8c7a8439181ce026c99a410d8146006c01693dd041a028c08691d10ce203440678c64821b19c406780c50132027430893dd23ae556414783531235039e05180e701a603440678023018a47f443a87ac81cf180c05180e701a2031400d809d005a026c16c861119c60e441a2820d0cd216ea073c60308ba027404d810d19b20db47a8839501ce1994352895c821b028c30a845d01a60344343943d0d16043431980e71a1d1a1e04c809d11c2257445b868704360b7466c834b06aa0a4417c82011079180e22e80a30c0622bc441836d105522be04c809d0c2a1ec2415c01b005a083441594251189220e441860301a2033c04e809b070a376c073866512ba22a61cb86a49107180c05180d1005a08ac43ac0d1019e027404d92530f5e1a446ed482b813202743f0cbf30fc2314c1308c568fc3098c1328cb08c071f8405189610d5a238404e809b068e0d0c66c866b0cd21b04361834d118a53242dd88950c1a251410085570c051f8605187e125de486c30885910c851f8605180d301a21f8431986110c79039e06880d30c6600b411980e71a311f8606886110fc1039e2e480e68fc316ac34685e9247e33a23d8c34b051d1ebe3328f608f5b179c04e809b068e415c85d47ab8abe1532051c45d01451b46ac3892088bb031400d8f3682ff027404d837b17d5028e0bf80a3115e034400d809d005a026c1718f51042a252c2e488bf23ce08b4656430f910632b20bfc0a3115e033c015801b005a05fc07385c911ba21d40b388b304260c3c0a982391901039e06880d30c6603440168233013e332404e80e719a617144ac430f8b9224c20bfc17f0b92252a0bfc02b019e0344016823302fe059c641417f81a200b411986c702fe333c49584f90b2633320bfc09b193606dc04f8cc907561214017801b09fa14b42bd87e11fe60fbc204840f07be3312086c0d1005a08cc067802b021a1a2c4ae8167126e17242e28c8319a613f43688cce821b199406880cf013a026c6ed834681cf32fc2fe8cd281470344067809d0136315405180e70cca1a546ed40e788ba05fc07380a318aa170c45780d1019e031400d809d005a026c08686691bb60c3c84b8f930d4a084c62e8f5105b231843d584fd12551eae04f808f0136347c6548cbb199e339c24281b7194d0c3e04f894512c224dc27e845b1a3d043605180d1005a17a418785e901463154086445d8146315404f809b0abe153433186670cd617a4086cc5d0d4a254a073c09f013200bc00d80e7021a313c647817f10c611b4645958507c105fe62a8cb4821b028c62a80d3019e027c015809b02ce1624189855f292e52fa073c0a3013e027404d80e7193a336c6428cdd0a5a05fa073c10d01cd05fe067802b02ce027c04d8695060e0c4ca5f86670a9e1a944a2410d819e00ac0b040e7915e325407382a3052e3264643809f191e0264627846b0c6e3242073c09f191e0eac04d8c7f091614b404c8c4f0b86023c086845d08da039cac48c8a821b06ec245882b19221eac7f983f709ea167464940e78d1a027c6478099189e00bc00d846d19160f7c35183e2814731542e188af00ce027c04c808f005e006c04e809b11ee33ec8ea8c59021a379c0738c7f189e321464a8c8f0a5a0a8424583ab105632440518833193211b49928c8b08820f7a051c2a10a5a1ebc3d687b10ebe1cdc38a923102fe028c00892449057019c0749086821b32d404f809d0136157c2a6866b068d039e67d91d518b2170c04c802b013a026c0738c6319523374150810d0f3a3f84399917f02f632ec0c98195208631ea086c09f1a3e0eac242802f00360fc4204840f07be342a073c68d0b86027c017801b013a122c27e80e719b60a8408683f707ea0e9c2048d052a8a0f82086c09b013e328c04e8cdb0132317c3ce8fe10e6645fc0bd8cb70326205c63a40e78b86026404d882b0f3a1ccc45480e718a2043491848a9813a026c64e810d19a9039e2e1882b1fe6122c0de8067011e026c1508fdd0f3e039c0748c9f194a47fc4544c59813e340404c8c590d1a00bc00d94352a8a0f842368cfc9fbb043465748f791ee33ee04d809d17d523de47b8ce3065123de62a8965013a026c5f588e119e2338c47b4cf186b633aa671c09d0136335a62acc550f05336604e809b06960d0a66bc3490685315662a920312c2)) (q (ReplayFast.packedGroup 6 0x30d425091aa912306a449848298ce219cc61983db2386308a383c6710ce654f4937840907b6308a053c2d31296224405382d505a6097c41481930cde19cc198814511d62322053c8ef01da2244457803f0cde0b54169825f0662252c47b80a70e0e1bf403f8245186523de33783310ce6064c0f08145119205a40e28c0e91df2244457803f0cde19cc169825f11de0cc44a58c2b01ca30cc122954b0df61c140538193028a259446448ef912219bc33982d505a6097c198894b1052064c4778145119123be6018829032623ae0ca92fd182922be47582d3129623dc47588ef04ea22bc169892108e224fe337895291ef23ac4778275115e19c433988f7127d25960b789598b3a30b249fc8eb05a624fc4a5c66f0662300a49fc8eb11de09d4457866f05a624fc4a5846d12a70cc4611494b8cde0cc4614493f8cde2cec1988c2a9263014c0a449218ce219cc47bc05d07c523be16988e091d70b4c14088e18cde4d1244cc2a7047e1c2a38cc6710d7a0b543098f1b20be02648e747098cde0b4c19887191132007416a870901ca41f46014709804a00ac4708f1b0e32226433890ab183200fc12f8033003a11ec3388673028a44140c98c03095a029c61587090f76129c204842307c2308a470c8990ce242ac60c803f0e32043c6078025005600c432c865f0ce60b3412f80dd028a064c8d581a9063a3084601822b01ca029c60e8707046e0bdc3a68e8a8e33009401580310cb2197c337865d05aa0b341698331119223bc4758121181e1c640708183039a0c74610822b2af60bdc60e471991320b4c33783310ce242ac60c8719185a1674019801d0ce623841f08c23238630ca475c117038a00940158f1b08f60b4c3378331182a226438c8c2d0b3a30ac0768061020a1aec32c86bd05aa0b3447548ef91320b4c337833111921c64616859d185603b40308105004a00ac35d86590d7a0b541668169181e045c84581c5182a11ec475c1e10b26064c9d881b304ee307c8688fd51841238644c80710066007433886730c2623841f1844c91c3128431d48dd8cde4b8a464c66f0662302a38cc8990ce242ac012802b0cbe19bc339865d05aa0b341698719095a03840c1833118663064605824502de22fe4c3813712cd1c6628381050066007435d859f03921c6245bc0ed21d11c66338866f0ce60cc40f08c2b1816064c076816f0e320f8c6114899803a0b5416988989153128420348a78a162de244ccf371165224616a8409113222dc4538891189230f4621841d011a2fd2448c8b7114e22446208c3b0832107461f844717e122462048890914f229c45b8899081219c433983db1879229e45388b7081222a41ff8bf0915322fc218889905a622a245fc8b7081219c433983db188122de33782d3066222dc2148c32916f0b4c45388b38cde0cc45f748af806a00848e948a98cde0cc4616859d1855229e204882a9133102444c8421084620ac5fc4899881219c433983db08123104217882b17e12246338867307b5187e151861e911b22347278e69046e33e2446c88d047e08e4659488d9c7a091466148839ea2073419f487592f204cc525452fa3f251e223ac4bb228214ba187cdbb061e31f411d8db0861f11d411e8c6a81cf32f443a80e7061d21d665e8243048a08e4660486f8d024fb242dc4170816343242bc0fb011920f62108ee0905703ec04547b7803e00d41f047ad8c1649fa368c67b16ad1a1e33386632a1918e625c850b09b10e3609b94ca868715742aa888c842b04b46e740cf87a645d48f740a38aca14848b14023819e031441581e1069a027404d8343019e031441581e10ace00ac9dc809d01a2026c8688355014619cc1b586350c72006c3db91cd042a411c09182bf00461eb472282db0cca1b5c2c986d11f3a0e3210ac099013a433a051c0cf018a20ac0f087b7003600b434380a304291a1e3db882b013a0264144883d02461a1c011869701320cc449f88ef117e1abc2aa91e704d6359241ec09d01320a2406780c5105607842b387b7004600bc00d809b208e1b04828864307be16742788857107a17d44824857a04a008a41ec09d01320a2448288571132229c28b8d7890571edc00d802d013647440ee82151056338c99a83971079210e2908ee2907b0344062801b005a3cdc1158b51107920ae00d802b03ba05048e887b701320e844378891105622fa41ec01b0056050404c887d10ae2264415c12d014a34ea3dbc6710c221edc671834907323cac32147b78c2219c406780c529320782368c0cf0056059c04f809911d6216c71088c88d0f1a1c06780c503c2026c04f855f0a9a19ac3db4687805e006c0ee91e52789180e42186ce88ef116c30594170a5d11d611f82471b510ce613282631b35008e01180d3005e0ce47a59435080d0ce601180d3005e11dc19c89450abe53247a5866b095e442472243398046180c41e88c508ee1a1c368809d12c20344067802f0056006c295845b10564f1423a8339121e12bc884482b905618444a9468781a200b404d93350f6e1994334868688ef1b4423b47b786923912368c5590aaa1b4223bc6030c4a185c43a896088eb182c017801b278a2254052936f0f6e11d4210847690eb259430586ad126e1a0443a8ebf128921d604f809b0abe152c2b593e6907b180c4b0860b0d5a008c04f809b23a2) (q (ReplayFast.packedGroup 6 0x176e1f9808529ad15e66a683f31a3234f469781bd0092351c27b848f07e6346469e86c90552188440487e30af10fce69a8d4b01f20fcc6a685db1a7241fc0458d33081208e43fb45db9a9608f407c808b210610243fb8d3287e734d46a580f90bee34e41f98d410bb6022c841843927b230ba1f9cd4b047a01246a383e71a8a3c9469f83a70832172414c80f91e6e420c01c8d3303ca0fca024cd4b01f2111c04590831a8a10fc69980491a8117de6a580f90bee111c0458d45087e315c6a045f79a6a17dc46483a10732313a464c5f705ea351c0348d4b0046390c6a482b101f23dfc31b825f1a8a315c6a084a10bb646ac654908b1a6e34f40e18d2f03d234c427b88c88bef351c0348d4b0046390c6a482b120ea34bc27b85f71efe18dc12f8d4518ae350425085db235632a469b8d3d038607a417b88c91a61313e87d8318809301241f38c4e9a3334ec15c8305249e3ce2687c409085210041d98d3e8bb7128407c8069013a483c15b8d3d01c2422c15281c9038634bc6a482f7230e176c3918fc7127e079410f82391a95176e2ed8d47087e021c01093a49a03008c2e485c71a82412c6a64cfd8b86339c6a282b31a6e0ab469c82bb1a9a018c14a91bf0fce18843648cfb8b2a3522673c2b31a6e02541568d3905763534031829501be036c07784830e2a1c343c587330c3a18842fe86c70d92350c6a485890a56150c6989187030100460de806305ee33743cf8fff0e9a00441124cdd801600349394cdb852a0ab41578d351a7a07a417b8cd9844a1c8491742558912095266acd2f062634f2669c29704c20b22667c119290933266a192411a8133061ca81d4997f0a5c1308252997b13f40fd4cbb8f3630947868ef71a82170c1fa841d1a9532de2418d44996b34ec7ef8d3299633c8c6a24cad8046352a654c06901f60382651c417083635142c88d46993f0254150879e993b02dc05f847f08fa12042418d411a8635246a6809f2482390c4b48d3899370a6414f8d3920c634da64cc0b7017e464407f847f08fa12042418d391a82350c6a48d4d12d2490264ac3bb1e4532461dc9180991f34ec645c3091a5d321608b816098ff34bc63dd18d1a6131d62058d3f00a210240434c6387e231862e48d4a91ef06fc0dd88f71a5d310e07c9191189a3144120803f18b107ee0b38d2e810b07bc69981fb010930be69b8d331a720a241308c4283f707ec0fb8d370402033407d8d390512098461784391a9616f4621c24314f930be01a8f4a8e0f071c63245f7874234ea024c3a718a211fc01185f7185e172469a82bb00920fbc621849d0e0d310e07c80692116038469781c91f71012602484691886350a62ec2450486313462b8d3898871e9438187a30fea314462c8c4d0bee315c24e8d39188617e262cc0ed00fd310e2e28d4d0b9234d415d806d0f4a1c0c7f9802308fe019c0778e8d1886313407c80e1036a071c3cf829b1a7930be61783f098af0f9c6a38f351a7e17dc03480231c8611a40ff8d428bef0f9c6a38f351a7e0e9c6288d4d0fe617148bc8d390f461fd42fb8697205a34ea1f3c0f907ce12942838c570892022a62bc0511e71315607784a698a3105c209840b189a313e6a38f351a7d312615b849d08c23ff401a853d26e20972621c0931a62025c6a180951a6e2fec3f985c91a9a34d424e8ffd1bae14f49b84c3d84c240ea61dc3091a7530d62e28d3f081e45e4617d37d0bf130b69c88088985719ac3318bfb0b861714a058d408783126c1e04c29aa4230961828d3a98473d0c6a04c218872023219bc33706663a4260fc095259d305611e8d4a981f03bc153823b082e38b2605c1c91a91300e9148d4297f3171c11e8bef17eb02540498bf39a6e2fc619d8d3097df0a6403282170ece078c0f4825f252a34da44cc5c713ca22625dfc1c1037235242a18d3096af35142e1829913ca1c2c23f8483090235046a689691a912796001800d1c2925a62e181c9093e01bc2ef8d351a960a6411e80230c52446c0708d4501f2313421789971a8625a47a14997812e11f4385496981f2164c22983b327c92596697919520b1254e697831302cd252e6a587f38fe6091c1218c4d127f420c69947f381de105423f87f30f72129a3f9c5c5082a1fcc2fc4921891a488c6a648f7a22234c2477c1b502c923ae2e683a7091a0fda46ec8dd1a12105c76848dd8816104469148c9a48a401491748838696220a459c8b304ca09846a948b39a9e098c6f748af92fe276a448c891025a04cc5084891932e04dc4b44719a33a374a384c7091bbe11b46a2470988e21c1e2348d42814f0b4c05388b30cde0b4c38483290e0e224446e470785a619bc384832920ea303c3838c0b00d2279427c84f7184a30bc0e487188e1319bc169833105a61c2461688919e6a111c7e8894b127e11c461547098e0e302c034870913ca40cc32c865f181e0c7427c84f7038e30946178719893e1c62383c7090e0d20a625094d70bbe00d420347078ce65472053c66f05a60cc40538277013222bc3848673059a0b4c44888c9183e40cc60788eb0e0e12bc414470782d200fc35d8c2b01da1c1c616859f116e469c23f806f184923ae0b4803f08f612b461580ed116e30b4383c0610b2630bc24088eb0df21c1a475cc2f037e041c04a871b0fd6529c2b682a1053e0a8c8c18c251842) (ReplayFast.packedGroup 6 0x302e2fe8d36805b00c403a81fb0906072c2e1803500c6302c0168d3503ee34dc04a82a320061f9c30e85fd26c6350a016cc0b005a009c03a8c4f012a025c69b8d43055612648354c4f854e018c24181cb03c601d43cf90030e9a1f9c11282f71a7634f41578848981700b401381bf037a352469e849f2355232615384fd0b9a336241cc483091a12246a28d411a86027c40942a1854234da418c42f1a951fde24182a90f3d1f8e69e81bd1a5e06e463d478b80ea05823b3c23b29e500263a98fd70f4a1be41f8800901010fce0af8d3a861b0254130876682b303f4045414d9f8e3baa03ac075189a0534204830d1a8203740648c0a80eb053403a8d45061a350406e842d084634746a3414d80ea35140a6830d1a8211f43f1414d80ea35140e5814d02b234d40da83f30386071c6268d311a7a024c152870b07cf08fc6a541cb81da26220a6c5c3061a35040a68c4d039610e469f830d1a82490403a870883970c346a080dd080905362e1830d1a8201d46a280dd03960534200916d076607368ce8d42839705643fb8d34829b170c0ac8d3507ce351c0a68d4b047e073400181ca87cf0c346a081591a6a06d421b8d4b1a7e08fc020870f012e313a186c78b00ea351423f81591a6a0fcc0e181c9038e31346988d491a7a03b427e883080eb26246a581591a6a08fc0e281c3038e34bc6988d3d05ee01d41f390210e463d1c0038fc70dfe20e42e1954c80eb0c340758d3900ea18dc6a6430d9a02056469a823f036a0c346a085c9083a546c3fbc2a5038e34f2186c1591a6a08fc68081b517f631746a180971a321fdc03a814d1a9a071c69e88c91a5e4e94019830d1a75232615282f70e92170c8d047f798ba350c04b81591a6a08fc0e48d491a0206d406e87f71a9a07346a388c9207a34767078d3e9193056469a8065036a1be446491b4839b056469a823f0392352421881cc9a3331746a1809702b234d411f81c91a923404204843b1a8e05340e6c0830df21bf438d91b11a7a07440e68d2f1a6213dc8c394f698bb056469a823f1a0206d47a18409087610d469f8041113235340e588c9853223220e5c14d02b234d403281b51f7e024c69881cb039a317244cc23f054e2262680c0dd0392352424584871a82350c1dd846098bb259469e4c4fa482350a61ac6bf0c8530ae075898980923132165c29d059520e603d808101da10a420e8d451a7e3ca46a043e7838a070c6978fd91a6105660ac80db07ce34ea0acc04902b107e66128d3c82b307e46a68d2f189a01d40ac41f99a5e036c0fc822b29ae0bd46a08049189a34ec0e181c9038e461c6a48d3d21621c743928fe10f4a20e40f181ef03ee34cc69b924504be09848dd8d38907308b4a6b85c31a82352c245841d18ad05660e38d3d039235240e18d311312036c0fc822d045605642e182f51a9a3f6439187e7107107e60e381c303f207dc1a34c0b8b1a02224c4c9891a5e032406d8c0b189a3cdc00f8c3b0455302e4c48d2f01b634ec6158309247d262606d8c0b05ea0124626898900ea01e46a68c2b038607240f791bd230e3524a6b85c31a8242c427e848b0e4a1e941fa4c0b8192036c115801f03de3cdc6158c4c9313352c62681b501b62fec0e482451a9234cc69d923f06120c1418082f5061634bc69e81c31a62461c7ec871d0e461ccc3c49231030241346a1852b283235320acc0db045a352ca6b8d4104560bd42e181b5019226246058c4d083a07246a4848b187634bc27e8c571e920562605cf371e6a013c97f898a9313351c60594d71a8213d44c44c2b9a6609146a5414d838a465203acd4b1a76036c0a68d3500ea34bc1f3c30907cd2aae2468483091235046a28d4308763d0a0a6c5c7047e05343c5c1c51a5d053615381c9038e352469e82f704461d4c3c5883880eb071c69e81c91a921b242478d3b029a465430b8063189e03b403b8d451a961b746158c35100e3fcc62b8075155610ec6a04c5789fa0fd2627c1c71a7a0aa40e48d490d92123c0e18d31012606d406d80c30e2a1e1c3c586210b8608c48e282f525ba34da61ac1c71a7a0aa40e48d490d92123c3108c2b81ba036c5fd85c3185654ea617c00f1a6e0fdc2e191c49853548404a8d36919318dc69c480985ea08aa3fbc061054e171c10b87eb000e55d23f2c06f004603848c4829505720abc69b8d351a7207a468082210ea61e2c86185fd0fc74d946a146df88f6124c6a2842f01da129a2fbc0ed0e1d176e79b8c4c8af303fc69c443f804610fc69e8579185234da21fc29b055210fa2bcc297054610fe69c8d4d0206125c82d43e7845600c40b1408581fe422a024c43f010a35041f98d4b0092351c1f38d451e4a34fc1d38d3b21063ce400f801d02be34bc27c857928fa30d46a64579a5fe2ae221fcd3b0af234bc0428d4107e6346469e8d4b004601a48418f391a66007c1218c5d1a7235141568c090c6e111c88d822d061635346a38d490dbe3aac27c86c9178d02161f98d4b01f2021469d9083011634cc21f82431a7230241d0830b1efa0cc2042c0850af30fcc61d9074810b352c1f9806901f202146a481c90046127c07082bb20b6022c21e8640810b34bc2ed85790b860fcc68c8d3d1a9a1b240de80f90092351c27b80850fca4b7c6a2843d2a863c9a042c78907e6176c6a68d191a7a021411782f52099)))) (q (q (ReplayFast.packedGroup 6 0x3bac7e3843d0e4631348ca910e8bb31c847754317804a00ac03a906a84ab00ac012807501c20194697803117f606fc0db8d491a62447408e85d90459094e015807504a634e412a8d35062e41a22fcc8391a9a177c11645e1855a15c60188808862f094c69c82551a6a0ab40328d2f037a025403180b9006211ec24f84990942030c8018d491a8635343c387e70bfa413436482f50c46170c119425580ca34bc0de809500c602e417b825508f6127c25080c31a9235343c3904c84ab019469782f703d2094c69c81bd012a018c05c8033004a00ac03a83090eba1e143cf825706ca186c6a682b120d5094e0328d2f037a025403180b90066094c6a182551a6a0bdc18b83090f3e11f42438cfb1a890c5e23d849f094246fc6a485711a99095612a8d31023e04740328d2f037a018c0188bfb0bb20c5c06f847b093e128411991bf1a92353417a85718f12413218bcbfb04aa34c408e811f0bb21c2a129c2551a62047c08e803317f6126412985f91a69094e24c82551a62019469781bd012a018c05c8105006607a417b83090eba1e143cf825306c20d9416092291f8635243a785731e8e47a2184c74d21523baa12ac0651a5e06f40828309030214ac2f0810500ca34bc0de8309030202e404a852b0ea20c5c69a82f70ae235240318033080e170c12a89691a991d4624f84991a9214b46a143178172019469781bd00c60c5c8df87e700661d446a6870b0b863d5c6a185fd0c3932567ff8c6385ea08ba18bc03308f60c5c3a8c5df080d0c5e6a684890bc10c260328d2f037a025403180b90e6a1cdc37e80c3010a34d418b83088e7331342edce8d1a950c5e15d8d4d09063514555847b00ca00cc6a58f231e96313420491952a7d0c2623d8033004a00ac03a80e1080e177c6a684832321021639c87890ebe1cd43a681e905ee491410f82c12135019601983091a9a1d4464d80850612353415d8d3500ca0adc69b801d01960ac469c85db1f860bd418b45db8476176a032c0850612353415d8d3500ca045c69882b11a7230ac65180df012602e408280330e961d343998d190f3d1d4604283091a9a0aec69a82b71a6e07a41588d3918560af469e80df022e34c408d811901722fec2e185d51a82352c11e8d1d0ea20882184c085061234e408b82af055604641a3470b8066101a2fcc5d9080d0c262fc8d351a760c2418b45f9982a30ac2fc8d49091e1c2a49fcc2b0b9a329c49f48999132352a3fac08308123d2a2fcc0331a3e120c246848918c635146a08d430b8642f485f8c95081234fc6268d4b1d1a1c043fa85f89a3f30ac385c9891946045c69880930172021406f803300ea1c2c6a085cd21d61d22385c4071e96170c204870a9947021406f80cb022e34c405c8025005602d405f81bb0372352469e8f3b009246ac15c8d4d189a34e469a823b060e35046518e2c860f01d405dc7e51a950216012802b00ea0c1c07080bb1a9a040404293891a7133666a185c3248133260c08c3b8a56119a477cc511c5a313205dc8ef060e30ec69e811b023200cc5fd94930b8617546a080bb08c2350a05dccc90056009403a830701c2038c05d8d3501721214024919118a21b8462648ef8056009403a830701c2038c61d8d3d017634d403281171a62024c05c810500661b546a481bb08c2350c24388ee999300ac18380bb1a6a2b0666c8d4a91df030c39b9230860f0c1c0668c3b1a7a02ec69a81170236072c63d8d45092a12442a788ef1a62072c6a284911a8612546a4852d092635342f38d35039635142498d410b9a2b02477c3e7189a3f1469d4307987634f46648d3b060e23ba664ccc9093607fa664c1171a62024c05c847b017634d403280c30e6e33246a6879f1fe60334082801d1a8648c46a4849f092a35046a285cd0756414c1f88c4d08120222664c105094612746648d489a3b06e405c81050066307c68cc181090a14ac680c4671a85336603a823d047e34e46548c4c999348c46a14c9b9152350263fd19101c131ee012802b00ea038c0e580e1092e351263ac5c71a95318e2468489199130ee08b8355023200c42eec5dd068d17867ab8d428bbb491c12e40bb987602ea2ecc5d90bc219b218bc07502c90a86018822c817700c411540b981720a54018822b017202ec6a682a903f107f6150815a817702e414a8105006202ec24b84a1094612746a28d411a92350c2ee823305ea31440fe8d2f09fa42c4150cf4929f107f601880b9052a17741198bfb022e046c18b83131a7a07f415045dd817612846a0849d1a860eac2518d49092e351405c80c1020a00cc00e802500562fec2e18d4b082a0fc43ce873305d248c4199811f1a6102ee0158295004a02e4019801d00622fec17480bb045a0cce2eb85dc817700cc0158025003a0ba405c8295020a00c403a811b0992047c69784671a62350c05d85c30bbe350414f8caf214e352214fd2471bae0d1a05dc2330c660dec9258bea81730a54012802b006201d469a8299053e34e469b80b91e36097205ccd35054e353424e8d43094235041d584a31a92009463d8d45053e34dc14c8d39054a34f406080bb01720414019801d00560ba419d83331a6248c439a8ff31d2234cc0f286e5007e313463a8c6298f70a9c6a68075092e326a62ec1bf037631fa627c1611a5d1b7e2e382a7047e08843a987bb0dbd) (ReplayFast.packedGroup 6 0x1c3439981810a5642220d2c3651a72094c69a80651a5e0bdc0d2436582423534012802b00ea0ac463d906b044b04846a680651a5e06dc04980bb1a82018c05c847b093a128c24b87151a8635246a287a506c907ae0908d4d00ca34bc0db80930176350403180b91a7230ac11287150f4a07ac24e84a3092e350c6a48d4506cb0eac27e8c5107dd07ae05d8d4100ca34bc03a81211a9a34e404281eb04a634d417b8d3d06ca352427e802b004a038461581b70172024c03182250e2a1fa40198cdf0d8e15ec295852d1a010d96015802524720382112c0651a5e094c69a81eb05ee34f469c80850242353405d8d41004a00ac03a847b0916038491c8d4883d734e40d2c085185615c405d8d41004a00ac03a8364810b30ac0908d4d04a634d40328d2f036e02ec6a080b9020a00cc06f82bd056e34f469b82f7010a34642b8412184a634d40328d2f036e024c05d8d41017217342468121034a34e4615893f03d6313417b870b1a79069609080bb1a82094c69a85cd00ca34bc15582af1a6e34f40f48cdb05ee232427c81eb1a92351c0e585911a89048605d8d4104a634d42e680651a5e0414012802b00ea048407181cb01c2351424a84911a9232bc6a141218176350424682531a6a17340328d2f036e024c03180b920061c547e387a503d6048469c8c15127e06946268015000e0fdc0a98fbe8243019469782531a6a07ac69d82f71a7a02ec6a0848d036e02e4049806320061f9c09085cd00ea21220f5c0bb1a8212340328d2f036e02e404980630e2a1e948018fc704a634d42e681051fc61d241128c15002a079469c83f11a66102403c8f2d1899048605d8d41091a094c69a85cd00ca05e469781b70126018c05c8105004a00ac03a8bfd05ea0b9c09084b70ea2400c38a8fe31ffe1d247e387a509fa13fc60a82251a9234e400a81e503d641e41f887551a8a01e420a824c8ea302ec6a080651a5e0414012802b00ea038c0e580e11a8a12542488d492232350a129c03104a61d44615892d1a711d4612987510062318c2b8475181763504012802b00ea123423f8d4d1a8a0aec80042538062094c15c8c2504551c8636a90888ae302ec6a080651a5e024c0db810501723ffc27c84b19a8e13f419bc5931a91094e69e8179017635040328025005601d412982bb066e0d9623d847f18fd0cde03280bb02f2094c15d8c7b0bae34bc0db80931a82018c05c810500660074012802b006201d45fd900301861e247a385712162352425183650d8e1624264948d0455094ea62845d0bc6199c09042238926351205dc049189a088c2e180bb00ca34bc05c8033004a00ac1298d3505ee34f419b80b5037e06dc0a78d491a62127c19d91ab1a6e34e40f4823b04423f5c37c87f4866f094c69a8049189a0f9c01580651a5e02ec17b8d3d0172088c2e184b10092313438580750e4234e44098d450396307c69b833b1a62024c10b81e5066e34ca390c0b9185612c411185c30092313411d8c1f1a6e019469780bb05ee34f45f7809317e11c2e15782b51a7234dc615823b183d094e05d82f500624054a90822b1a7234dc15c8c2b04a634f2258c4b10e1634f2258c4b1189a02fc11185c301760bd40328d2f006600c417b8d350456339c658470b8962313423d8033004a00ac03a80f901c20af46a68f23196d12c623d80bb05ea01946978025005600c403a870b096246545558d4d209234d417b8d3d057a3264070470b88f602ec17a802b006201d438580cb1a96091c11f8d3920b634d2385c22b07ce34d2258c4b1016e11ec01987f4896300942588c9d1a8912c6019847b020a02fc0328d2f0df21c6c0ab8f4b017610ec6a38d4b09ee35240818d39048e12c437c8fd7016e11ec012802b00ea03843858d35057253ec69e82531a6d1c2e11185c301760194697802500ea0bdc37786239a7a462469b410380ca34bc012802b00ea040a111c0330446101a081d0cd020634f482d82f71a69186e2348c0286130cec69b422381760bd40328d2f006600c406f847b093e124c25082331a9235146a68d35037e072c20184090092226462640bb80ca34bc05c8105006602ec23d849f0932124c6a48d431a8a06fc04b81cb1ffe13dc6a38223080610dc8cd42238176127c6a480651a5e11ec0df84931a8a072c05c84991a86025c03187150f76033400e83fb011231348228d4a817700cc7a58065081202ec7a386ff009231341118d35061234e430d9195086e176e2ed8d3e8c3730aca9f8d4a8bf310ec21a91951a9640f469f4309806201d418482ad0bf1088e0248c4d01763d1c37f87231f8e102405c8255044634e405b83088447102405c83e7044601fa12ac23b0ece088e003821e817710240328d2f006601d45fd86231a7a186c05a80bf036e0c246988d390092047408f8c4d04aa34d411d8407044617548c880bb1a99088e05c8033080e170c11190e50ea5095615c82548c37188c69e840900ca34bc05c81050066009401581550092101c62685c3232a10ec6a28d4b2356072c64e861a8c4710240328d2f017204140198025037a055420385c3009231348ca843b1a8a352c64e81cb0612186e18b8d350bbf177c3204317847e27943a4430980ca34bc03180b9020a00cc18b82b1055a0abc1558d4d1a6a34f469b81bd012a0c243cf81cb1a8a3d2c21d8d4b0b8e)) (q (ReplayFast.packedGroup 6 0x8b21f8c049189a107401f847b001e01d4890807f1a861be424d879b1a920fd462b8c8f19790d961558d4d004601246268075054e0c3482f80e11a6e00243778fd70df20d946a0848d06c50d960248c4d1a1e0124626808300fe010405d8d3f232a0ecc21b8400861b0a9c0118049189a01d406f847b061a0d8c6a08813093e12646a28d491a8610bc4cb86df037607040f48d31061234f21b1c41d0dc10c360248c4d0176019215ac049189a08fc1228d35238234ca155c07505622fec78c8d3a8543014479b4253893a0ac4654422588fe102c84f42179a9a128c6a48067039611ec0f781f71a6634dc14b830d039a23da0fccd391856128424c8d4d1a8608b40f781f71a6634dc121918e839b06fc0e08cd482b7056c6a4848103964704699803f1a9610bc12281a5a1ce01fa0adc49f080e05361d983bb0399048603a9068823f003c03a84f912a5047611d82991856003c03a86fd0e9a020c12a919505ea059a082c4a5047630ac5ab41039a5e06f44b240b99a7a0e1c1b1406580ca34bc0118c2b1a72072c6a2807500e200244098d41083a16546a484fd10ca3c2c4e04065839602e46a24009989a30ac69c81cb1a8a02dc007807505620ab41558d4d1a6a34dc2e3823f0dde01946a0841d0012058405c4065989a019405dc00f0f1501960e58d451a5e019405cc59d232901966158d39055a34d41578d3d05ee08fc1588d4d0b8e0aac69b86ef1fae1be43a78f470396351405a8155000a0204204842907fe34fa00ac41d22f1004603a806d29f634dc380876f0df21e54030802301c2416c15d82b91a72353469e8c2b048e122489282cb06be187a007c0330176350400a8d31001e11ec2458485034a3522007c025005601d40078d49020600446a684a301c24644082810300223534090800f1a920474112811f1a6a02ec6a080651a5e018c05c8025005601247218c51189a34e485a814d0f461e947e3870304aa053c041414d8176350462880111a9a003c6a4822509460054698803329f20692082c0111a9a047c69a800f1a92009401580491c86313411d8d3880230534081800f1a92009400a8d31020a34e48468d45044a0194697811f1a6a047405c80bb1a8217340088d3d005601248d3839918a2313424d94ad236e08dc6a187a31a661f9c13a8c0b0c390536081800f1a92009400a8d31020a34e48468d450176350408f8d35023a02e402488ee820b02ec6a0811f1a6a003c6a48103004a00ac024911b189a303c6a24103844a047c69a80bb1a82019469780b903f2040c10b8d4d0b9a004469e82af056a34e469b8c1512961bbc6a287530f4a46e44758d4308be34fa081c0df044a047c69a800f1a9202ec6a080651a5e041405a81cb1856351469c810305620aac0ad8d4d1a6e1c8c2e6814c842f089408f8d3500ca34bc05c8105057a0adc69e8d37037a0bdc83641f9844a047c69a800f1a92005469880651a5e02e408285431a86025c0fc82171a9a0af469e81bd20a9085e0fc80151a62003c6a485431a8614ac112811f1a6a02ec6a080651a5e02e42e6801120c234f42fe82b51a6d07e606f8225001e35240328d2f020a02d40e58c2b1a8a34e408182b10556056c6a68d370e3a1ea410b41a5834a350a08fc11f03f20ab469c8c2b00ca34bc15c8d3d037a33f210bc0151a6202ec6a0852b0a8620cc6a141f980ca34bc0078d490176350410b811f055a34e461580651a5e0ae469e81bd056634dc04a80b9020a00c464a411f844a047c05d8d4100ca34bc08280310092313420b82a10b860fd43d08f4704560bd48f481f8844b003c6a480bb1a820194697821789f2164c6a341eb893606962a18466823f003c6a480250056446c6a2411d804a00ac03a80e30396038424a8d44801f00c40d28d35001e0ae440481a51a6a003c15c80651a5e06fc05d8d4109fa005469880b9020a04747ff809506110476018811c801f069469a80311a7a07ac0078c2b1a720ab408ec7510b8608b2007cd3d023e02ec6a0810500ca34bc0f590b10e4a1e9438f81a51a6a06fc27e80151a62047403180b900623ffc64f800f1a6e0fdc15985c3024208cc6a6831d0d261b2449d411f8176350408280651a5e07ac85887250f4a1c7c0d28d35037e13f403180b9023e3ffc64f8c2e823f0054698811f17f630ac69c82ad2a76170c3a841eb834a34d42f08d3918560bd40328d2f037e00c41178cfd045506960328d2f034a0bdc1128d3c834b069469c80bb1a8207ac6a685cd042e019469781bf09fa02e4082875119ba3ffa112c1a51a7202ec6a081eb1a9a173410b856b00ea0bd469d8395070a4e3c1974217817635040328d2f020a0aac1578d371a7a0bdc2ec90b083d7069469c80651a5e06fc05d8d4109fa005469880b9020a01d41588c7b02423ffc17b8d3d073203fc0c281e0824300546988033012e04846a141a5931230ac0328d2f037e02ec6a084fd017208ec042cc610109048624e818f08cd0216893951907ed005605d8d4100ca34bc03180b9012606dc1298d3506ca34e40f58c2b0b8602146a484fd09161c543d28c5707ee102400a83a7042e34fc11d94b3189902161b281eb04a601940bc94c50176350404284851a8624842f44085824235340d28d3d0daa00ac1b28d39010a009403a8c2b044a03840328d2f036e024c03180b9020a) (q (ReplayFast.packedGroup 6 0x350408e8f4b023a040c05c8d410092313400480051a6a08ec61584991a86025c20185c300222fbc69e412180ca351408180b91a8200240028d3505320124626823b1856018404a81e9183e46fc3cf85c30ebe1bf40828d3f076604748b6923b1a8635342fe8256823b01246268009000a34d411d80651a8a1bf40828d3f01723504204843702390416020842318b1019608180b91a8201bc00480051a6a0a640248c4d047630ac0308075092601946a5802301c20adc69b8095020a1e7c60f86fd0b863a347948d3e820b019405c8d4100de124c03a8d4b0046038415e87e280cb048405c8d4102be04146a18d4d01723504249807500de072c03291891a6e17f40028d350206002414c8049189a08ec16186ee839704146a1809701723504249810300de00240028d3505320124626823b185601d40e58c1f0022188a0e5c0b91a8204840afc5c3241100460818009000a34d414c8049189a08ec615800f00ea00443a4406580ca34f2090cd4d0172350424981030012001469a82990092313411d8c2b00ea102421d811d1132352c3b588070b8e1f94165862106be34f2082c005017235040048d4d020a34f40818d35009231346158121081222645df8f56824302e461141058172350424981030092313400480051a6a08ec1834103817235040378009000a34d414c8049189a08ec615807508f602ec0828103232a34f48c48d37024235140af81cb1a9a3ca469f804100f61be46a58fd70b8e1bba090c1211a9200240028d35053230ac0248c4d047602ec08281031a7a02e46a0806f090611f46a68d43013e3cea0e5c07501723504037815f1a9a12246a1847b0012001469a829918560124626823b017604140818d3d231234dc2e186ef1e863f5c37c85f882bf04846a48009000a34d414c8c2b0092313411d80bb020a040c69e80b91a8201bc6568f3a824300240028d35053230ac0248c4d047602ec08281031a7a02e46a0806f00ea120424784871a8a35346a182bd1fd1041605c8d4100de01d45558d4d020a352424084871a8a350c21d8fe90c5245b2082caab1a9a02fc05c8d41001230ac9478d3f020a351421d8969234104160248c4d017e02e46a08009000a34d423e84231a86041492040b9824202fc05c414f85ea003c03a814f03f5056e007807502a2313a090c0051a6a31840248c4d001208ec14c8c2b06c6352a05cc0b91a8a00240028d3505320124626823b185604842e18d4b06c6122c67d41218172351400480051a6a01246268d4b0b920cd441a8cfa817300240028d3505320124626823b1856105c23f8c610dc100e603087eb0f3e1c3c85a86f90e9a001c0418153043d004617b8c4e800b001415d8009229a00140048049189a004405c8295056634dc15c8d3d081230ac0248c4d001e00e409086f9010634ec2ce815f2329048604a8c2b0092313403087eb00cb070467d4039857635342478cfa802300141598d37057635340048c2b009231346a58247002234cc3ad8cd30bfa1dac6a186fd2a523a3469f4011801200146a58049189a091c14a80df00da30ac00781ef0022541469f8e8d0e021dbc164825f1f661182008c1ef001201246268247000a0acc69b82bb1a9a0a5406f80d100da003c6a185fd00223a3469f805d006e0ecc6a0841d154d00160368075000a35147f48d4300ca00e46a040b9848e352a032c0051a8a01b403a849300c900e60028d4500da01d401c8d49092a019665680e0807300146a2806d1a9600240248c4d00ea008c07084971a9a171414e8c5d106d00160368009057e012462680751a96008c123842f01c200e40fc8d410fe6353410b84a3093a08cc6a48d4305ea073464784fd03fa53e400287a50e0600b201ccd4b0012129415f80390bbe350201cc5c308f60124626842f00121fcc6a6849d1a86414c7f987b918a9002669c80091a9500b620b8c58802b08dc0f2803f18b2081c3a3870080130124626800f00ea008c00485c3056a005469a812123820fcc699803f005a35042e2841d1a9a01fc24e84a30df2350c6a4879b29f234ec27e8c8b197900b60248c4d02b6088a00ac009004601d42e385c91a9a3504158828c80130124626800900da34d411f88b1001201bc036806b0f5e005434a831f01ae01d45fd8f18802b34ec004801500de01b42f380d700ea33041ca9217070900560248c4d00da34d411f806f1a8201ac0328d3d054a040c1b1847f0b3a3512004c049189a01d45fd8009047e34d469d82ad1e3100261558d4d00460124626807506ca005469a85e7054e0c3482f80e11a6e002415780950dde34f43a68fd70df200b404180bb1a5e46540de82f715560c5a016c049189a10a42188d3f1a8e4a3c55591b11a9100561b282ab1a9a008c0248c4d001e01d482d847b005a350422e80391a8a124424a843f1a86352400a8fbb1a660fc40b38064802b012462683ab002a1e843c38097083a0ab403a8bfb05ea07343738065062602e463240398092313420e8023001e2fec0e583f11a663eec0f78695192234fc11280410f4a1c0c62c402d88f60ab4011800f00ea204c1fe8d4507fe00e47a2822700590ffe0248c4d055a008c03a88131a8a10bc0e581a486cb008c0248c4d00ea0d9469a8121055a470469983f307e23504409815b1a890fce0248c4d001e0fcc03243f79f46) (ReplayFast.packedGroup 6 0x1b5a164cd0708d63412161cd571c250ad605088b31bda099c6fc42b38142098c6ad42ab877e3d2a153c0cb21bd0a6655883c915490a36238846d1d85095e43a8137025a275212ac0f30161089624584f507de088e3e6851c816f1e7437d83ef016e01f210fc24501024a241e5421d854a08dc2fb421780b201540d94207a10a524c19f41fd8c162f8a007c34f001d07ee088819083f304440e1819083ef04b40b8941f23d507a63078af883c7127491b41d586da506a0e6d33512be0d9c08b91c50645072e30982d30c85056e401867b0cf224945dd892729a22ee20aac34b051504862ad8120829f4af419f414d8c26190a090c12f2255047e019802102810476099812d148d041604f849b2349040e36083a281c7380c6e2816919e5031616880c51b1e05bc64440c582da05ac63740c18cc619ac18e40bb85a60e8a05cc8dd0846344a042d18d0639020e16e94cc80ff183c8cf407b8c1e02942ae935c80eb199c9454065897a138a024c1f5273100e648493dc80230b74932881d1e05003e309955a801b0d343399106801719a4330831a80130af48d4400783de47041079405255d001602b94a88007000c00280ff1a720a6c69e82971a6e0a746a682991a6a030405d8d2f009231340038d4100121be465d811f0961002600280ff1a72001c6a08003053634f414c8d35188632d2003c003053634f414b8d37053a353414c8d35184a3c32001c005018e000c64e91908007000c69a800b1a760c1484e4003809231340018d3303ca0014071800b0022001c37c8fd7043e00243ac80391a7232fc69b8221017634bc5fa833b043a06dc6984009800634cc0f28011000e1be47eb821f001600140718049189a01840a78bf50fd5001e0018d330092313401f80110176001407180cd00f646548c88105005a003469f4003802200140638049189a003c001919100ca1be40828d3f000e1d4c3a68fc70f4a002404a80971a6e55c46a140098092313400280bb1a5e46440828d3f232a038c030879f245a056c6a4928f1a82105c859802c800f004400280bb1a5e012462680032322019437c81051a7e017400380ff1a72002c8ca80e30442087c2e1814f02a600246a58d4117f2053421b923b1a99001e0248c4d020a34fc00280c7018a003c0f18007006e00b41d98d4080cb002c0248c4d017634bc0018011000a038c0308fd717ea1fac0a781b71f862fca001c011000a038c01c8d3900fe0e1c81f8011000a038c0248c4d00f601d4001806480ff00e469c8011001602ec6978005009231345fa8065036e06fc6988d49232201d437c8fd700fe35046078d4d03aa0bd47e1830880ff001405d8d2f232206fc6a481b71a62004406680c7018a003c03f861b1a7d01fe02e83b3006e078c11085c3215901d600280bb1a5e46440df8d4901c60124626926f010634fc628842d1a824a3c6a34065807234e400880bb1a5e001407180cd0092313403087eb0f3e3efc7f386f90e9a001c041822108120fac2e184051a81004600280cd01960314560400d9c1e3502005c0050af2002c0248c4d001a090411d80851a6607bc69a400d800a038c0248c4d00c202ec6978d3d037a00343cf874d0fd61be406680651a7e004469a82f725421d2412a80750b8601cc01690ad1a8100460058049189a004401f8d3303de0014065822a8023002c05d8d2f1a7a06f40248c4d00c20014071800d0fd61be40659191247e01fc699400d801634f405d8d2f000a032c063800f012a025c0068d371a86004469981f12a0a34fc04280650df23f5c05c923f1a6902e617b821e810b00140658049189a08ec1158d3480cb00140248c4d020a4642008c00b017634bc69e8049189a09040088d3505ee2272008cc29001734f400280111a6a01940428d3f2322003c04a8d3703ee025c6a18005018e5414699800b00060bd405d8d2f037a038c0668049189a00e469c80b9232a01fc37c871b1c1e3504858833680ff01246268241000a038c418807e817305547e69530810b00142bc8065012e350c04a8d37000a038c0248c4d010a1c043b78d4b048e0b2412f92a2810b012439c4065817634bc0de800501c6012462680610fd61be403a803900ca176c69c4075a3220012032c0bb1a5e06f40248c4d000a038c06380c5001e2fec01c8d391a760c0418580651a6600fc12088310e1d01960f78c90807303fc0024011817634bc69e81bd000a038c0248c4d00220f9c950401185ea02ec6978d3d037a001407180cd009231348ca919101fe34e411d80111a7e383c6a084170072000c00690f50ecd0046020810508461c3c37c800d1fae087a004c00501c60212002c0b91a820044002849f18ba3522002c0110092313405d8d2f037e352400285932329001605c8d410092313400480051a6a08ec00880bb1a5e06f469e807500de462469b82991856019437c87011fae1dbc37782c9187a170c12f8d331f66101a032c0651a8a02e46a08049189a00240028d35047630ac08280831a7e102485c401180ca351408180b91a8200240028d3505320124626823b1856004469f804108461c3c4f2809719b100460908d37013a040c05c8d4100de00240028d3505320124626823b1856018403a83b300221e7c04b8d430932038415b8d4d023a170c4f2815f88123d0a08ec0051a6a31d419a40118172)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebe06a80c700d601a40f080c50352048c3f5884d113e10242bc806f00da00a400c802705ba47ac34481530ee230446ff8c891be238146aa877d09e613d4072803b1f0e195c70382a506b20ebc2e585950796112c7018e0b07a611fc37689210426087472646c9913e1fac463891f12c6148436488df10ea24d2364c06d00d61b2444983d3129d21d62bc80d701aa0bd41ad838510e9231e2bc88c7113e035c06a806d00d6148446a82f5070a238ca7a8e0491c7035c06a88d505ea0e142bc851300d601a449c8cf106b605b46fe48d581aa031c0f0806b00d2227c29080c5034206ac09188e511c619dc8b982db23ea144c46a48e580d6227c290806d06321b241aa889326220f4c34288e50a2624a2472d1530af1231e036806b00d2009400c81471246031433b85070d3a454441388d10f2644f418c489f8fd6243402f8579278e231c466830b1dfa209c3c992c1071e080415f889e918f01ac036831906aa017c80c88fe90eb01ac43a8dfd09f23a723f5c6f70fd521d6037806d00d621d244fc06d00d252423f5c6a901ae035490183850fd615e243ad5231c191fae901806f00da017c466891106b623d4352868d2aa2241a2bcc8e510ea23c444f925711f21fac00c80270426482c95788e711d20f142bc489f945a01b4034888d113d21d62e187eb0d2e519c51688c700de01b443a48c780d628b40368ac106aa0c644638aab0fd52b0630b8ac1118e2ba492e8b0c966f159492d4b2b8aca167a586c7eb104223e2574c5c328ca1faa560c7eb145a01b4555cfcb113d23d6036806b2ac11fae47287eb11e928be1208ccc945b0cc447287eb895e01a429387ea93cb2b1c5ee85f317191e263c48d2729c63b922f4c6690cca19ac2f4940708b91e2675687891a2d276681480eb02ed272e8e2922692934c0c177864f0caa25224d8c6171f1526be2b484f08a4b198433185251ed518e62ad812f0c7126662d781ef0b75265e35c863a8137026c97d44cb8abe159426549958d76167a4c4c2611ac920f6207883c92ff3b64774840b1de10bc6271813705e1123604880971abd0fd624683f492d30d2c19f478b8cf61e2a4b2c0950122025c6b849538c264142264c5210aca13c21e5c067091a3fd2023c4d5008e0f2a263c66d0992131c01b42c39aae0b0c6ac84711c3d252e0e4859e927f12bca2a492d8db6176c2cf4927a18a112a1c8c39119d524962ad813726fd053e0a78346924312742304909813a4a5a47bc4f70e0123be1b688eb86920cfa46ecefd1e0e4d0a464c1ff08e522ce2ae8559146d22be2ae8a3c913b01441f1489995c2265456983f3141d21d675e95031cd121ce2ac937290b7216c43989af0a16269a439c50d0a322cd242dc9a51642144c59543398672000a424c6d91c861b6a14bc095052e1e7a081d03902051fce30a87f304120f3a41cc6650cd2179241bcb010c1a2f8241ac11f25a91e9e2bf9216886714247b387a7086520ce066883181ba0782318c3810c61204e516812d1361202e33c85f10d35202651f85f113f911f63aa847c8fe71fcc2dc480792fe22bc0968a50900700cc01081488feb2a742fa8b4a8fe7212c10585c08fd701bc22888e48fcf047409b89d08fcb55240f047e38fc604b4ab747e393b204dc4be47b98cd20f9a3d7d50f16191ea6a9284ee8f47186467b4795a446151a178d1db05e11e2e33e8677166d17862b085e08bb704042ed44b18cfe12c20e6c2e7039911d62a984748f13105442d474d80621d32054c35101511e16355880a8e931d243c1476f8ab6451a3b5c23b236503ee07d8c2c84a7027c129476781ca54aa3afc2d313311d7601d954a8eb713d4a7f47598d8e514a00dc02f00351a1634b86848e8f184c3a344738ac211ca0fcc1a103f11d5607b8de88ea752747e7437d86fa311a3a8c6af258d1d3e1a68bca8e9b00745de4749a4ae50aa00dc01b27891a1633b86848e8f0d3ca5247398802272a2d9c3491eed161e2c3935685cb0b942d947238ac621ca38ac3b3077a13ba389c0f31bd11c3607992be83e701640f9470b8282051402d90f28e0306dca9b426384c654e2379c057076a0f7a364c6631ea907060e086c90e251bbe25586110c4e0fec98440b98172237420d8413081a341a05cc0b90dde109c20f8d108ddf3b142168d02817302e476346e7857208c2370c56b1c491b7e309853e85f31e0417c462f86aa3e1a311c63d0c763eec310d52d0bcd187e16b86112ad518763128370861b184c169830d2949186e22990ad08a117e62918161021e046c77145f78d264e74171837b26711786879952908e5177e33892848bb7125c00445d98a26511a2e8c55b025e1bcc31c45cd8ce6256a2c8c5412a7515ee2f9821b1ced15e62ac94dc8ae316140ef8fa4817302e477044ff8afe4e3a05dc34f0175138e09b94e08963168c30c85d084e702942ae8f1104e512261a685630312411a23ec34b052510fe2578528880310042878ae888031004289851916d910064df850b13810ffeab38642856b0ad44598d5087fb38c477343f382a607da1f8c68f2a890f9e18e831f05720fda1b2c5231e610d8e33e901286770d247bd43378fde507218bc13315d50c4e00585e4861b083c109861320690c2e28988fe8613128ca4943078cd20b9c17283cf25150b460968133145d0b2e34885830c5e) (ReplayFast.packedGroup 6 0x151a037c593125d01b603686ad16e61acc3278b7d12062722036c06d02721ab4108806f172e1a2c0a3406f84221ab44e4806f169e242c0368139125e141c359864f0c9a191435891390d3a1cbc37a881b028e1f2434986910da62c6c5be8b911482054c7c3835902e2140c17e850502ea0d5c095848b04361d4c38742138ad62322108c6ad1715051e00c84c10ac213bc43186731cfa0f648d682e9006e19b40c783c2827301b409c80d98d16158429180d88273048c0368561098201bc35986b102723d0c2bf943b2a26161c9b4918d0fca141c1958c271862304427e8dcf16fd04e6036857f08e5036600c857f23ca24b406ac57f0dad01be35686af00de15fc5c240c786da1e0a037c06b00db1ab43578b8480d74ecc32c866306da1b741a4926b244a157c624854680d31abc78e405f838606840f0402987321c1a013cccf02c100961648c5a8033009c09c80d500da01ac034839b064a006443293c710aa50d49318025005213e46f58c83048a37da014c0d502720e6c1928019278e50d493188550052009c0368069199a39041228e7a804b009c037806d00d238fc66382451ced006601480d502720e6c192802500323df434680c7028e1fac02f927502662112063c139005203547be8663004a00643768ee280bf00a406a813907360c94013806d00d601a40128019099a14340a3823703ba039c427889b1b2500a61cd805f01aa04e4192806d00d6009400c85270a46217447e947f29d623340a3813302a6319a013c027003204e4106821328da084402f806d00d20bdc2b29271109e00a448388711162149c11b830e805304e41088565004e0064109820d05ee213c938821d00de01b401485271bb236bc2e48de28053006401380d502720e6c109820d05ee031c1088fdb0aca49c4427800301b200a42af846700be0c9410e820100da228c466888111fa0b7410d82f108da36b21cdc3cb0272148c1cd43cb82721aa402f84f310b9087606a81390a0e19bc0128019004e017c106821304220d3c17b856502820f2c10e885c879704e4a3680d50a0e3e3c93c92770a1a49d21cdcf31027108de06a806b00d20e8406241438c8a19348e54139846e04e42ce83ca82730e6c11b81430272141c29088a50ab24c7409988548737050c45a4237a8fe050e0a1890d0736050c2268565046e01b4034832d042222322c5c34f0bbd08de1cd8143089a01b4035858b0632159406a8211004a006431c8881028204b41d082368c73077406a458b86ce0352226d2f30a32017c06a88ff1baa20743df863903ba22021cdc143278d084600c802710ea08320a1c0d5095e072c2578019004e0e6c35f81390b16050c364820d01aa03640368069295e4f74446866119ea0e5436d4143873612bc2b285671c3a006401483e3004e08440128143109e22ec6cf8da308e2000a11bc06d00d2217c11b8c6b046a31b211bc237048236a21cdc4af01aa01bc036806900520064013820d0d920f2c446844d0736459caaf487581aa0d3c00c8027222e4a1a435c12d1f31217e03680691b2e31a411d8d9a90b336a463682371b3521361f280ae908f054c16e915889e74bcc02f88ff00de01ac03480250032051c06281330b2613ca3f5d27712261fac468484580da49e46d747eb81aa01b403580250032054c6fa92790ddb07740a046c980d201bc257844d079600a400c91692abd172e2b0891c826337ec6dc40d7990608d464040d5804e006406a813100da01a406380d705b2083407345b7aa8a148c3318ee281ab035c2db80d5014e31922dbc613026201b40348019004e039c88b864301aa031c0f083531e5515e61a692b48a7f0d54a77430b8c2a14fa098c05f114604c4185852711690c2e2db805f0616495c2e5430b8b6e1b2445c85b700be0f2c48693c7120e0c2c036806f0bce185c02f857911ba500ca6d88cc8d93017c84b85cb8796241a2dbc5b7243622e406b80d50b6e486c7be868f070a017c2bc806f00da01ac1e593c7119a23fc1ad81531be638342e48e108b6f04c445a44c985ba240a098d0250261113e3059012875f1abca2c42f786a61854a37413980de01a42284131913e01bc098813910be148417b893f09910bde098889f0272217c1e9886a843b01bc0348029003211442278f2b0b6e0f8a09cc131113e1fac2bc821d0272048c204806d00d60ebc283887910ca19ec6ea84b9104e1e4c2e5856b0d921d4c17b91831be10bde422806f00d61bb42458dff05ee0e2a3a9c0eb20511bb603e86fd23620e2a364c06f00d601a464484fd19dd172e2838dd5104e1e4c40d87c90cf6140c1c582f70b26460a1d7c879075e219217bc06d00d60d5417b831910b10ebe33d850b1baa209c3c9806d00d601a4814838b057e0d543a9421d899a04c43f58025003208741d78865028e142c6e343af8fd604c443c421d8a0e087443c41318fd601bc0358069004a006409884cd028e03142c983af126a04cc279cd8f1b8213f46e443af80d601a400c8025099a051c0628507026608762ac931c8263227c204857900de01b40358069004a00641d784f3028e211c06285070b3a038c4898f03103a209c3b9879307160d5418c88d123d64b040a98359026237fc6448df108fe0872279c89f0a42227c1e5c06f00d251221d7c6c9113e1fac48f85210fd624d41d7925d11bd)) (q (ReplayFast.packedGroup 6 0x531a186c5590aba1554523418da66a063490f4227869e0c320aec6270bc504fe0ef839909e61902089c69506360c74114815d20e5030633984c10cd9009e11380c10c4a009c08980230c4e072434a813f0b11117601084608227008c34a8027044e0304313862902250fe601186c902990de6339844d10bd01361ea8453009a13c2089d2170c72044a1bbc37706f203821dbc6b90c85046e1fc85d50236132a113c0270182117441482270b2612bc011884508a2112444e83b722f90f7e257891f26bd089e01180c10c4e18a4013863908ba175c11386970662189430b869505c602141ef83790d7e1b0c35d855f01c2414433682d51e024a9a1efc355095e0f7c2cf408585c6021222ec2e30d2e0cc406086290c4e189430b869500460c6c18f918d03a243c40b0803302361174390855f22e111761aa8023123e18e41efc5072806074e2e88bc68183009c2f68613095e19047e98997018208a463240c1804e1a5c19884af0c82265c34a85e500160b94014402792521a5c060833103a60b8c312893f0a0e185ca0183550d2a0c6c18e85d70ce6071401341d38d2a196c11481d3019a12b45f641d39252159433986950cb608a49b88dd71272253c9ac40c192520f7c26180c10c4a24fa060c92907be117426186270c2e1a5c060856b0aca008c363929b107e1dcc0e9866b05b64d2c27541d38ce61a5419984c12112162427981d288bb1a549d3845d297d130e34a865b0452178c41c845d89860ecc44943df8aca199c2d8892307be224a060c5650d2a008c48f859f095a117431485db0c72422c198831d01820b9c491814109d511762b2859f095a247c34a80230cb608a4070908b038e0cc418e80c108ba54b4449429f85c6489c042c085053d258e2f385e5093e5352453c4ef114d255e551850b154120e685e89571e95196e2f388390bca196c2d882ab217a037c4abc0cd17d924a634b87390a5224a24a7c6c112ad24fe5c785f5159124e601180e1096a31943204935aafa0ebc523492d8ab22012494c3db0d2e0cc475382990bea27141ac8b6e9247555c2754921a702201248fc0ff096a30d4aa444ef8bea145455841f383e613ba48ec51b1701244e285851313b518c62ad93de822712bc59b8113205d17464f98bb10ba229ba09fc13f02250b2e16586310c710f361e691ee9223183c139490d85c60dec9b483230b0a46340b083470062492a484c5130a16274a3a9c55b1f410c4e2ad855314bd0b9634a82e48227157c3398521125e1c2c08883c302250b9615782b1062504fe290813f079a43ca09fc5210ce6130448482e5027e1d4a485d18d0645242633984c105ca554c1ea83cd0e9a00da483c6ab1f5d241635586ad17c523fe2ae8a2091fb15742aa8a3a91f30b749cf48f58aaa2e0a037c06f1c49229e4538b6e910304dc7cc4835910228da2fcc83527c9074e17181d3039e0a7c191459185c60dec34586730a46161479785f90646164414f48b5a66e0c8a0bac175116a1a2caa2433d86da0d243499211067a0dc245ac8b502ea23d447c433d867a257a47cc56500d616cc7b781dd0f533c040c881fb0f5123d60ba88b511e30d24474c6130b9915c6908857106e122d645a89c491cf17c45c448df8afe232245ac8b50aba237a3e9c7d30a69237e0ba8565116a19cc0368b4b171a22e45bc867b1e0644bc814881d0ee604b4179937104d22b8a45ac8df147a241445c86b506ae22d2472c60f15c5237e46f8a3c91c72c742898b1491bf05d433983e511722b8c307806d171a4b945bc487986da338c43285850d160d241be887891ab04b495548d1aaaa1c2a466c8cd08d611a46ba48cd9d4611c46bb4025804a4adc234847118bd231e2c286da91774c148ec48b9971a27142898b78916b01b45c68b79170619eca2248478a46464a344c689108d21963458865271d22c60ef87e4914b04dc987489b85ae226a167c2d7059e07643f293b501c1228e0358693266a48440e685850321227e3098f2b0395226e23a87e52769048625c81209103290c2858a3890f3077c070406b8afe01aa43ac567046d21c633d901281eb03d4058417582ea2dba00cc0191211026e00c809a898f00642634865803224b20f9c01903e5212600c88488fe700643f941038032040a2edc0190bb515c600c857087ff00641ff430780320c1a082c0190209001600c800480130064004485f80325232425c0191095217600c94d090ab00647c1413d803204f2427c0192785211600c8f3c8fd7006480047e580323e923d9c0191c851d3e00c874e86d300641b44753803251d2397c01929050ba600c82e88e0f00649de43cf80320f3a37ac019241d1bb600c905e8da700648d546c980323c6a358c019224518e600c914a8b0f00643d94503803241da279c0191e7511d600c8f7081c300640704037803200da226c0191df50f2e00c8efe8737182c5c5417582ea0e6c747839b147a27145bc855b23c6240c3e382db05ba1d1458b931b03320dec9938ae287371a2c4828b7917160d5c5c1845b138a0064099850d08ea15ac9d843598ab24f7a1abc0190afe1b4c9d842f78afe4da2164d2f5223d08de00c944a843b01b48974175971a2e2c2ac860b00da05d2108c2dd22be4c7a0bad14516f1051e76d8ecf0a5a38d2036c6ab0d5a01b45cc4139869a53c4a2b412b9282) (q (ReplayFast.packedGroup 6 0x48d2005c3d1001507462ae89fe834f2a7c54b889d1531046e06f84068113198433486670ce20f9c087816101b607445554037845a0ab4145400b8b560f641bc4007804e18440058037095e33d4013800b000e19c425781cb07ca20ca01bc0270c22002c828800705aa12bc0e580230fe617b418386970dde0cc40048112800f009c308800b095e40ac8288f7f000e009c308800b095e40ac898895e800f009c0058611000e16ec1e786610399001e30f86110bda414401183070ce21a549ee86ef0d760dbc0039253267e0c6c08d90ec8017009c30886970046526c00585650b5a07cc397831d0412113401b81cb0c8618ec16a8331106217348bd947d0b6900de013800b063a18442b281f30d2e526c25a8fdb072a19c42d684ad1e9e008c104844d130a24e456080890d0a00dc19885cd0b6a18f4297847d040209e4a3d80e1057a2cec18c8965021e3b8c28385c10bde202455188a1034e271a2e0d395140d16d630880230d9209fc44f85ba872b18442b281f30046082422685ad0e5e45ea18ec0270c220c74815864300163dfc30886430aca0c8e338910083e700741ec81f313190c76013949b094a18440058565064624e4355831d078a4f6471881f2863b0c7440483d7291e29e20f9c5ad0ce2008c2dc86670cc207ca191c6110b5a1a5495793dd0b56542216cc41d082a31da005c0272936184416c839512724f3c45986770f62190c2e0820104fe002c1e285df0abe1792178c2f109ad002e16c80270c221ec432182d50b821c44105863b057e1a5c1ca89390b6a0824560894f09420cc419180270b721a5c00583550a5225022e0c0270c221ec431d861705b21a5c1ca89390b6a082456085c11ec633d406e832328be500a3d8c2d9004e526c1ca8611096a12b4494863d08fa429484287b08bcb0c8c2f2494f8c22008c2dc86611096524c198946a88fb11f42e0492985b2009c338892904fe436a191d3cf0646255c285945c9283500c4609469104e4a945a64929895a008c16c86c90d2e009c1ca85b50c22082456085bb0662227e00581d1125116d60138671069e227a1cac0270c22250433885ab22fa276a16cc0270c222c7416c431d8bea17bc53f83d7140d0b66013861129364fcc4ed85af15820b6418e91690c7a12b431980db116624e41ca83c50b6a3c9451680e70646255a1cac027129e4f6218ec2bf004e1a5ca4d93f313b618442d78ac1116624e4355831d078a0f74a678051145a0c8c1ca883512ae17c4122823916e204dc63548b3916617d42f7855d140d28b63558685225e28ec57493d7097204dc509860d14b10c7615f80270d2e526c9f9840312721aac9ec82011e5a0e54294831c872b1a5c99d8323106a255c2f88ae50c1a09ca191c5f50bde143c55d431da8d222cc9758b0d27ae04dc51642d98c2216bc56086610cd20c7419182d9294645a216cc395055e0b64a5684b519e92c7601a8021041a527a574cae9103a1a74460864b16123e22586c67726a52ba63df880509ba4f5a567c4a126bd2b06116947d25210f3e30880230b8252f41e74aab8b5e08b40054a958c162e9a520c0cb1fb517962f282f18caa12ec25c82f114a517967cf84d684531a5431482290bc928ee46092eb103a31149eb4a2d8c1e283a4edc6112516431c2dd49d9a7ca07fa4e3d4b91529265e2529168925319a4494498d804617042dd83d9109526164c285f10bea271a4c2c9850bde26324a7ce3102c124a6330831c863f008ca6f81cb0bb602ea18ec31f12520c7249ccacf172924a64cc949492131a4c9cd8dd71219239e5ce85531771227635686d087071a4c1c188c68f472da45b189b716b22d9428987a290bf24145b48b6316be2d942aa8572908b33dc9c490288e432424ab68b9c81e3481c07884528e1f1c3c5cf851313a91c3e28c850b13c115ce305845b26f51406356936087db185c91a4367a03e2f6a0d3cf03104e1e4c1c5835f06ba2094396881b0f9220743b985130cf204b4a66812702ee27649a9955d0caa00fc6ca870f07da15cc2804027804e069c9b4856b0afe1c8419e85f117b641ec5e6433d958a41ec55f41a7804e20a419e88450be2009c32d86ab0cee069c12e882910be29a42eb84af1182209c3c9901d06ce0f9457e485f8bae17c442f84af00460e3c814878f0a322eac59b855d25320ffa42fc2bf0582254c57e4845804e069c414865b0bae12bc561884506ce52643048ac50c320cf433b86ab225e33dc2ac856b166e2ac2422c82904ba196c2eb8a05067a157433b902925d60afc30490509073157c3624367932e0edc05394b0867b144c390425d96c617c454e41a783ba257c013933506ce175c8e28839056e12bc0e5833d01ba128c24e825d0062069c0c8905d243d0cf6013895f266a0d9c2eb8839095e076419e4839895e4714320918d07420c6219ec1cb12be0adc99a802308ea0edc19e86329053262c2f889ec8e432ae42f88bc08cb72b242f88bde8baf4d544738aa4804f009c34a82e306ce4cd44af85d70cb504fe011813f166d196e99a895f06ce0b8c34a81cb0cb51aee01184752ad203822ebc4b5095a175c32dcdd71215175e01194df0c5217460ec80e08b63008c32084f383b211d2265ca6f014a2c0a0c6d33512be063c6eb818c89874d7c1fd902e88c3008c2af859f129615f40ef80e108ea) (ReplayFast.packedGroup 6 0x217495793dd078a481c10083fd043a001c17885ed0c2e12bc2ac855d14a24b047c585550a0e4db42308a4685e315642ae8a2283a315640e8421d800e0874178837927ae50a4576437986f22874a6e8a1286f30b74a73813707ae142c981860b15e90bc656e8ad515ae142c277421d879e08749cc92c10ef63dcc1bc850b05e211cc52c4379a7ae510435b421d800e08745118a2b144a1ab41bc421d85e24f5c59486ad04390f3e00383cf26ee1dec7b9845905e22824239c6ad0c1a1baa22cd3d7156a1ab435b43cf93f20bc4542404980920f3c2ae8a16879f154403f80c708b20f3c9cc84af0b3e1dcc3c7901d08e611841b981df098511ce2ae8a32879f141c1e74459800e115e2ae8a26818f15745024049a702012410a80c714fa285c57f8adf2afa0b743bf878f103a401c1aa835b0f062c0a063c049042a285c06382dd1f1204b44cd4215800e2b62024c697000e0124194820f00fe085428380f1063e115c9cc82050ef6306c35b4457800e012434b832900fe085428380f1063e281456282dd0d5a3e24096898a863f083c0038a8b2a82289c0528d64842b44e43bd82150cfa44bc3569414842b001c10a42ed800e4bac897867d08ae2a4a03dcda1028a3672024c07b05da031c02442ed818e1bac7b98a0523da262a063c0c7120901ee18f800700f6085622b89f9042a260203dc6ad0dd63dcc003850708b20d7c5459541144e01ec17682f3049e195416d8123125e0d2459c834502f21eb222cc6ad000e2a2caa08925144d115e0039541276d03c677a80f086bf001c592431f800e2cf2183c55d14d10ae633d867d166107d6307860b160901fe03f82b906be01b4183807f063e20240fa855d08b2182c2b2845688b301fc55385f11721115e37585ff1ee6199c9bb8201295d0d7e1af85ef0bea01fc0038acb151a281c356867d0c1615744c2851b225d0c1e1af807f279e0c1c036807f08b217c440481f508ae2a9a22cc30700da01fc0038b19172228fc22bc2dd0c160e32139c55f04e50f5e2ad813723b90c1e03f830706bf526c18fc07f0bad0c1e9e7807f000e17d42f78515151a19f434e881d0ee6539c50342b98ace0d348b385d684e71984183425195c208361028aa283eb001c54185f1163107be30a8126829f1a5c18f407f80fe0ae409ac613024f0d2c2e6407f829e0ae40fa831d27ba080495783d9078a1844011885d2936001c239807f0aca188c314820d03de009c331812711fa23242c0850307fd049e03685fe80ff001c18e806d16362b4c46588cf1616288458f88ff2afa19dc35b83d700fe01ec139883f0ef603bc22c84570bfa094436682f3024e0d7c64f81350dc911ce0fa82b90c2219cc1e8c56524310c76307860b15cd087613983d7057e265a0fac14f0572001c34b88e5063a087428381f511760f4447a817500da2e3c1ca8b4a87a3238c4d1439586b63d4a10ec14f02ea0c74472800700da0ae410e8b8f162e2d2c8cc835b0aaa20ec3708b82863b07740fac31d029e239403688af03e908760a788e5072a22bc33e821c872b001c0ba806d163e23fc97441f583ea2a949cc8ae2863b001c58b814f857219cc0a7856526e104360868db71a061084688414f8572001c18e8611255e4f741e886230c4e18a49d791310c2216b400392af27ba188c9d2861707b20f1434b802310ba526c2fa92550652053c287842b0832309c1ca414f840217d40038e310b8233dca01856b06aa11cc1a381c3029d0f4615c8565063a18443399218872b29ec1eb8a00867b2664106431d8bea0f9c18e86910c4a485c06a856b067a2ae218ec3d1063a0ae400385e50cfa24141ca8b0317c61834897800d0aaa16d45e945e59352146c4828ad9168219dc59e860d225e00342aa8b390b6b130489688ba8a03155452f447d8aca130471b83758a9a15f42fc437380461a4487c86250f06485c1ba837308ea140c320431d8bea29f418e8ac5140a262c306867d0d5a146c9c543d187a20f9e287851b13bd0f460ee85f5063a29f45628a050d5a18342ae91988637051400142f1814a04dc00142b98572001c011885d27ba08041e882f10a020f9c5a38b7716262a8423e82dd0636236a1f3c5f507cd140600385b50a0223042fa881d0ee611f2178c2b907a24f7410092af00462174308800705e2145428586231d0e2c544d88b80863708f43b8877d1ed10bc615c831b27ba080495783c500462174a4d8671000e1e2c34e881d0f7e4dc42a8855f05e117069608a928b6b4b045964501a5822a12277c4ef0caa28ea277d29311810f461e8831a88fb4ddc589431f865a0c7a226c6210c750f9e2878aac86374fcc15cc31b00461d2435c817509de17d4003831d156219f43c192170d2218944b182b90ad62ae414c92330ab23964343431b914e24fc18d83e7072a0c721f3c1cb29be18a401181d90fd50f4618f8007204d0c6e003831b162e2b8c55283cf840a4b021cad1510fe90e064828b2f15b22c9459e83798c1a1b4218dc0070f1617d418d898a8203040404d436f8cfa0b74099851923e90c760038a8b0bea2c5a18dc5f509de0c6c55882dd23ed0c6e0038a8a860f199c2bf879501a90a2e1a985de806f471401b40278b56494c1d993a6800f001c1c181f300461a4c87c80e1096a009c30880ff0c8509e66e782570a02405a0f9c3810c5a)))) (q (q (ReplayFast.packedGroup 6 0x19f434c881d0ee647ac9bb881b0d2e0cbc456898b157204941fc81e5096e0fac1ca400d809219f434c881d0ee600342c489b6801b012433e8699103a1dcc00685031539003630989b7001a00445ac414388b648843e1412f825e156c0a195468b1347b45194581975a4d244f744d189a220522bac2a70d6114ce8f68a451cfe2e72282c6ad0a0a26e2008c01116a914162d1915e8a0326d48f68a3089e729548f689de896f206c3be84b705ba13144e2835b1f0d0e562d186ad0ad220743b9881b069a47ac8af84f3024612f49fa83950312054c4f444b78b461ab42b4881d0ee6207c578860d23d613cc091834d27ea06241d78bb8824b049496043958ad2206c3e4881d0ee6141425b93a11f6a37fc0c1c16302ca04640c140838d2e0cac1ef92a90106048c1ca860f014a0ebc8cc8c0513d6481c2e544f3903a1dcc40d93a122bd049609292a885cb29ac8f689ee831700ac0c542ad855a0b92277c5d713c9098e072826289c300cc3a644c582ea2e3a246c0930919130e3569142897f01847df421f807e087a1bec0db06f912ce0dd8574810719f404142b3857e0aca23bc55508ed12ae387954e891f03cc668447d8aaa14ca09ec099027911869dd884e87f30b743be85c302a63e1c092916106aa1e0c4aa4125808a1df416e90950d5a04921efd37514350f3e28d850f13c50f365e18065179d0f2e02492e702864f321cac55d12f50e062ac940c86e705a47134367948a155c5cd435f8aba155453141e58a420c7c2ec4125824a0792152c55d14d508862ae8a6e83cb1df40a98f8705fa079415282210e961b8c2d484bf0cad0d5e30c88dc863f058c80684c51dc50bb62ae8500857324bc13ac10308f909762ae8555140508de2ac82ec83a715742ac8a4c829b155c97c410382221c2a064c2dd07ad01fe33d867d165d01ee2ae8976809b0f4c9ec404980920d2c474804900f601fc05383e5009901fe0a6804880f712bc03f404d809201fc02680c9019a12cc1fc404d80fe012402680dd0956072c0f0404d809201fc011804d020601ec3f9837f031501ee024804d00fe053c39080490c26008c3a4825d00fe254c15f800700f640a20a7c2d312a50136024861300fe008c0a787f305d6254c026827527b9053e024861300fe001c34b814f03a6254c2f682bf014e23cc30b855f046e26f49d1885a846f2304a01881d10363c1415c835b046d0ae65198b59275255f45b042758d9209d4441414f800e053c024418b869600cc00e884f0e0e09640c580e0846f0d7ca8783ca827f07fc2a541038c26008c36487e50c7903c632f85e8809b12bc67a404981e20134024807f004612bc59b85210206186c2c280f9201e1f9407088430c82198c157884881e301fc09f861120a203c4257902b1efd03c603f804d027e18449f080f0827f0134011813f06ae08dc13cc5590aaa2e9211bc049027e01340118357000e01eca10872129d108562c286dc827f4e04024872108b209e2078c0070d2e0cb40784103895e160c31584610db903c6257802301e2040c31a85b081e312bc01184f30c8501ee33c82b8809b012403f807b009a18442f6905103ba52c2026c0490cb601ec0788569009201fc0038697004612bc59b8521009a252c0ee856b07fe0cac360813f06e6062488893ff205e3ea406f84a308a20e143208c09042a3a643d1836706b6554210ac007034f26a42898b2e827f01fc25780f1166e008c1ff86c1009201ec29081dd000e15ac2b4894b009a2d1442283730312217a078c0490cb601ec024807f000e12bc2b380f104ba04fc283859f105215ac28c835f15d649a4558413f879e0e02078c1dd00f701fc024807b095e45a430885ed19ea1284251867129620f7c2cc910080f7012432d807b009201fc257813f166e14842b580f1000e1a5c194825d0c06085209fc07b00921aac03f80070d2e0ca412e82370a0e03c410a835b07161e3c3c8878d12421e047828559034e0bb203dc07f00924e0418f850701e21aac0038697041e04fc196821508b220a403d86b71a521dec8f6431f80fe08dc09fc4af166e008c1ff86c103be1594290894b027e001c34b935f065a127c23a83a285db1574525423788b21aac1764215863e08520d3c35b2686171c9e5415d8c162822024c07f004601240d3856902ba1a44a1884af0a4208da0aec07f0092069c2b484af166e14840ae894b03b60684290935f201e0fec9b284530b1213843d54373a2e619ac1e682e8834f012403f8023072a15440d3885d0d2218943c18355095e0dcc06a864116a60afc1578389046e1e44283881f1baa239a0d3c04900fe008c0d386110dde12bc24741a7872a1544024807f034e141c257859f03ba15ac003869710b626f430184ee834f069c5d88bc7098600444f941a7800e01fc024839503ba12bc35a88c1103a1dcc1c083cf034e140e9cc8ade872b01fc25783950c4a11843c14395809201fc2578023072a1844377848fa05618e21cac049091e07749c080070d2e241442d89bd072a13be4898bc68987001c5a0448f920a0bb69c082ec88e715742ac8a5088c343dc32044598ab2157452443cf9dfa209c3c988dd271250fa0e0c48f03810f2e0038a2686f34fa41e5415d925e12bc59b85651296210c8178fa90cc6199c0ae421d95d618345d6404980fe008c02486112416) (ReplayFast.packedGroup 6 0xf7e76b92ba86f3199c3318378879f3bb476f85fd1d050eb65e28bd10ade2f921cad0c123424e3a1c0c153157905ce03c817286c72a140a98aac86b30f242194357895e252c8a742fd91fa0bf42aa855d14ce294c2e78a60863f2f1c28989f285fb15540ad42fb9406154c4ff42e586262e942ab8a488023130400883b50a9907962ac8b24834f168c30c941c8217182c49a40838c2647ca03ac2dd110100e636186c12571004626094ba801b00340088039135a144c5994039802200e400683cf13922e8c33e80490d3620743b991eb0246028c4f74039801a146428980110cfa141c024869717420c7c34d881d0ee60cac8f5816b1c11004600686970022216c01c80110106003428389a70a1e01d44d140838022003434b885b001a004401c851b0a26141c03a8b14807300340d380118cfa012434d881d0ee600e400886ad001a1a5c3ef860d06c6020c26991ea810700e4006804900221a5c3ef80830cfa1a6c40e87732732261a041c0830ce200e400680490a32144c33e869b103a1dcc2994083801a1c8401cc10b0106004433e800d00921a6c40e881f0ee600e42838fad0c1a47ac091892f03ca143c1d789dc83cb0ebc4e1410b8106004400680490cfa1a6c40e8773103e141c9c091eb075e048c49789e881070034289851b0106012433e869b103a1dcc085949b03c9042e00680830a0e01d61e980751125020e006851b0a262de4024800d0a26020c33e869b10363c1440e80110d5a4e04a2d856b0d9e2f1c40285550afe2ee2041c00d0a262d62008c011001a0124041810b0cfa1a6c40e877305ba1da48f582011b421854abe897119d2133c40a8978821719f4024869b103a0b747cc81230216028cabe812592e6143c4b7410baafa25da041c011001a012408585130a3219f40418a448217003428d8513002219f4024869b103a1dcc085812503cb47b451c41258c2a033a085c0490cfa1a6c40e877309e5020e16e886a802b182c99740118092003400886df0cfa1a6c40e877323d6005435689d309a6182c1b140118092003400886df0a32144c33e869b104e1e4c40d877d103a1dcc16e937723d605ac17e838f046a2ab201cd29f0145004600686970dbe26f2006c049001a00445478b11007204e456d40398092003400889ad151e2c4434f88270f262094396881d0ee600e40928a2a8073003400889ad0dbe0d645944011801a012433e8699103a1dcc01c898f00224e644ce4011801a00e44dd898f002225ec024867d0d3220743b9808329ce275a041c34b0ce6003401c89bb131e0044024867d0d3220743b982e50c2a256a008c0490cfa1a6440d877d103a1dcc0088353009219f434c881d0ee61604338861506d500461a98877009215a49bb91eb00220804091835513de536473e83d90e9e096c2304039809219f434c881d0ee6003401c8083202e47aa041c00d009219f434c8039021620743b9808326ee08141ef40838072042c00680490cfa1a6440e8773103e020c504410b807200341a580490cfa1a6440e877323d6405c17286150b9900e6a4d8039009219f434c881d0ee60034562939915fd00e600a80490cfa1a6440e87732692003436f8bac801b012400680391342260434f88270f26042c80e89928217012400680390d3e2074085957d12d5042e0068039002a26a201cc04903ca003401c810b05f61a7c4138793104a1cb440e877302722834092c38f025a049417942fb80921a7c40e957d13f107960858039001a012450f8a8115a204b41029132821700e4006810a82731a7c41387932039042e024949b161e1a7c41387931516407456c4039826a0124085869f104e1e4c412872d007200340f286b527be288c542838f025a04e20f2c0490072003435682f125cd04e68998125848205da085c039001a287c3d781ef161d00e600a800d0dbe0d6459240118cfa4ddc378823527950036092800d0092004401c810b0cfa1a6441187f1103a1dcc40d937704024f7409c9399113255f450c81e5142504e63b9937704024f7409c86ad23da0e5450385a322be0d5c50084bd1416237c50141e58b460bea085c6110cfa1a6440d877d10461fc440e87730d5a0b749bb91eb040201149ee83f904060e0412b85a30436457c17e85d302160eb427d81e523da4d2452243f98ee60e041ca896729ce261a1cad1ed269227fa1c0c671050f15944794139aafa259a01cc67d0d32206c41187f1103a1dcc09c8039050d0b464b682d113650a1e3be91eb0a02204c14385051372194417dc21b07d6174a143c2dd23da054c51a41e590ce0a1a09cc98323da27ea008c125001a184434b832f009212bc0679051205605146e588531efe12bc75c861120a2004413f82810fe6459c6bd80330abe11ac2328eb4824b526c00640158ce20f92008d3dd04be0044104822e8023102475d93d91c9e39a479a844119f2005475c400d8cfa012434c881d0ee60034976867d0d3220743b99377026a34a48f6899b2732262a006c049001a1a5c1978011009219f434c881d0ee647ac09182dd10361df4356860b225e159c13c838109c20bec0b183551c0a0d34244818902724b442c992b080231a5c1978c3307c9003600680490cfa1a6440d877d103a1dcc16e86df00224eac578899b281e3e1c8b082fd06aa2c0c10d878315f9004600680490dbe)) (q (ReplayFast.packedGroup 6 0xcc40424037807200dc0268065009200dc02680390ce2042c092932e82171594307860b26e2518418e4039806e184404480750d2e173401c810b006e1594338937116120124342869910461fc4026812f17b20574809412f806e0f642b28863025e212ca574039866200e2085c03703de01d40448049006e0134a5786610ce21a5c2b281d30786463408541d38d0a1a6440d87c910461fc40e9815d265d074e18e81f50c16183c57a8f9115f5057617e835e825f063c008410b86620572032c0650a26143c4e64065923a279a01fc69306960dec4e5939a806f19c403a810b006e52f40f9822d0d260b8c1a5837b273a4da49b885390d0d00de085861500ea0124338803728821a1434d82e306964dc441c855100ca0bc201bc03f0a164f6408586150696074c16a8de905220b3415f94bd006e19c441c80750d0a022402486970d360bc44138793025e0e241aa924b266e513a097c60b16b500fe085834b27b2012403a86850d322074338810b0c2a20e401f8bd9061a1efc1e2812f05c6019654a948b00ca2e7c5cd85731741074e14985c51bd104be2738f6507ae294a085c08900921a5c085850709562e8c39c86790d5a182c31082730abe0d5a085c07500920f2c09786b30aa2074c11b830d0d3e0bdc40e8823103611cc3fd87f11e0a0b8c30c84b123f61b2c407821908aa15ac1aa810b0a96198c485412f80920f2c03a932f25ce0d4434f86ad05ee207453a8bb7025e27da1e5c6b527ae182c30790d3133900fe34f803f06a30f2c97386af0d5a4c549e642f197b209cc33b867908e629cc3978bb484e71a6c01f901282bb199c3dc408981120e6404480750c224f74a5794bd0cd21984560901a811318849ee815c807316f40448038839b19c4362415d8c22057433883d082bb184413980750ce216fc33081cd02b909ce7b180750c2219c40aec15d243104962ae81250a36144c51c415da5ae4cd203ac07502ba0d44006415d8c2219c41b540758dc201249ee8075164e05741788b290d5a113a0aec40104e6141c0ae800c880309cc370840084e70034139875f049e1d1c739834f00924f743708075164e1a6440e87fb0ee652f4308867123d6405c30584d11566168c41c860508b62aba268c2d3045e1a5c378427380924f743708075164e1a6440e8773001a13442ae827289a31b3c4ff427380921a649eb881f0e3101d6139850b0a2a141c03a800d02ba2c52139c6e100ea0bc49ee94bd045e0034024869704e60b4c3a38e7307ae1bc44fc43d7826e0f5a139c6e100ea0bc49ee804927b609ca1ebd21326661a62139c273103a1a64325867907ae28a2139c7730f7e138c26b89f927ee28320aed3dd0c2212bc82894af0c3e40ac31d86610e9618cc1b68ce30e9101d69ee94bd045e003403a80490cfa1a6c40e877305ba3e6409b815d273209cc16987471ce6039a139c60b143501d616e867d27ba1b84024807503a608dc2688f9880eb4f7437094bd045e003403a8273009219f434c881d0ee6539c3df86110ce217b4377860305a63d3c3a387610b3211822f6ca0127c627f2139c0490cfa1a6440e877329ce1efc25794af27b2072c1e284e71eca4cbc385827314b901d600680490d2e14542858075106a4f7430884af295e072c2f685a10c2e280452b87ed14251d2e2578ace8e93231c44d4075809219f403a472f826e4aaa38cc6eb279a01aca20470f826e509ca73470b942a4e6450146f1865a2d42377c67d1f2e4e62370c565001a184433892188da3076445846cf94224e6451146bb840a1da234ec64524991a1e45a92468cb747149f7410ba41a206c7828677265e042c0e9823727a2151a32bc0a515dd18d63078a7c8c4722347ae8e888c431844828461b9fa241fc1474495892e125436e46039422284c9f18a0e8bff2f4422d8be084df09bca1693c8842f085c82345fd8c162f822fac55d0aaa29922f7c0a515ed0bee17d85570ab62aba2f4d04f09b501a625d80688bcb157453845818b022e322ecc49d0dad0f3e1f583ce8baf2bbc0528a4e821744dc34c803f83a6156440e881f021500b601f802c8ba70ce46cc45cf87061f921f3c69707ce22e2152c30722ee0a922e5c67b0cf22f022e2ccdf1fd517063078b028587377463e41218a1a0482012c519004a05a4161423381be08ca15ac2b502d21f822dad1a1241218ea2c4c581079216222d8c5530ab6294a2d4c0df26a10be634186cd05f221022c4c5ef1755107e2c48797083e3b542098eca8b1325fc41e8ed1082a3b1a20fc41f081a3b922c0c3c9175d15a6827912a899f1abc8e44391872237f2219c4cf08650dce6f183731a5514ce0529258891314b4690442d901a42dc215c42d091210c4212842b1a0d0f7ea348ed725920f7a28cc7090e32374211acc69046a31aa216c489085a109c20f8d26885b34342168ed487c300cc1f045059c46385c64944898912141421084231a55141669184291de10e064c88381152112de25b8cc28a0715947a745019cca05b46f844fb998e103466244f389e6171c2e48eb089e7397c2e28e6a899f133c66584271cdd133e216841f198912de72f84171cc5122676c8ed1085e3422230c461250232e411d8e4888c3395c5178e408263118411d813088c336bc0b48df48867333473884231cf10fe66668e71082239d2086c10d0f11) (q (ReplayFast.packedGroup 6 0xdb40058b7b12022b84551821b27321ddc3ab8075057e0b5c12485f116fe215497787e5039e16ca03ac36d0c8618f42d984950c5a0402032caa302aa2b8410280651472009c5a48b790c22002c5bd8349034e2dfc7c98b152ac6086c10685cd15c228e40058075014a000c1fe8d60841b04b44e041a7804e2d245bc86110ce248642a8815515c22e040058b7b0be2183c997415580ca28e40138b4916f219c40058b7b154605545bf880b103a1cfc0d38b1526e24cd42a889c102f204b40cc41a7970205545bf8aa300162dec40588230fe217c40d38b7c82ab009c5a48b790c22072c2cd934e80cb526c5bc402782aa2b840138b81070e2de44808065001a50945bf420785de19549a3415582aa2df43068b790c2219c403694991472081c5b6820d1249081e0138b810d260dec1c3800b053e4da40f98591066105565be860d16f218440138b81070e19c40368b15001a0b745bf868b293228e41c6822a804f002c5bd833d02aa3e2c58a8b79004e2dfca4d80071472002c437869b103a55f45be402796f205547c58b1504a20d5430886c700161a3c37b8aa31382081c12d834d004d096e171865b0071081e171800b057e0b04226864315c2125c1a5820684a3002c43786c724ce0afc55182c1060e2b820aac00b10de055412886cd107e1fec0058b7b16fa168c305860084a30d6c58a83550402002c5bc8251041a2b8430a834b04b6098401b8b7e84c31a3c560803882ab002c4378b79049e0554933825186aa0d6c58a82e312d209420aac24f04020afc1308ae10c2a055219ec61916f9002e0058b78804f28e40968d15071d002e2d5833d15c2185472582090b72082c01386950ce2240400582e322050cf6013825f07950ba689d8f12845755145b64027962a0cf431492af27ba080417482090456009c3468b7f00921da2174cae10ce21844a4c8a3916fa18349ee92af00ba15747d893dd255e017419e86251702184431385ab0ce224042d682e91e960de4336868d16fe0124997433d867a2de2226c2bf058218f43098ae0867b0cf434a85ab255e178ca96900a867b24045bc885d255e18449ee8b8100ba080427594df067a1132275cb1516924e0c46d44e786f61b62199c3270d1e0cc215dc611267a18ec911849d275e4a2a11ec2bb0666345c11e8cc68667091c11d8e7685773a4c670823f1ca903c615d953b06660c0407844e380ce025c242879e89af2a741028ade89a3032c06680fd09973df4345948089634b2c575428d851a35f46bf44ab80924bda0e9c55503a5085e1428216891705bc93e816d1b1909be160826e88ef0c3c1b9847702d605bc643823d190511de0988ccd047a33921b9c37302d605bc64b4475aa42436414443e1803a0f82239d0ff09d9113e2028403019a550a200c68f0d4d0d5e1ab840287ef43048d086d6861b198c18643cf9cbe122c733409d9b8a36fc2058dc0805f034c01784070046027c04e896112ba24dc1e7890e87b30fac0528d8287af0b0448843d197262f249f18bb287971a54a8543898d561abc5e9422d845a4fac1fb436f86964e7201fd443007d0d7e5d9813714e10ce6001833904ce36ca1abc11f0e290d469158464863b148c7c7430d8cce19aca4343078c260d2c17186430c7a12b410342fd87b60432178c69306f60a7a173c0db01ba18ca0c2c1850689041608285d8859b00d4989407b841e01ea05dc32d01750b263a1819c84e719f447c8212843f0e1c006421380f600dc34b821f000e09cc22c82ed0aba0bdc52a8a6b14de19ec804881b1e0a084c9808f8d060e0d5434a8331053d09ce10f82cd000e0b244388272859b00dc48282f7284109ce00382c9265e00dc5e38bc30d5a20b480987f90c8e09ca164c60b0c1200dc5e1938114d61d4c1a585cd17590aa62af9370818f15bc06342a58f1e1e4434e880484e7192434982f702b6116c29d8f1e843f01ec0064219814a116c6c441fd8ab215744b841f593a60f244e241ef89d6248ca9984e883cb04cc16440118ac20042067c611019d075629286a282270b9c08941d38d5a15ca0e0c1d510f1063624d85f882bb155c3e9412f85520702014c2af005104960c987e6821710a410f40f58ac22344497407b83ba01ea058c6d129bd01ee34b80b100f5031e25e847681630db43c18ce311460b3c196833a80f70124058807b03ba00dc0fe8a6f044223c4482872f176102c60ee807b0ebe1d1c16986130d2e0964058832d266a1c340e181df0d62007488a930d03224dc42be865d0a8d02c605d81d90d620d542568e2b104101ee0ee803700f602c411084cb14de2c0c56482050b82001c12a8c0111aa27ca058c07b006e02c40ee8695000e19dc35593812026063417640b183ba00dc03d80b1000e402440d8f05103a1fec3b986770d56183c80980c727560b6c1a482a48163001c085407b809202c401b8ac903ba01ea058c0b1006e2d0435d8b02816303d40ee80370aca19cc058410ba7020774a838a1681eb00dc07a9009103a1dcc307932f2732079207acaeb15b20dbc4cd407b8c6a01ea058d42f00f7402440e8773265e115c03d8089a3da4e5a042c34908ea0da41d1407581ea3bd4a5b80b0806f4f7401b403985c6242c1a04037a93601d404480370d2e00e2032c69321f20e0c0f980e10d92013625a9168807307cc349837b121a) (ReplayFast.packedGroup 6 0x39ac27987f71fe60fd2129c0e901220c64129828e863339ac279812e82970b5c72e803b005637c46b680f3183a3cd466181691b56016c014814b03c2017c0d5846b1cc20ed4383414b85ae39740158df11e6a330c0b48dab09ca016c0ee814a861330740148318856b21d40118e68805700ec15a83390652129425b8d6d038a0584015816501e639a4003846b1cc20c2427985e70dee2e4a15ac1c502c2007415a4339865235b401d81c502c200ac0b280f31cd2001c2358e61061213cc2f386a901750ca68188dab1ada0b5c72e8339086e10e41948e6486733d0c147432982de330a184c2b1093a422a130c42f1cd100ee73480f305ae39741508cc31ca635b48fc803b085e098438187bb0612164c733848118a90c267988049155100ee2048e5305ae39746b68cc323f200ec62c83090e06164c21b87bb079e3152184ccc3060f3994280816f206236aa16bc4711ad90b5639481768577120c2408e6b0f66399a15ac0f31e6d0a7e7e88d6c852303cc045428d823240ca079c4b51cc603cc6b6828d051f11ac730428d896a398c0668471275e3972145d0311be109be13d9130805b330c5a8802d1c7909863b5875c84b305bc6d542499cc6397c20a8e68848b397c20e8e68842b38bc8c68df0831f0d3417181890af20d141aa824f04dd050e00392c2824f1a3429440cf93fe04b44c340bb819e2b3458380bb16d60b041c78b07040a02ec5b582c1024e29c43c787630a65049e2b3834d22ce2f72067c61301762dac0678355069617345d9812717d21aac1ad8b4324922f9c0bc85590c1620b45ee8f810ce24f540c74127824e2d0c5f38613069617345d980cf06aa050c36d86650cb20d041f2883902f229c45ea93d50fae539a0a1cbc90c260d2c2e68bb309722f9c2b5857f1e3e2f52093c14317ce0d2c30b80cf06aa0bdc924936727362f540bc856b049e11f2067c143026a2ecc0938a710ab6033c10a86d526d22f9c5a181370d5a182c97c4215819e0c245f481270176033c30b813517662dac5ee94a100ba141c10a82bf04910856309834b0ce220e45ea84bb17d21aac538855b0c422e4c12291c6824f159c1458bdc819f184c06781271765033e0678b93042a29c4266813704b205146064259869604dc2ad861310722f5425d83c90e1e53045a187bd24923e049fe8be6819f2f741a5821514e2033c5d9855b12ba1fcc00e862105aa0afc33884af0286185c309883917aa12ec15d8fdb051a09642e7870f1685096605d8b6b17d209263ac9266842b526c10a8b9307ca19cc61c83db0b1230da10ac61320a2029c1f241438c2602ec1a585cd1766050c06684ad0c7e029c362883906d615445ea8a71097609245f490f90b062f9c34981ff06be116c5a183290e1e3acc6e183c521ae23320a1c613069617345d9895d0286029c364883917aa12ec10a8be904932f9c78f856f179108561bf82148287184c1a585cd1766257431f8feb094a12bc5c98559079209140a18be907a21f0c3e387b50ef611e4050828f0526096410080e126ee0e0c5a141438d562ecc2ac86eb0f820f4205dc0bb04920db40e594a129bd02ee12481430175062e0c580e10322096466b4249960e2f9c30686ad03ba050c5a185e50491094630786ea84931bac7b99399159909163058be6831f20e45ea4143a66a2b345f381dd13ea05e41a48a710bca04b40cc87410e7a3dcc7c082ef05e619540a18f0f031e2f520a1c205160e2f7496b85de80bb0174124859f0ace050c5958245028a0942122c1430d2e0914595873884a301246f1405d8b3e09142b38143042652d4595825100ba10b2128c2450b3e159c0a18213296a10aa124cb2b0b3e159c122820b914a28dc09689be828709245958143040209142cf855f0ace154412887e302860804122859f0ace1544595820b1656167c1228261028608042b385510522290c0a282f30ef21d0c0cf80a105761c22148c3c904c3050c2cf855f0ace154459582911752299409b82610f8e17a2148cb2b028609142cf85670fc608042b3855104c21f1ca60820b949e2dd417987790e86067c32b820b296a10b2130c201253909462c08a6d17a22ebc25d8137262d050e122859f0abe159c2a886c30d7e2cac30b8143049216045368bd1175e12ec09b8f8509b6487405087c316020a443ff824f1e2e2f82124c59f0d7e190c7be8f310d1e42020a1c59f0d7e44fc59582450b3e157c2b385510d7e4f7430b864327b216ec1e2885721461684406867514862dd45c38b97026e136c3058142848b167c35f90510b3e157c5958567049209142248f5704a2051410980ff08a639cc79b802110321f8c28c425189421122122c245019a2b3a122c59f0d7e41442cf85670e262cac0a282490426265415880ff26be0ecc21c88190fc6091463280e10dda3c640a780231d022312122c1d9038a0cc40628d9d1b9631bc12289908493167c3618995049203fc128805d20fe11441d982b10942026c014870684a3092483f84528493167c35f9050845730ec0be420d8812113c7da8403241200cc0b18504840f0ad419c85d2834f007c8774155812a4372080cac7040a2c02058c24f1e2901d635b8ef9202501967c387810f220e2a013c7730f7e081a005c0651202009c5a4800b0ae22c52005c065004e2d2448080b116f2184403280271692))))) (q (q (q (ReplayFast.packedGroup 6 0x2f47318e6501ca399c24d8543246e39740208dab005204446f88107215e1c5c3cd94fd016904460728e67039e126c04f80f3022e438c1bb93c081cb011c6b681a3008e35b422a80bd1cc639cc05fccc301da03a205ec0471ada03cc24880bf032602f205fc0bf0a7a010449780f3008e35b47328dab01ca3bd43aa90a51cba084c26a8a4f021f0d2cabf40e5808e068c6b640bf842e399c2488e65008236ac01492371eae119c72e8e5f074a13542068224808f011c22a80e51cce16540214047808e0eec7918042815f03cc61040478522397c73280411b5600a42048043015e397473484d5008e37c42ca8e6709ea1d6c3ce87a11f921f3c928851f1c5e001c88840479cbe0e9c0208dab005213e40879243017e529c38e8799008d043e26a822281cb330c07280e99cca39840208dab198600f401480e90296398a074c49119864ebc73280411b5600f40148e5d084e01f437c879b0eb606bc72f4051876a4b6c7ab40439cc60444731828f02260ecc0748e651cc601046d580430052043c7338481116e330c7ab805108724b6a087c11302be0ecc0798253013e00a43b38f5703d614ac0878e2e822703a40208dab0086398c72f847f1cca00a407988b70542330a074ce6301d204462388e5c81d303a40798445011903a673180e90052330c2388e5d02221d9c381846b0f7639840898e5f08fe129a089c4371e85044673182611985043e0208dab032a042437c86fb0e621c140be80411b56065407981bb0372399c72d849b0dea1b4c0d640bd88ba3f6a05acf571cbd02be1da805108863862031c75b27f642ba029c2ad000e02ba020c28b016a397412c8e6500a600a408781111c5e044c05e8cc30082018c73181a50df21c6c47b81a8822702d472e82591cca1094734410f816a397412c8e6501e6043c204842702d1043e05a8e5d00a6043c7338595032e398a087c10f1c5e0964732802901e613dc47b87251e8e1f4437f851d099a044c02980290ece24c46b6410f816a096402981f921e60512031c0b500c6397205ac1151cc602d472f82591cca3c94661841b04b204547318f251986014c3aa8d6d016a397c02d8e6500521d9c37c86ff0e361f3c13184cd0292043c0888df11c5e13e4380426384b23994014952f0515045605a811504c6096425280bd08a2533a131c0531005045672f82591cca104c014811500160f4c4ef40b5816a54b473140b584c635b423580b484c703cc02990d684b309642ce8e6300c6397427280631cba014c0798de9299e35b41da828e84b3014c290814480c7065c029cc1d00c635b407980531099094e6108cc2835b39441318e5280c7403c0318e5d03260684717828b005206dc0d685950b3a399c73288f70e3a1ccc6f0852b0a5a117c73041ad9986398c0d68e6882f71cc40bd41ad836e0394014842f0ece11ac37c87031cc21cc43dd8de10a5648dc23d84a680c706b4732847100c506b60d6828a842f150c23141ad835a13e410b41af895e3d0a0d6c1af0f4206b410bce5f08da02d20d7c0291e8e1c040d08e2e835b53f43ad8e630353165473341a5998600a404087670a5e22347f88d6c82af128c07040138f361c6c1f7801302ad065e079847121ae35b20b4d4d3198505867ba81968297120445b411589ea13e473390371be1044e1908cc2817b03cc19040b5a6ca3982059c7cd0a3d02be29789908133106c27c803ba0ce1d9a014c03b19860c1c01480638b3a398a01dc0291cc6111c0148e63005b16547338e651e4a3974148843d1cd2397c3ad879d0f32403c8418dab272638f2015c145028204542744029805600a47e88cc2805300b4014802b01e6166473290d704b100b6014802b015e39cc661809901e600a405781e100c602d405e8387183a00ac739803b1cbe097c48d82850506394c5a882c5005902be0158fd10076397c0e28df10392399c27e8029094a330c25b850102d236ac0a285210015018e014802b03b239cc661806301333ef40598dab003a05a40b08df080c73074079802b005207647398cc301da0e1c01d8e5f08fe019c142891b1c7a09f41418e5316a23f047284029805606a46d58099198605bc73280ed034638bc0d781b10076397c23f806701e630742c98e670d8a06ec0148e5d00ae3d0489a80af005a394c13e86fd052e3942014c02b035236ac04c8cc3007a00ec25284b71cbe044c031802b036230740d786c50132330c07681a91b56068c7178109032600ec72f847f00ce4ab410b8e5116a23f540148e5a822703b423f81a481333f44015403b80563f44015803b015a36aa01dccc30076397404c924100c5026666181691be207140b2803b1cba0a34819814b183a0c340158099094a03cc1fd81130baa06ae369864082973d0c031c4691cc100ee0158c1d076602b46d5816902de37c473281c5086e4a3c0b2918d061a3d0c7608e671c5e153c730852d1cd2001c21786a5170d00ae16b8e5d0056052c06e8253198614047078d6d029607247338253005637c416b8e5d198614040b48dab09ca071c72d803b00c603a40488c1d1cd20c640a281ab035a442a129c2d71cba03cc150414b805637c401d82d71cba35b425280f30612052c732850102d6330c6d58ff91cd2102421c82531cb60abc1cc8385056a0782129ce5f09f2008c03180e9012206f41298e670f66) (ReplayFast.packedGroup 6 0x1772029d00b009a014c03382b10ce202069b88f7e80cf0134308839f00fa18ec02981cc809b01340338611073a01f431f805322cd01f633886111e55019e02686110ce2019c31f859b2431019e9ee804d0676077c0ec806700fa037c042407d809a07649ee833b00ce1fac338861100a64862033c0d101a618ca026c6110c7a18443389499009a4f74033861103c216140e38fa70db5019e308949b0b8a0b9c0f040638aba094202bc59b0b1e017431f4055933e25f2029c5990b1e0172028c1f125e1011eaa08a8a80872b241028b028083040460c403da01a50040c1403b8fc60c6a016c99b040a262a014c5670425004e31c80058afe035415e86da800300b472e8001007610d473180051cc211ac6b687130766015c0148013198610240208dab007a03b403e86fb1f92064c3868e2f021204ec2668050805b00b4732803b081201046d58013198600f40028e61005230741d484d508d2398c734810b1c7a010c37d8767010206946b6852f00aa018a021c0411b5600b473284d50052004c66180051cc20ea4734810b1c7a03cc7e4846d1ada42940c981a3008e42ba016c03b00020014730843b086e00b4731403b80ce398c00080431e96008401d8e5d000a39840798c1d08da014c6b64067800a398401d802c808700ec72e8001000a398424984691cc500ee00083b31e96127c733952d1cc64e947da8013198600147308029183a00ec8c69093061a38bc2a7852d1cd210bc4e1403b8002127c7338013198654b473180ed1cd611ec0208dab007a00147308097005237c40df803b1ca60a7429784be807739ac000849f1cce004c66180ed0b8601840028e61012e00ec0978e5a80770e6490b93110b51004e00080af0026398c0028e61005b11a472e4013888e00b2000c0411b5600a40098099000200ec7928e5d088e39944d784d5139d00ee6618245008236ac01e80010132004c0028e611cbe0eac03380970052307401d94f9016e35b43d281a30e0638bc0409489021203ac3718e5304063d3471e805521f9000612480431ada398c00080b301da027a059c0051cc2004c72f94f90f4a1c0c0218d6d000201046d580292912027e8388cc28027004c04cc001038a03cc0f08165231a4cd2009c001000a39840208dab0052064c0098cc3007a0264059918d1c5e164c2ce8e671cc612dc0dd852d01da530a04cce65000207140208c1d0132059418684010fb21ce204cce5f1cca13d473380130b2a1142028c48f07c5004e87d8001808236ac6f88107000a398472f84850052000473180511cba11b46b68013240a02d40d44013808236ac08380051cc21214014804b1ce61c3479f81931c5e39940db840d09f242bc009871680a337c40008e631cbe027c6b685951cce06fc04c8cc31e6a399427c80411b5600147308029294e1c943d2805129f102660028e610052167404c8e64813f37c40008e63000a398472f8485008236ac0148c1d0eaa068c71781b7013e394c7928cc3007a03ac05e859d1cc902f620d84f900fa004c37c409f8eaa015c031d0fd1e9900060208dab020e00147308e5f0756019c04b802901e611ac2348d6d1cba015c389910d0e1a064c71781b700c603b40778cc31ca63cd413b82811cca394471e84f90002079c3744063836e01046d581071cbe001473080630e3a1c7c39984e302fa0a542968e6703921ac42518e6b053a0a8c72982771ca1018e0db84a5008236ac72f8029294e13e47328f35198612dc01e807d02f61be2029d1851fb63fb41b54051883239a2023c1091c5d0016023859d000a397404f802901e6398c05e8cc32ae61be439880b300a2397c24c83bb00a6038404d81b5199238ba029c0f30052027c73180bd00a2397c24c92411cd2014c6f880051cba330cab986fd01b6398c66180ed00c203cc0318e5b037a531c15d86ed193e3942031c2bd0355014e0e281652116480402940518052001472e80bd198655cc37e80ed00c201446b68047017e37c4819918d038a0074717809301ca06ec03140e588fe027c079879f052a038424e8e6b02aa0a7472891af1ca502fe02380b30052001472e80bd198655cc37c871b0ada018a059c041016636aa05ec051053d02d62b684fd0e4a1e948644005800a35b4028c0510085018e2c98e6680a316740234005876a011c0208dab005203cc02b8fdb03260144661803d00c610242208e6301da01f437d8fc9000a0f8c266813b0167041c0848214800b03cc8868209000a4ebc02b80f31fb6126c0c38f9a80c7015c0798fdb221a0ed41ee830b0de5014602b80f31e66011e02080471ada02cc0258063016a397421c8050816b02fc0c980630776126405a8e2f017a399c0dd80411b5604247328029215e1c5c398822a817f011c6b680b3009603cc7ed4063808e35b4059804b01e63f6c05e8e671cca397c27a83cf008236ac05a8e2f021200a40c980631cba12cc2958e6903c613cc2f389e0816702f473380471ada399422a8c1d198603a405f80eb1cc6394c9b290cb1cbe106c84784f5008236ac01487550426397426a80b30eb502f605e802127c902f6a8a8e5d0782126c0208dab016a38bc08480471ada399401480f3183a3f6c0c990af0e2e1cc40d88ffd09c20f0c295817d036e06e46f88e5b0622058a05ac0471ada03cc0728e67016a064c8898c8c816b)) (q (ReplayFast.packedGroup 6 0xe8418740d581aa03fc1908f5b09a103fe7988f8f03ba03540d3822f0205035679881dd0196008c4ef839d074229540968003014a2bc414986bf01a9032e0ee8f8f019608bc07f8230819707740828ff1214a3fbc06540d187420342065c0cb019a132a082cf311fa2040e1d080e681ff007c52040ef82de04c2076d579025a04cc511400b8016008c4ef403788063ed491e400b801603b42f981dd1f1e01e401b80ef04364b840918f8f01e608bc018816306e503ce666816b2126320a077c12d144900de00580372966113c0ac841e806f002c03c80ed03ba3cc47c78037028a31e428b8b2104360e5c6358ef71fee23aa01bcf8f006e008c59740378aca03b406a82dd001617cc03c821b0496008c01b40ed83ba3e3c59880ed0aca03bc00581dd1f1e2cc4076835725a607745e089e100f20f7c02d81410b16295c7db8af31c6208140528c5281df52cc7fc84f081db278452b91ed0ef21f14096800b173e145c02840d181a21182075c80d1f6a10aa074cfd121420a4a072c4af26bd036601183da81af054c1f58511041a386c8068dd881ab0d3cabf40cf87f213ec213841b1cd901fe2018405006a08ca036cfd1009e089a01bc20515e10056011806d019e00dc0248015063d01b601180cf0d5a00dc024860b00da084c809867b00fe172c49582ca819f008c5e1851313dd00de01b80230e4100de01b8507019e035201bc55501b2012401b8bb90a2627a201bc15b0d3620743b985510a0e00dc10080d724c2458a06cc55516b9035606a80d90aba155452940db8b620d9a06cc0d50a2615742aa897481ab035406bc02307cd035600285070092034c49790f302460f4c110821304021da422b9319015d034e011845881a3034c24580d102d6035a069c859046a090411d8d9681a3122c93d40998132068c41940578b32015a067c1890021031e09980ce818b2a4c5448a8d232e2a3c30c80c6817f008c0f786632a8902f6011898a8133070c04c40b79eda11d202ec05d1d91015608c805481671a4c486406b80d60702055c3010cb501be011820e80db080403a4063804601bc055806d11ca1bac7b98063138902be003900880c702ac571806316de04cca0982f280df018c2ac8b6e80c713140378b4b00c62c5c1ad800b05ba02ba031c06307e22e32031c2e3000e1314804881f01562b8c03688e500c60ebc51e9451170501be055806f162e0c7403d8b8c80df2e2c0558ae3098a0bd40378b8d03ba148c51e8255212e02945c48aa5041e186410d82051ad654446b0406f85ba131434180ab11ca01b402484ab1f321554457812300de2e0a055c61301662d2c05b8b8d0cde02ac2818b6e815702cc5a580ab162e02dc5c680bd147a04dc309916b0aa20b74036839b1f1102f6309834b28dd02de0598b4b03ba13140249009103a2e2cabe8a3c816702ac059821f171902ce1cd834b2afe154426280ab162e0d6c341861300da4e147d740ab815602cc5a540ab9f2602aa059c2e3069613140598b890cfe02acabf839b0aa22e2c30c85a3016e0d5419f824f098502de262806d1f5d02d68558190816702ac1cd834b2afe154484b866f0c2601b435b87930b2e0afc1c740ab971a2e2c1cd80ab06aa131433b80070d36207c40e957d075e28f42bc8b82815f01944e240ab800e13141a5861300da050c2b585cd16de02ac3918b830aa60e6c25540ab8696184c2e68b6f098a19dc34d881d00da28f41cd954681471b9c000409f8c16478204dce47105632ca01cd3f1007102161008212802300448794013a2de148c08140058f4e0012004c5ef14b500168f2857f0abe002404281db0342544c2a58663000a041400940858012237c0a2400985ee47942bf855f0046021443280d91bca149c27f92ef072a1674004817501f20bf2042c09b013e071c035800d23ca15fc2af862b057a161c3f286d301f20cac46f813f046200043f1918d0109026e2bf855f0136035204fc57f0abe1b6c04dc66303fe151a04cc1a30ae902166da8c6f1b1e08ec1c040818ef205e41644059a70e0ccc354402b87a61594051852100b200aa03ec36906ee003202ac30302c5014e105825707d65592028c55923c64a0c1e4800a809b52ac2dd402f85c61a1a011c6110ce2008c2ce85990c8640ac04086110046167432185990645008e01786110ce2008c2ca858f07fe190c31d9101221609fca3140238c2219c402a84af0b364cb4029807d00a2021430b85db293219c4308839306aa00bc055804d06864dc401188c301320034410809b054a0e2a04dd36911f5026601188c5112a258410c8944810b184402a859b0ce201f40288393005e247c31e827f2315015602e863a80a318443618671243200bc361859f095e247c3888085095a02ac02686110ce252649b882a703c2014404d81c5068e2fac3358f59001a3b8c06280550075021602692d880a71784029404d8c2219c4026859d0b363cc47be92b306650136308900b009a4c941ff805c809b18442cc864301fe402c0178671275a440413f90e0805f00bca578611227e1664330859d0c8619c4880943d0c2200bc89f859d0c8603fc3388599220240ac80593dd009a459487040678cfe499a029d32d0255013641981e1070618ca017c05300ce013407f93dd0c2212bc2568637006e16ec33485af293600bc15386d30136) (q (ReplayFast.packedGroup 6 0x1cfc001808f0126025c048809512321dbc44785590ac606246b1921917fe1c8c32f8c171826126ca778d6700fa09ec0544057903a1f543fd8093012a24f44a68f0f0ca2027a02ac02311d9012e00180490027005434f40038026000c01188bc8027008c0098037840a22b2009c05501260244011886d025a0582001c013000615440874003802619bc6b182870126025c02e87410e7a3dcc7c080570026012c34580370cde000c4458917026e47ac1a588d706fa17dc9ce837b26d20b8c059854109ce00942ea80f080bb00dc001809301220174445876f122d017600180930122066c442885102664524286888880af44a429a84bd1229012e0258003112e00dc4a38093012e024449d84bd02b9012e02a80370126025c04a804b10021f6c02e802300ae155c305875080af00dc49e404b802600dc02b805d0046012a02ec093012e250c29b89328097024c04b8095261624f419a91290d1a012a02bc0370026000c0498097012202543ee874500462534985893d066a155c346819d2a8a368202ac0030046223a025d545123100de009866f0551000e0018012804b1a3c12d40038ace4594001401f800a4efa001c01f0ace009429380371ac601542cf81db0006017c056848d078254549f291ef2699000e2b3852703b6252c2cf86c1286a000c02b904703660084025892680af026402b922903d63e542254057812e02446c2846f1b01000e36085270ace025c04893f5221a07b40018d8709a616dc430816b190a356202ac4af004900de012808f0a4e12bc1ff805c804b00941a6946f1ac600dc0118559123100de0118555117624f2012c34d28de358c29185930ab251bc6b185670aaa245c0c4813e803f004c00585230126024400f886103ba22147c988d30aba20ba00fc00b0a0e007c01281dd10a100960058507003e00943e3877b269207747c9887e804b002c28381330a4e014200fc55b003e1d047b987c1026e456a00fc09301221dba009c02312a100460e48156801707740058565002602fa005c1dd1f1e424c84b8145002600440058f8f003e21ec7a190c1080a01fc7da84032412167c06680210aa23f6c01b802500c610cc10d95790a3100960a28024806f051412b803700aa015a00fc145002600440058f8f003e095c11b803700ae4b8402a405796e2132458c405580f2144463c4037846e095c03189ab13aa0b741e4850923b9007e009801100163e3c02b84a5003e018c0fe80a107d617cc9e98089045e15ea00fcf310026015c0ac814500223e3c1d0801f1eda015200fcf31028a004c02b81590742007c008800b1f1e0344a9080b7040e22446c58023006d0286009815907be018a00fcf3102b212940a2801100163e3c7f780f70eaa3f6c00f822f01a2018c0fe83eb0be6033c10d808986b2269202bc01300ae52cc075806280af004c03192e10171004e79880130d7e0e8402b406b8472545a009c0230026077c07240139e620e84a1a80111f1e19bc035801300420b3479c80e6802750d400984070952167a035c23101be540201bd541006e01ac0a980cb09ea3642035cd29005a55047bc84b080ab08f4187847700a500de10283170059004e24f88188023002c02a80bd006e144403181d503ba0044009806b001602f401b8511029e018a035c0bd0112097450287790e8602f4096819f014a29f2009c05503ba0ae2008c05503ba01ac009801080d73e3c02a800b017a00dc2b281dd0a22018c84c81d500d6031201bc05503ba02f40058f8f0142035407a803709be0fcc5448a8f1d7e01ac549403783ba035402a80d703aa205c01b80ad0e8d035e02a803703ba15942c581ee81ab041405080bd0016035c05080bd001604b46c981511e6202f4050812d006e097c1c38397074237346dc829b06c21e1c3b682c6806f028402a80bd00163e3c06a909301de04b4065909703aa2a340318037260d03be7c7800b0142035484980bd01af054c0968d9281ab028402a81dd017a002c7c78123201a069c08f80d701fe03bc031909701a903be0d3900d017a047c06b90991586403405e8153034e42641178df5023e048c07785c90b8e386c4548e2881ff3e3c0ee800b017a0154050900d034e047c40880d7008e29dc7de80a51ad1035e091909703aa018c201813d01ae29dc1ec8a8c81af054c06b95271ab903d60ee827500a902860ee80550aca028450180f5002613041ba40a180aa1594050812303ba21f47c789f9017a002c25e86890ad615bc4328a0a814316dc02acf8f1e62002c0ee80ff020602f4063814503a2447c3de877d014227e40a982dd1f0e0d246c9835500a902860058f8f03ba03fc08180bd03a2447c3e3877b0e8a031c0a291eb05e608040508003014a1d1c53b40a18142067a082cf8f2125040e05e89ff06c607dc54240ff817a002c28680f380462ac202ad11100aa0d02077ce27201a378a06ac0d71585032e1078d931b4a054c023400b8016008c55c406d8d5e0532005d09701fe3e3c79881dd00460354597821b00da42ac0b18f6d102e040c00580f3074203ba005c1030046035410781dd102e032c0058973026e089c4e783d508e5040e07f8f8f03ba008c06a8b2f043601b485581631eda205c6358daf1b1a05b44ef406d80da083a07fc02301aa083c0368f3103ba008c06a881713c2295c0968f8f1eda) (ReplayFast.packedGroup 6 0x1f40018387108e001a00fc00700fa01bc345803f174a04cc28b8bb926b6027a001c0230076000c00f83e515f1007e0038023157e097c3478003003e0e241a682e303d200e4aa282788073081416082e91e41007e01d800704be000c01c9498800f00ac04a800d012a007c003802b00462d7c00a8139157d007e027803b003d013e0118af880570774001401f87ca000e037800300c6016400f8213040200ac0488a5f258a015a00fc04f003e01660018063012a020c02c400380060254027812d02b6146c042935280c300ec9b8401f804618c45d24003809e000c04180888007051409680030812008c0308079003e145c5d2406180462afa00fd2e118f1000e291811d0a0e000c5cd80db004e1ca40bb8079156d000e2918507003e018403c807300ee04740418a9b14060bec557911f1206009c90984b90f7a1f1c32982df05c21ca43c787cb0e8a05c40cc815103021cd439d8737012e1fa41f483c707625394243857700060d741c5401f8076020c2918145023a023c3508507081205dc394877305de0b6c04d88330b3a0aac00f409b88124b82047c409106616740478c6f1e6a021c2c6809c811f102403891a3217231c2041c083266a026c04a82130386008c047409b9f26020a04ac02317a1020e011808301232ce402482728107008c5e8804100de020c02e80230121020e0058523009a018c2838a4716462744092815323da1de40418aae81230c4c26440838e5a05ca037c02313d101760118b38809f008c52f404d8a4e002a020c023177100ee02686710d7a1ae401d804f041e445c0f8861a807700ec03780830cde19cc3f1866f19fd00ee026900f0d72010435e805d052601bc338866f007501be041804d01f2010433886bd0cde1ae4074807b066101767e8804d812a01bc04886710ce60f6c031805d009901be257806e810701bc041895900dd0256037866f0ce610fa048c06f0cde19cc041843f17ed020e3378673095e1ce2037c041076d017621884271881013661f842918950106337902d0082012461940418cde19c402080a7020101060538671041e01041d088e0809747ac02340418ce219bc10780408077040460340398d161b0499082e306f600e200fc2c305b231ca008c02f00222ebc3378ab1270e05d400f83e515d612c410781dd01420b044e98079013600bc5d7801f0cde07740089387000a0c9c0f98095045a02ca00fca49000a0b94008802f175e4e1c0ba8ab1003e141c4e98da100f205dc394873f0ee606648f682f302f22c941b784b0803f00440178baf270e05d40028ba5212e2eac5ce83f707d6007c5d6845b1dba14444e9403180462e72017c02f0032015c40e803103e6004487c802306a6020c31c40318062008c00293810ab2508440240318046001410e8279100a1abc5d240178b4e16944348016805f084c037801902fe184c00c81f3002243e41c180050d9203847f58625042646f41bd802e802300ec34586930032008c59f865907ca1a2c3498019000a1a4405d802300222f5c33a803122be1dc4a738a6c80771a2c34980190d2202ec0118011000a2f5c33a810104221a2c3498019000a50cc0188b3503ca004a018c0230d162ebc3498019817e0032008c5a317c100261b68ce3069200140ee81df00124ecc36c837d002100260ee8091017e0014026836d0032077c0098f6f0692198c33288ef1ebe07ec0c8801d00663f6c23280310fc600ec004804b00ba030c24a83e30a31030e2c5832d2121002605f8bd70bea175c004850d0ad100c60028191006207ec2e685651dc6210c2c987a90dba1854a04405f9ab6017c4c48d728183404402b40bf804602fa02ec3a100b902fe03d94df069e020c36840b98c162cf205bc6ad0c164cc205ad437064d02be307831480eb001c03a40ad8aa217ec43940a98cd645ca050c02316a9027e16e91eb0d121dc42b5877d0c5e1b6a04cc20f042501d603a86450c9e3fea001c0030185005e0018016812f000c37240918016164c04840958f060c1434592170c4a258a049c523001502461b692ee807f01f401f802302ea4e345e8403f807e077410982010046012400c8769167100fe01f8023001a001c1bd817f03e648d43c193810c5650845e68679202618e4176403f801a1a5c198803e811f02d499a4089aa8a0ccc1b2407f8c1601d203ec02317a5009e099802680bf356c15982651c8d01761d18ce3059d00661c183712422257c0ef801880ab00145f2404d804617f2025d3bb031500de0f989088027008c4f8400f8d560f5a001c00300462532001c0030092003c3fe881f0025003e001800f070e003401b804b066a1a543568093012e02540268955015e182c40e86050faa16843288f0f127a0b8c060892d12310136001800f070e003434a8049012e024404a86710b564f7411482e3009a0d44742826f1b11013630885ab009a4abc9ee86710006003c1c3800d0d2a01240478097012a0b8c1dc84c713b207c4742404b812e02542d1860b0c0900de0118037066a012c40e87fb0006003c1c3800d012e02544a685a306f60fb430340378006003c1c394430019003e001800f0046012401b934111b100de001800f015e001c0118055006e255202bc007002500de30e8015242a0cd2007c055103a008c02b87630122025402e800f117a4e0401b827080bb)))) (q (q (ReplayFast.packedGroup 6 0x2c0394055869a015405d40038016159c2c9834d00aa000c0eb80a8808f0014354804680a300bc01b4047808e3adc02e80511d51017602e8065089e33ca032c05d008e3adc0428fb51d4901760028047212d014604b806519e652cc752404780460144752804b008e07d2028c0d90097148c0024047800a012c67986f7008d012e025804d8dee0012025c005201e41d49708dc51c0605ac2938eb6808f01c4023909301c5011e00280470a46149c7fc8cf300f2008c0354047800a3adc20080471b8a4034701816d201e33ca023c16f02d633cc83a8e0280773cc4002403780462b22018c00b01120012010c00b064d003e00780230021003e00780230016028499589d2801f003c0118b24803f42e47a18f4b00420ef4043807f006d003e07980050106034c0188023286e00ec02e8079003e00446d0856f02ee004c394800f15d500ee01189d2803f0014a1b80230106034c01882e313a600446d0805d00f205dc34087290e4e1cfc0078f0503322bac9948f8c80170014026801f004600ec0058009014d002e002803b041e024c0ee81450016011c056807b00da31a42238da2808f083c04981dd028a02cc6d3403b800a083c04981dd028a002c02380c11e6a1edc01d8da11b4d00ee0028051012a024c0ee814500960c94056803b048e40546cd40c1812607740a280ad1b3d014604981dd028a02b46344047800a077404a83250016141c02380a7019234a2025c005017a030409980230016141c049804d07b60a6402887c70ef6007c0ee8005012a024c0a28023064a083c0258d9e8183024c07940a7812612c204ac005019a01340ee80930166051403a406b87b60a64752403b80d600ea048cfb5011d01fe7a18f4b00fe00cc062407f812a029c03f809100da030465240919d9a14b4719407f812201ec03f40a7814e024403d8d0a814f34940368ed2812b029c0a380950185023e0478cef011e031c75740d180aa53b2067c133004e0b52066d2010009032e7da92091d2a025474d40c781223aa2052d0970009027603c824c8133086c17c408f8132023c04e8cf28133029467c406380c633b404c8ea080c7018c04a8cee81373a5404d8e96818b070ca9a40c39c723bcc2968eee8183346c2968d24817f00bca5b401b83ba006a05dd157000502362ac80690012137203acdcb00ea36fc7da8dc1011e02746378dc501fa023203ac07b00ea37149048dc08167077404980ad80463682053cd2d091232aa049c0930009001e257800701260222052c0991d71027e29481270d49018e2058062813b1054031409b8822018a04cc41700c5025e20d8062812b108c0314091885e018a047c41d00c50216213806280f301e403140818be6018a03dc42100c501d6207806280db10a403140698a2e018a032c40d00c50176288806280af0fac03140038a92000a02ac189000500460088bb080530d34014404985fa018a01ec35b150d00ee634823f1b2d00be041800480530bac0c2401f8c260d3c0ee91d105a6072ca6f9379095a12d415b85d08027004c001401580ba000a006c00d0159004e2af8060800b008c002800d8046004c00680988027004c006801f009200545e3867b0d322074537957d17c5007e309800d005229ac0249009026a2eb42ad834b003e0b8c01d83cc805301842a880290402007c3058074803314fc001400d801a0154001400d80920064804881b1e0a159c030818900f6003401785788033159c0308013009200f45818055000600545e3867b0d32209c3c980190af255dc1aa93c916d1015600980410c1224142aa80c1003d00be1aa915d027d006603d800c8027008c01780550dbe006402b881f0025015601180190d2607cc1c190f90426083c8e6861301c21b24837403d80460154502803d00ae2074abe8ac480ab00f4011834d158a1ab402b881f0c161bac1d7855900062ac447482e328a100f6011801e806f151c0014013a7020ebc032400f8e7e29245d8819f0d5609b2004c3c900c50016002805517c2000c0028bc5075a41ea002c0370026003c536812d00122d9c00285fd00061abc2ab8084806f004c0078a6d025a2cfc00285fd00da000a007c5fd00d20d34004800f006e0cba007c00f17c215145e285ff00260bc459f803d1c0101a600780030d5e064c00980950bfe2ebc13c8069282215ac9b48b3e80ab023c2af80610982003c5808a6d014a1574464810100aa063417980810a99023e5d7809117ca1aac0078a6d002604845e240859ea64dac1aa8199033e05e4135924916010156042800f80aa023c0078b66811f0e1c04740958dbe29b2048c55f00c220da034c069175d023e0ee8b66801f2b1c2af8061160220dc08082c111b6003c59f818f14d90216536812d13e101761a5861300b9020e90d859301061a2c36d9203072e50f2041d38f0d161b6c041921b0a4e018c042808f25c20432047d21b0a4e148c06c40858d164e9490182ff0055020e2ce921a80ff32842968d0480fb031c45f407780c6008c17e407380462d62037c579000501960028002807700ec41c405d8076497a02cc03b07c9013e01d82aa808300eca4c403f80763192015c03b077d007e00681dd017e2414024821304021da459e845700fd001e01184ee8007008c0158b5f00060174003806f05ba0d6c0328040800f000c02e8023003e) (ReplayFast.packedGroup 5 0xbe44208653066d00061a580008053025c1ad8a8a804b156c0674021a662193432791de800b186400280231589001600380230c3201ec002807913dd001630b8619000e170c03d80210102008c0028d1700ae2f0a010c08b1056056405f4005a41210142da86410c260302000c0050001007e0558000803b029c003401b814a1674052859900c2028400d80b3016a0b8c015804f274a0304320401b814200c405992e100ed001e0108000800700040178007000602b412f814501a6008c059820f003601b401b80690d5628142ad801d003e09a41339154803f008c6d292e10b3a03142c98599003e012200ec55b071e009c3c7401b8002097c011820f01a602cc0038003015a05141608079003612c4034872b2039006e6cd882b18d1001e00180bd058202b40118977040a0bcc3bb87650a65000e0018006801701cc00040078046021a001c0030046025a001c0ad040a0bcc3bc87c5012a01746b7802301110006026803b0152008c00081632156046400e80cd2a3e408c806907500164444001802f00ea188c05e8037000e53b409689f906b6024a003c0cd00463a7c00d800707c1002e00080cd0006000483a808e8007100c202803301ba059a000c0cd004a00ec054802f0002113c20280c9019633aa000c03b0096000c01480ed04ae009405480010016014c74b803d0145002e01d804b00060514017800b0721000601d804b000600a40768257015200d4000803d843601f201ac7611dee3eac07d805f05122242014c03b0096000c0a280251b7a00bc005c0bb0015009601d804b00060514054802f00ea201c076835b018d000e01d80a925c2000a00dc09b19d5000e01d859d0006006c01d804b0152027c048401b808e00ec02580a900c6027c202802501be037401f852e800700d40238003005e00ec02580a9003600a49fc934d0e9e016c03180cd080500a6001803b017a00bc01b85670722164c93680290ade0152014c03d00b9000e01780370d5600ec05e804b0b26032405d80410c1200d402380030dea00a406a926d0ade2a1c55685532821035601d804b01524d34a398f4b00c500d62ce803a804b08bc11880350235001601280048017002c86a40d380160cca064c00b0b51031e00582d0818b002c41940c38016135a060c00b295902ee005944c816b0014005943c81674e1c002403f801600fa054c5270009029e347800481431a34002409780162a7204ac00b0141024e00589fa8113002c5194087801626da042c00b161d020e0058ade80ff002c5b4407ba86e0012039c00b016a0012038c00f149101b600789fe80d7141c7be800480cb0014283904080bb)) (q (ReplayFast.packedGroup 4 0x1ca43c781710a620e2a008c0231156025c002825f26863e2c41f877329ce47ac50280450252005400b84bb0065000e01880110032008c0018a7c803300c40088023005e01c400c8b03142e020c010808100562b64053899b00d600a603c8024804304dc0118083005e2c0c3ba807b15b100660188003002300c400c8051000e029c0178023160627cc008807f008604cc16082f30eee1d5c05980810139006633f8005003200b4011809714fa0084545802927463e2c1348559120d008605380bd00d60084366883f0ab2009a010c0a7017a01ac099802306aa01bc2a98635004100b601180070072006401d8355005a04cc01e402d805a266c160834d05c60344058833e807b0064053803d05e61de43e280b3011900f601c801900760d5410282e301a2074c57f403b800a19fc03386cd058220fc420899b0ee61fbc09982ef05e6194c121932280730064002867f00720d5401180c3010e04cc2f540398046030c00c8039010a021c09982f30ef21f14053806b110e01ba01cc019000a1aac16e821b28e2008c04193990ef602ba00cc031000a025401b801905ba0d6c04c4037806203ca00cc01900624f5a00cc031012a0014355802315d62c94160834d05c6019c01c8555003100d60598078806700143c294388057001410d835b2686) (q (ReplayFast.packedGroup 3 0x4cc5618afd040a0bcc3bc87c5011900160188baa800700c403884591b42000c4bb800900d225243078007142d000e0188da108b201c4000800313da02944f78507016d000e01880710002001400d8ac2800300c4011801d0002000c02c8da100d6001e018861300e20d2c009800d099e182c535400580d200a2000c031000200bc0118193001e004400e89f300d60052000c0310326003c09b855b0d5600043b987bf2a8e539c177865509b2019401180b88003001433f883f0d9a000c2e1800706aa000200ac0350049004600185c3006e0144011809700222a2c05380bd00d604cc02c8a050ab60d2c171801f004e) (ReplayFast.packedGroup 0 0x16008c00d8001000a000c02c800113da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33753 : (runProg 6 (evenMask 217) (s33753,get4 s33753 0) p33753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h50 h64 h76 h80 h84 h90 h93 h102 h107 h112 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3808,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R (R Z4912 u84 84) u107 107),Z864,Z864⟩,⟨Z1814,Z6047,Z1814,Z1814⟩,⟨Z2741,(R Z7251 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z165,Z4074,Z165,Z165⟩,⟨Z1114,(R Z5089 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6750,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4480 u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1369,(R Z5301 u50 50),Z1369,Z1369⟩,⟨Z2210,Z6850,Z2210,Z2210⟩,Z3357⟩,⟨⟨(R Z625 u29 29),(R (R Z4753 u76 76) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1597,(R Z5679 u107 107),Z1597,Z1597⟩,⟨(R u112 Z2431 112),Z7010,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,Z4954,Z940,Z940⟩,⟨Z1830,(R Z6534 u28 28),Z1830,Z1830⟩,⟨(R Z2850 u56 56),Z7279,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z247,(R Z4141 u84 84),Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z5128 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z6771,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3107,(R Z7741 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z436,Z4584,Z436,Z436⟩,⟨Z1392,(R Z5464 u107 107),Z1392,Z1392⟩,⟨(R u112 Z2279 112),(R Z6872 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3427⟩,⟨⟨(R u80 Z679 80),(R Z4800 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1649 80),(R (R Z5757 u107 107) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2507,Z7088,Z2507,Z2507⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R Z4998 u117 117),Z982,Z982⟩,⟨Z1855,(R Z6622 u116 116),Z1855,Z1855⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7497,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4235,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1193,(R Z5167 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2115 121),Z6807,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3208 126),(R Z7780 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4631,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5498 u50 50),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2334,Z6894,Z2334,Z2334⟩,Z3454⟩,⟨⟨(R u7 Z725 7),(R (R Z4840 u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R Z5802 u50 50) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),(R Z7130 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4011 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z5031,Z1077,Z1077⟩,⟨(R (R Z1920 u102 102) u117 117),Z6726,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2955 121),(R Z7591 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4364,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5249 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2171,Z6832,Z2171,Z2171⟩,⟨Z3318,Z7823,Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4716 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1574 u29 29),(R Z5628 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2380 126),Z6946,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3525⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4871 u76 76) u107 107),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1762,(R (R Z5858 u50 50) u117 117),Z1762,Z1762⟩,⟨Z2659,(R Z7165 u116 116),Z2659,Z2659⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3822,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R (R Z4917 u84 84) u117 117),Z897,Z897⟩,⟨Z1818,Z6115,Z1818,Z1818⟩,⟨Z2772,(R (R Z7255 u28 28) u116 116),Z2772,Z2772⟩⟩,⟨⟨(R Z190 u84 84),(R Z4087 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1123,(R Z5094 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1993 7),(R Z6754 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R (R Z7695 u28 28) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4495,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R Z5309 u117 117),Z1375,Z1375⟩,⟨Z2244,Z6859,Z2244,Z2244⟩,Z3380⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5693 u50 50),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R Z7025 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z4961,Z961,Z961⟩,⟨Z1834,(R Z6546 u28 28),Z1834,Z1834⟩,⟨(R u120 Z2858 120),Z7289,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z287,(R (R Z4154 u84 84) u107 107),Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z5136 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u112 Z2061 112),Z6776,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7749 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4598 u50 50) u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5469 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6878,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3433⟩,⟨⟨(R u80 Z689 80),(R (R Z4807 u50 50) u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1666 1),Z5766,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),Z7096,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3939 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z992 u28 28),(R Z5015 u50 50),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1865 u116 116),(R Z6682 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2940 57),Z7518,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4320,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R (R Z5182 u50 50) u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2128 121),Z6812,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,Z7800,Z3231,Z3231⟩⟩,⟨⟨(R Z491 u90 90),(R Z4675 u50 50),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5589 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2344 u125 125),Z6898,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3498⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4845 u76 76) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u38 Z1723 38),(R Z5809 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2623,(R Z7134 u28 28),Z2623,Z2623⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,(R Z5042 u50 50),Z1089,Z1089⟩,⟨(R u38 Z1925 38),Z6734,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2962 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4434 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5268 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2183,(R Z6837 u116 116),Z2183,Z2183⟩,⟨Z3323,(R Z7828 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z548,(R Z4734 u76 76),Z548,Z548⟩,⟨(R u93 Z1581 93),(R Z5642 u50 50),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2393 126),Z6955,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3546⟩,⟨⟨(R u1 Z823 1),(R (R Z4877 u50 50) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,Z5868,Z1767,Z1767⟩,⟨(R Z2663 u116 116),Z7185,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z4927,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,(R Z6195 u28 28),Z1822,Z1822⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7263 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4100 u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z5100 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2007 71),Z6759,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3055 121),Z7714,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4510,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R Z5439 u117 117),Z1379,Z1379⟩,⟨Z2251,Z6864,Z2251,Z2251⟩,Z3386⟩,⟨⟨Z647,(R (R Z4766 u76 76) u84 84),Z647,Z647⟩,⟨Z1634,(R Z5698 u117 117),Z1634,Z1634⟩,⟨(R u112 Z2485 112),Z7046,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z4982 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1838,(R Z6559 u28 28),Z1838,Z1838⟩,⟨Z2869,Z7367,Z2869,Z2869⟩⟩,⟨⟨(R Z297 u102 102),(R Z4170 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1165 71),(R (R Z5151 u50 50) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 Z2074 112),Z6795,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u62 Z3181 62),(R Z7753 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u26 Z454 26),(R Z4604 u107 107),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5476 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2318,Z6885,Z2318,Z2318⟩,Z3441⟩,⟨⟨(R u80 Z693 80),(R Z4826 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1680,(R Z5778 u50 50),Z1680,Z1680⟩,⟨(R u121 Z2547 121),(R Z7105 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3975 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,Z5020,Z1030,Z1030⟩,⟨(R Z1869 u116 116),Z6715,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2945 57),(R Z7568 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4330,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,Z5209,Z1222,Z1222⟩,⟨Z2143,(R Z6816 u116 116),Z2143,Z2143⟩,⟨Z3254,Z7808,Z3254,Z3254⟩⟩,⟨⟨Z500,(R Z4687 u50 50),Z500,Z500⟩,⟨(R u126 Z1542 126),(R Z5608 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2348,Z6905,Z2348,Z2348⟩,Z3505⟩,⟨⟨(R u71 Z748 71),(R Z4860 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,(R Z5826 u50 50),Z1746,Z1746⟩,⟨Z2635,Z7146,Z2635,Z2635⟩,Z3732⟩⟩,⟨⟨⟨Z141,(R Z4030 u76 76),Z141,Z141⟩,⟨(R Z1101 u30 30),Z5049,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z1937 38),Z6740,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7608,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4450,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5279 u50 50) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2188,(R Z6842 u28 28),Z2188,Z2188⟩,⟨Z3333,(R Z7844 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4741 u76 76),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1586,Z5667,Z1586,Z1586⟩,⟨Z2415,Z6976,Z2415,Z2415⟩,Z3563⟩,⟨⟨(R u65 Z843 65),(R (R Z4892 u50 50) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5998,Z1788,Z1788⟩,⟨Z2675,(R Z7217 u28 28),Z2675,Z2675⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z4932,Z917,Z917⟩,⟨Z1826,(R Z6362 u28 28),Z1826,Z1826⟩,⟨Z2836,Z7273,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5118 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6763,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7735 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4567 u50 50),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z5449,Z1388,Z1388⟩,⟨Z2258,Z6868,Z2258,Z2258⟩,Z3413⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4775 u76 76) u107 107),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1640 80),(R Z5704 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u112 (R u80 Z2493 80) 112),Z7083,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z974,(R Z4993 u107 107),Z974,Z974⟩,⟨Z1848,(R Z6594 u116 116),Z1848,Z1848⟩,⟨(R u120 Z2920 120),(R Z7390 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4186 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5159 u50 50) u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z6802,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),(R (R Z7761 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4618 u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u93 Z1485 93),(R Z5482 u50 50),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2325,Z6890,Z2325,Z2325⟩,Z3447⟩,⟨⟨(R u7 Z719 7),(R Z4833 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R Z5790 u50 50) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),Z7124,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3990 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1051 93),(R (R Z5025 u107 107) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u38 Z1877 38),Z6722,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u121 Z2949 121),(R Z7586 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4347 u50 50),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R Z5216 u50 50),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2159 u58 58),Z6822,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7813 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z518,(R Z4696 u117 117),Z518,Z518⟩,⟨Z1559,(R (R Z5619 u50 50) u107 107),Z1559,Z1559⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6911,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3517⟩,⟨⟨(R u112 (R u80 Z794 80) 112),(R Z4866 u76 76),(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨Z1758,(R Z5834 u117 117),Z1758,Z1758⟩,⟨Z2655,Z7154,Z2655,Z2655⟩,Z3738⟩⟩,⟨⟨⟨Z161,(R Z4042 u76 76),Z161,Z161⟩,⟨Z1107,(R Z5061 u84 84),Z1107,Z1107⟩,⟨(R u38 Z1950 38),Z6744,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z3020 57),Z7623,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4466,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1363 u28 28),(R Z5286 u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2198,(R (R Z6846 u28 28) u116 116),Z2198,Z2198⟩,Z3351⟩,⟨⟨Z599,(R Z4746 u76 76),Z599,Z599⟩,⟨(R u93 Z1591 93),(R (R Z5674 u50 50) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2426 u48 48),(R Z6997 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3569⟩,⟨⟨(R u65 Z851 65),(R Z4906 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R Z6022 u116 116),Z1794,Z1794⟩,⟨(R (R Z2689 u50 50) u56 56),Z7227,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z866 26),(R Z4913 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1815 u107 107),(R Z6062 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2743,(R Z7252 u28 28),Z2743,Z2743⟩⟩,⟨⟨Z166,Z4082,Z166,Z166⟩,⟨Z1118,(R Z5090 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z6751,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),(R Z7671 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4490 u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,(R Z5302 u50 50),Z1370,Z1370⟩,⟨Z2212,Z6856,Z2212,Z2212⟩,Z3359⟩,⟨⟨Z626,(R (R Z4755 u76 76) u84 84),Z626,Z626⟩,⟨Z1598,(R Z5681 u50 50),Z1598,Z1598⟩,⟨(R u112 Z2435 112),Z7018,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z942,Z4956,Z942,Z942⟩,⟨Z1831,(R Z6538 u28 28),Z1831,Z1831⟩,⟨Z2851,Z7283,Z2851,Z2851⟩⟩,⟨⟨Z261,(R Z4142 u84 84),Z261,Z261⟩,⟨(R u7 Z1145 7),(R (R Z5129 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z6773,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7742 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z440,Z4586,Z440,Z440⟩,⟨Z1393,Z5465,Z1393,Z1393⟩,⟨(R u112 Z2280 112),Z6874,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3428⟩,⟨⟨(R u80 Z680 80),(R Z4801 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1654 u128 128),(R Z5759 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2518 57),Z7090,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,Z5000,Z983,Z983⟩,⟨Z1857,Z6634,Z1857,Z1857⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7499 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4240 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1194,(R (R Z5178 u50 50) u84 84),Z1194,Z1194⟩,⟨(R u121 Z2117 121),(R Z6808 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),Z7782,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4635 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5501,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,Z3456⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4841 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5803 u50 50) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7131 u28 28),Z2613,Z2613⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4012 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5032 u117 117),Z1079,Z1079⟩,⟨(R (R Z1921 u102 102) u117 117),Z6728,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2956 121),(R Z7592 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4366,Z334,Z334⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5252 u50 50),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2173,Z6834,Z2173,Z2173⟩,⟨Z3319,Z7824,Z3319,Z3319⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4730,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1578,(R Z5638 u50 50),Z1578,Z1578⟩,⟨(R u126 Z2384 126),Z6947,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3528⟩,⟨⟨Z811,(R (R (R Z4872 u76 76) u107 107) u117 117),Z811,Z811⟩,⟨(R Z1763 u102 102),(R (R Z5859 u50 50) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2660 u116 116),(R Z7168 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z4920 u84 84),Z909,Z909⟩,⟨Z1819,(R Z6130 u28 28),Z1819,Z1819⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7256 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4091,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1124,(R (R Z5096 u50 50) u84 84),Z1124,Z1124⟩,⟨(R u7 Z1995 7),Z6756,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),Z7705,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4499 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1376,Z5431,Z1376,Z1376⟩,⟨Z2245,Z6860,Z2245,Z2245⟩,Z3382⟩,⟨⟨(R u93 Z637 93),(R (R (R Z4762 u50 50) u76 76) u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5694 u50 50) u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u112 Z2481 112),Z7039,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z4962 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1835,(R Z6550 u28 28),Z1835,Z1835⟩,⟨(R u120 Z2859 120),Z7308,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z294,(R (R Z4165 u50 50) u84 84),Z294,Z294⟩,⟨(R u71 Z1158 71),(R Z5137 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2062 120),(R Z6777 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z451,(R (R Z4600 u50 50) u107 107),Z451,Z451⟩,⟨(R (R Z1443 u76 76) u90 90),Z5471,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2295,(R Z6879 u116 116),Z2295,Z2295⟩,Z3434⟩,⟨⟨(R u80 Z690 80),(R Z4808 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1672 1),(R Z5774 u50 50),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z7097 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3955,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z994 u28 28),Z5016,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1866,(R Z6694 u116 116),Z1866,Z1866⟩,⟨(R u57 Z2941 57),(R Z7520 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4321,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),(R (R Z5183 u84 84) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2131 u107 107),Z6813,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3232 u64 64),(R Z7801 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4676 u50 50),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5592 u50 50),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2345 u125 125),(R Z6899 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3500⟩,⟨⟨(R u71 Z742 71),(R Z4847 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1736 u50 50),(R Z5810 u107 107),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2629,(R (R Z7135 u28 28) u116 116),Z2629,Z2629⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4026 u50 50) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1092,(R (R Z5043 u50 50) u117 117),Z1092,Z1092⟩,⟨(R u38 Z1928 38),Z6735,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2963 121),(R Z7596 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4436 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5271 u50 50),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2185,(R Z6839 u28 28),Z2185,Z2185⟩,⟨Z3325,(R Z7830 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z550,(R Z4736 u76 76),Z550,Z550⟩,⟨(R u93 Z1582 93),Z5645,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2401,Z6958,Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u1 Z825 1),(R (R Z4879 u76 76) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,(R Z5871 u117 117),Z1773,Z1773⟩,⟨(R Z2664 u116 116),Z7202,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4928 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1823,Z6246,Z1823,Z1823⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7266,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4103,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5101 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2010 71),Z6760,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3057 121),(R Z7716 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4554 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z5444,Z1384,Z1384⟩,⟨Z2252,Z6865,Z2252,Z2252⟩,Z3388⟩,⟨⟨Z652,(R Z4769 u76 76),Z652,Z652⟩,⟨(R u80 Z1635 80),Z5700,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z7049,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z4985 u50 50),Z969,Z969⟩,⟨Z1839,(R (R Z6562 u28 28) u116 116),Z1839,Z1839⟩,⟨(R Z2877 u117 117),Z7372,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4172 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5152 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2075 120),(R Z6796 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 Z3182 62),(R Z7754 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4607 u107 107) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u93 Z1475 93),(R (R Z5477 u107 107) u117 117),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2319,Z6887,Z2319,Z2319⟩,Z3443⟩,⟨⟨Z703,(R Z4828 u76 76),Z703,Z703⟩,⟨(R u65 Z1689 65),Z5781,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7107,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u29 29),(R Z5021 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1870 u116 116),Z6717,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2946 57),(R Z7578 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4331,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1223 120),Z5210,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2149,Z6817,Z2149,Z2149⟩,⟨Z3256,Z7809,Z3256,Z3256⟩⟩,⟨⟨Z503,(R Z4688 u50 50),Z503,Z503⟩,⟨(R u126 Z1546 126),Z5609,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2354 62),Z6906,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3506⟩,⟨⟨(R u71 Z749 71),(R (R Z4862 u50 50) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,(R Z5827 u50 50),Z1752,Z1752⟩,⟨Z2637,Z7147,Z2637,Z2637⟩,Z3733⟩⟩,⟨⟨⟨Z156,(R Z4031 u76 76),Z156,Z156⟩,⟨(R Z1102 u30 30),Z5050,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z1946 38),Z6741,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7613,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4451,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5280 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2191,(R Z6843 u28 28),Z2191,Z2191⟩,⟨Z3337,(R Z7846 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4742 u76 76) u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1588,(R Z5668 u117 117),Z1588,Z1588⟩,⟨Z2418,(R Z6982 u28 28),Z2418,Z2418⟩,Z3564⟩,⟨⟨(R u65 Z845 65),(R (R Z4893 u50 50) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,Z6002,Z1789,Z1789⟩,⟨Z2676,Z7218,Z2676,Z2676⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R Z4933 u117 117),Z926,Z926⟩,⟨Z1827,(R Z6363 u28 28),Z1827,Z1827⟩,⟨Z2839,Z7274,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4130 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5119 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z6766,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7736 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4570,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R Z5450 u117 117),Z1389,Z1389⟩,⟨Z2262,Z6869,Z2262,Z2262⟩,Z3422⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4778 u50 50) u76 76),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1643,(R Z5753 u107 107),Z1643,Z1643⟩,⟨(R u112 (R u80 Z2495 80) 112),Z7084,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,Z4994,Z976,Z976⟩,⟨Z1849,Z6602,Z1849,Z1849⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7490,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4230 u50 50),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),(R (R Z5160 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z6803,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R (R Z7764 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z462,(R Z4619 u107 107),Z462,Z462⟩,⟨(R u93 Z1487 93),(R Z5494 u50 50),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2326,(R Z6891 u28 28),Z2326,Z2326⟩,Z3449⟩,⟨⟨(R u7 Z720 7),(R (R Z4834 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5791 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),(R Z7126 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4000 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1054 93),(R Z5027 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u38 Z1879 38),Z6723,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2951 121),(R Z7588 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4351,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R Z5218 u117 117),Z1235,Z1235⟩,⟨(R Z2161 u58 58),Z6823,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7815 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z519,Z4703,Z519,Z519⟩,⟨Z1560,(R (R Z5621 u107 107) u117 117),Z1560,Z1560⟩,⟨(R u62 Z2367 62),Z6912,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3519⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R Z4867 u76 76),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R Z1759 u102 102),(R (R Z5853 u50 50) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2656,Z7155,Z2656,Z2656⟩,Z3739⟩⟩,⟨⟨⟨Z162,(R Z4046 u76 76),Z162,Z162⟩,⟨Z1108,(R (R Z5064 u84 84) u107 107),Z1108,Z1108⟩,⟨Z1977,Z6745,Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z7628 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4468,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R Z5288 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2204,(R Z6847 u28 28),Z2204,Z2204⟩,Z3352⟩,⟨⟨(R Z620 u29 29),(R (R Z4747 u76 76) u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1592 93),(R Z5675 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2427,(R (R Z6999 u28 28) u116 116),Z2427,Z2427⟩,Z3570⟩,⟨⟨(R u65 Z853 65),(R Z4908 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,Z6030,Z1797,Z1797⟩,⟨(R Z2690 u50 50),Z7244,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z875 26),(R (R Z4915 u50 50) u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1816 u107 107),(R Z6063 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2744,(R Z7253 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4083,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,(R Z5092 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z6752,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7676 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R Z4492 u50 50),Z387,Z387⟩,⟨Z1372,(R Z5303 u117 117),Z1372,Z1372⟩,⟨Z2213,Z6857,Z2213,Z2213⟩,Z3373⟩,⟨⟨(R u93 Z631 93),(R (R Z4756 u76 76) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1604,(R Z5683 u117 117),Z1604,Z1604⟩,⟨(R u112 Z2437 112),Z7022,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R Z4957 u107 107),Z943,Z943⟩,⟨Z1832,(R Z6542 u28 28),Z1832,Z1832⟩,⟨(R u120 Z2856 120),(R Z7285 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4150 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1146 7),(R (R Z5132 u50 50) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z6774,Z2030,Z2030⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7743 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4590 u107 107),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1427,(R Z5467 u50 50),Z1427,Z1427⟩,⟨Z2282,Z6875,Z2282,Z2282⟩,Z3430⟩,⟨⟨(R u80 Z681 80),(R Z4803 u76 76),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1659,(R Z5762 u50 50),Z1659,Z1659⟩,⟨(R u57 Z2521 57),Z7091,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3895 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R Z5012 u107 107),Z986,Z986⟩,⟨Z1859,Z6638,Z1859,Z1859⟩,⟨(R u57 Z2938 57),(R Z7502 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4248,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1203,(R (R (R Z5179 u50 50) u84 84) u117 117),Z1203,Z1203⟩,⟨(R u121 Z2119 121),Z6810,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7798,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4644,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5502,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2339,Z6896,Z2339,Z2339⟩,Z3458⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4843 u50 50) u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1712,(R (R Z5805 u50 50) u107 107),Z1712,Z1712⟩,⟨Z2619,(R Z7132 u28 28),Z2619,Z2619⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4014 u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5034,Z1082,Z1082⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6729 u116 116),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2957 121),(R Z7593 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4422,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5253,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,Z6835,Z2177,Z2177⟩,⟨Z3321,(R Z7825 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4732,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1579 u29 29),(R (R Z5639 u50 50) u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6949 u28 28),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3531⟩,⟨⟨(R u1 Z814 1),(R (R Z4874 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u102 102),(R Z5862 u50 50),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2661 u116 116),(R Z7170 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4922,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1820,Z6134,Z1820,Z1820⟩,⟨(R u62 Z2781 62),Z7258,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4092,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1125,(R Z5097 u84 84),Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z6757,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z7708,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4506,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,Z5433,Z1377,Z1377⟩,⟨Z2246,(R Z6861 u116 116),Z2246,Z2246⟩,Z3384⟩,⟨⟨(R u93 Z641 93),(R (R Z4763 u76 76) u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5696 u50 50),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u112 Z2482 112),Z7040,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z4979,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1836,(R Z6554 u28 28),Z1836,Z1836⟩,⟨(R u120 Z2860 120),Z7314,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4167 u50 50) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1161 71),(R (R Z5148 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6793,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7751 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4602 u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5472,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z6881 u116 116),Z2310,Z2310⟩,Z3437⟩,⟨⟨(R u80 Z691 80),(R (R Z4809 u76 76) u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1674 1),(R (R Z5775 u50 50) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),Z7101,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z996 u28 28),(R Z5017 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1867 u116 116),Z6713,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2943 57),(R Z7525 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4322,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),(R Z5185 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,Z6814,Z2136,Z2136⟩,⟨(R Z3233 u64 64),Z7803,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4679 u50 50) u117 117),Z493,Z493⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5593,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2346 u125 125),Z6900,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3501⟩,⟨⟨(R u71 Z745 71),(R Z4848 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,(R Z5823 u50 50),Z1740,Z1740⟩,⟨Z2632,Z7141,Z2632,Z2632⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4027 u50 50) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,(R Z5045 u50 50),Z1095,Z1095⟩,⟨(R u38 Z1931 38),Z6737,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7605,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4447 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5273 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2186,(R Z6840 u28 28),Z2186,Z2186⟩,⟨Z3326,(R Z7832 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z555,(R Z4738 u76 76),Z555,Z555⟩,⟨(R u93 Z1583 93),(R Z5663 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2412,(R Z6961 u28 28),Z2412,Z2412⟩,Z3548⟩,⟨⟨(R u1 Z827 1),(R (R Z4889 u50 50) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1779,Z5883,Z1779,Z1779⟩,⟨Z2665,Z7203,Z2665,Z2665⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),Z4929,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1824,(R Z6254 u28 28),Z1824,Z1824⟩,⟨(R u126 Z2816 126),Z7267,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5115 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z6761,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),(R Z7733 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4555 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,(R Z5445 u107 107),Z1386,Z1386⟩,⟨Z2256,Z6866,Z2256,Z2256⟩,Z3390⟩,⟨⟨Z657,(R Z4772 u76 76),Z657,Z657⟩,⟨Z1637,Z5701,Z1637,Z1637⟩,⟨(R u112 (R u80 Z2489 80) 112),(R Z7051 u116 116),(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,Z4986,Z971,Z971⟩,⟨Z1845,(R Z6566 u28 28),Z1845,Z1845⟩,⟨(R u120 Z2908 120),(R Z7375 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4182 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z5153 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6799,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u62 Z3191 62),(R (R Z7757 u28 28) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4614 u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u93 Z1476 93),(R Z5479 u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2320,Z6888,Z2320,Z2320⟩,Z3445⟩,⟨⟨Z705,(R (R Z4829 u76 76) u107 107),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5782,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z7118 u28 28),Z2596,Z2596⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3978 u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R (R Z5023 u50 50) u107 107),Z1046,Z1046⟩,⟨Z1871,Z6719,Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z7581,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4334 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),Z5212,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2151,Z6818,Z2151,Z2151⟩,⟨Z3257,(R Z7810 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z514,(R Z4691 u50 50),Z514,Z514⟩,⟨Z1553,(R Z5611 u50 50),Z1553,Z1553⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6907 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3508⟩,⟨⟨(R u71 Z751 71),(R Z4863 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,Z5830,Z1753,Z1753⟩,⟨Z2651,Z7148,Z2651,Z2651⟩,Z3735⟩⟩,⟨⟨⟨Z158,(R Z4032 u76 76),Z158,Z158⟩,⟨Z1103,(R Z5053 u117 117),Z1103,Z1103⟩,⟨(R u38 Z1948 38),Z6742,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z3018,Z7614,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z4462,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R (R Z5281 u107 107) u117 117),Z1341,Z1341⟩,⟨Z2194,(R Z6844 u28 28),Z2194,Z2194⟩,⟨Z3339,(R Z7849 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4743 u76 76),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1589,Z5670,Z1589,Z1589⟩,⟨(R Z2423 u48 48),(R Z6993 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3566⟩,⟨⟨(R u65 Z847 65),(R Z4896 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,Z6010,Z1790,Z1790⟩,⟨Z2686,Z7223,Z2686,Z2686⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z4936,Z935,Z935⟩,⟨Z1828,(R Z6410 u28 28),Z1828,Z1828⟩,⟨(R Z2848 u56 56),(R Z7276 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5121 u50 50) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6767,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7737 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4571,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z5452,Z1390,Z1390⟩,⟨(R Z2264 u48 48),Z6870,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3424⟩,⟨⟨(R Z677 u30 30),(R (R Z4780 u76 76) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u80 Z1644 80),(R (R Z5755 u50 50) u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u112 (R u80 Z2498 80) 112),(R Z7085 u28 28),(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z977,(R Z4996 u50 50),Z977,Z977⟩,⟨Z1851,Z6610,Z1851,Z1851⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7491 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4231 u50 50),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z6804 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R (R Z7768 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z473,(R Z4627 u50 50),Z473,Z473⟩,⟨(R u93 Z1490 93),(R (R Z5495 u50 50) u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2330,Z6892,Z2330,Z2330⟩,Z3451⟩,⟨⟨(R u7 Z722 7),(R Z4836 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z5794 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u116 116),(R Z7128 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4002 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R Z5028 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1897,Z6724,Z1897,Z1897⟩,⟨(R u121 Z2952 121),(R Z7589 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4352,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5221,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2162 u58 58),Z6826,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7819,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z531,Z4704,Z531,Z531⟩,⟨Z1562,(R Z5623 u107 107),Z1562,Z1562⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6913,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3521⟩,⟨⟨(R u112 (R u80 Z800 80) 112),(R (R Z4868 u76 76) u107 107),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨(R Z1760 u102 102),(R Z5855 u50 50),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2657,(R Z7156 u116 116),Z2657,Z2657⟩,Z3741⟩⟩,⟨⟨⟨Z163,(R Z4052 u84 84),Z163,Z163⟩,⟨Z1112,(R (R Z5067 u50 50) u84 84),Z1112,Z1112⟩,⟨(R u7 Z1981 7),(R Z6746 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z7633 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4474,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),(R Z5298 u50 50),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,Z6848,Z2207,Z2207⟩,Z3353⟩,⟨⟨Z621,(R Z4749 u76 76),Z621,Z621⟩,⟨(R u93 Z1594 93),(R (R Z5676 u107 107) u117 117),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u112 Z2429 112),Z7003,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3572⟩,⟨⟨(R u65 Z854 65),(R Z4909 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,Z6031,Z1803,Z1803⟩,⟨Z2735,(R Z7248 u28 28),Z2735,Z2735⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u50 50),(R Z4916 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1817 u107 107),Z6114,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2745,(R Z7254 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R Z189 u76 76),Z4084,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1121,(R (R Z5093 u84 84) u107 107),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6753,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z7693 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4494,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5305,Z1373,Z1373⟩,⟨Z2242,Z6858,Z2242,Z2242⟩,Z3375⟩,⟨⟨Z632,(R (R Z4758 u76 76) u84 84),Z632,Z632⟩,⟨Z1606,Z5685,Z1606,Z1606⟩,⟨Z2443,Z7023,Z2443,Z2443⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R Z4960 u50 50),Z958,Z958⟩,⟨Z1833,(R Z6543 u28 28),Z1833,Z1833⟩,⟨(R u120 Z2857 120),(R Z7288 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z268,(R Z4152 u84 84),Z268,Z268⟩,⟨(R u7 Z1148 7),(R (R Z5134 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6775,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R Z3120 u128 128),(R Z7744 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4592 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5468,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2285 112),(R Z6876 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3432⟩,⟨⟨(R u80 Z682 80),(R (R Z4804 u76 76) u107 107),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1663 1),(R Z5764 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),(R Z7093 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3935,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z5013,Z989,Z989⟩,⟨Z1862,(R Z6646 u116 116),Z1862,Z1862⟩,⟨(R u57 Z2939 57),(R Z7512 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4318,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1204 u56 56),(R (R Z5181 u50 50) u84 84),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u121 Z2126 121),Z6811,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,Z7799,Z3211,Z3211⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4647,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5588,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2342 u125 125),Z6897,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3495⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4844 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1714,(R (R Z5806 u50 50) u107 107),Z1714,Z1714⟩,⟨Z2620,(R Z7133 u28 28),Z2620,Z2620⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4015 u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5035,Z1088,Z1088⟩,⟨(R Z1923 u117 117),Z6731,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),(R Z7594 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4430,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5254 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,Z6836,Z2180,Z2180⟩,⟨Z3322,Z7827,Z3322,Z3322⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4733 u76 76) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1580 93),(R Z5641 u50 50),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6953,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3545⟩,⟨⟨(R u1 Z817 1),(R (R Z4875 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z5864 u117 117),Z1765,Z1765⟩,⟨(R Z2662 u116 116),Z7179,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4925,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1821,(R Z6194 u28 28),Z1821,Z1821⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7262,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z194,(R Z4099 u50 50),Z194,Z194⟩,⟨Z1126,(R (R Z5098 u84 84) u117 117),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z6758,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z7713,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4508,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,(R Z5437 u50 50),Z1378,Z1378⟩,⟨Z2250,Z6863,Z2250,Z2250⟩,Z3385⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5697 u50 50),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z7043 u28 28),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z4981,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1837,(R Z6558 u28 28),Z1837,Z1837⟩,⟨Z2868,(R Z7322 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4168 u50 50) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5149 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6794,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7752 u28 28) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z453,(R Z4603 u107 107),Z453,Z453⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5475 u50 50) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2316,Z6884,Z2316,Z2316⟩,Z3439⟩,⟨⟨(R u80 Z692 80),(R Z4811 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1675 1),(R Z5777 u50 50),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),Z7103,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3974 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5019,Z1023,Z1023⟩,⟨(R Z1868 u116 116),Z6714,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2944 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4323,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1217 120),(R Z5186 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2140,Z6815,Z2140,Z2140⟩,⟨(R Z3234 u64 64),(R Z7806 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z499,(R Z4686 u50 50),Z499,Z499⟩,⟨(R u126 Z1541 126),(R Z5594 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2347 u125 125),Z6903,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3503⟩,⟨⟨(R u71 Z746 71),(R (R Z4859 u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R (R Z5824 u50 50) u117 117),Z1741,Z1741⟩,⟨Z2634,Z7145,Z2634,Z2634⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4028 u50 50) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5046 u50 50),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u38 Z1935 38),(R Z6738 u28 28),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7607,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4448 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5275,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,(R Z6841 u28 28),Z2187,Z2187⟩,⟨Z3328,(R Z7835 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z561,(R Z4739 u76 76),Z561,Z561⟩,⟨Z1585,(R Z5666 u50 50),Z1585,Z1585⟩,⟨Z2413,(R Z6972 u28 28),Z2413,Z2413⟩,Z3550⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4890 u50 50) u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5990 u28 28),Z1787,Z1787⟩,⟨Z2674,Z7204,Z2674,Z2674⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4931 u50 50),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1825,Z6270,Z1825,Z1825⟩,⟨Z2825,Z7268,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4119,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5117 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z6762 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R Z7734 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),Z4559,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,(R Z5448 u50 50),Z1387,Z1387⟩,⟨Z2257,(R Z6867 u116 116),Z2257,Z2257⟩,Z3412⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4774 u76 76),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u80 Z1638 80),(R Z5703 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u112 Z2491 112),Z7082,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3621⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,Z4992,Z973,Z973⟩,⟨Z1846,Z6570,Z1846,Z1846⟩,⟨(R u120 Z2914 120),Z7378,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4184 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R Z5157 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6800,Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7759 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4616 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u93 Z1484 93),(R Z5480 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2321,Z6889,Z2321,Z2321⟩,Z3446⟩,⟨⟨(R u7 Z716 7),(R (R Z4832 u50 50) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5785 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z7121,Z2605,Z2605⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3980 u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u29 29),(R Z5024 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u38 Z1874 38),Z6720,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7584,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z4339,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),(R Z5213 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2157 u58 58),(R Z6819 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7812,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z515,(R Z4695 u117 117),Z515,Z515⟩,⟨Z1558,Z5615,Z1558,Z1558⟩,⟨(R u62 Z2358 62),Z6909,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3512⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R (R Z4864 u76 76) u117 117),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1754,(R Z5833 u117 117),Z1754,Z1754⟩,⟨Z2652,Z7153,Z2652,Z2652⟩,Z3737⟩⟩,⟨⟨⟨Z159,(R (R Z4036 u76 76) u117 117),Z159,Z159⟩,⟨Z1105,(R Z5058 u84 84),Z1105,Z1105⟩,⟨(R u38 Z1949 38),Z6743,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z3019 57),(R Z7616 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4464,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R Z5283 u107 107),Z1358,Z1358⟩,⟨Z2196,(R Z6845 u28 28),Z2196,Z2196⟩,Z3341⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4745 u50 50) u76 76),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u93 Z1590 93),Z5671,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2425 u48 48),(R Z6995 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3568⟩,⟨⟨(R u65 Z849 65),(R (R Z4900 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z6014,Z1791,Z1791⟩,⟨(R (R Z2687 u50 50) u56 56),(R Z7225 u116 116),(R (R Z2687 u50 50) u56 56),(R (R Z2687 u50 50) u56 56)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,Z4953,Z938,Z938⟩,⟨Z1829,(R Z6454 u28 28),Z1829,Z1829⟩,⟨(R Z2849 u56 56),Z7278,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z6768,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7739 u28 28) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4582,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5453,Z1391,Z1391⟩,⟨Z2266,Z6871,Z2266,Z2266⟩,Z3425⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4782 u76 76),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1646 80),(R Z5756 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R u112 Z2501 112) u128 128),Z7087,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z4997,Z980,Z980⟩,⟨Z1853,Z6614,Z1853,Z1853⟩,⟨(R (R u120 Z2928 120) u128 128),Z7494,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4232 u50 50),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R (R Z5166 u50 50) u84 84),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z6806,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3207 126),Z7777,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z484,(R Z4628 u50 50),Z484,Z484⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5497 u50 50),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2332,Z6893,Z2332,Z2332⟩,Z3452⟩,⟨⟨(R u7 Z723 7),(R Z4839 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5795 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z7129 u28 28),Z2611,Z2611⟩,Z3708⟩⟩,⟨⟨⟨Z88,(R Z4010 u76 76),Z88,Z88⟩,⟨Z1076,(R Z5030 u50 50),Z1076,Z1076⟩,⟨(R Z1919 u102 102),Z6725,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2953 121),(R Z7590 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4362,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5241 u50 50),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2169,(R Z6829 u28 28),Z2169,Z2169⟩,⟨(R Z3263 u125 125),(R Z7821 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z540 u76 76),Z4707,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1563,(R Z5626 u50 50),Z1563,Z1563⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6926,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3524⟩,⟨⟨(R u112 (R u80 Z804 80) 112),(R (R (R Z4870 u50 50) u76 76) u107 107),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨(R Z1761 u102 102),(R Z5856 u50 50),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2658,Z7158,Z2658,Z2658⟩,Z3752⟩⟩,⟨⟨⟨Z164,Z4063,Z164,Z164⟩,⟨Z1113,(R Z5068 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1984 7),Z6748,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z7648 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4478 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1368,(R (R Z5299 u50 50) u117 117),Z1368,Z1368⟩,⟨Z2209,Z6849,Z2209,Z2209⟩,Z3355⟩,⟨⟨(R Z623 u29 29),(R Z4750 u76 76),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u93 Z1595 93),(R Z5678 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u112 Z2430 112),Z7004,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3574⟩,⟨⟨(R u65 Z856 65),(R Z4911 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),Z6038,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2740,(R Z7250 u28 28),Z2740,Z2740⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33753 ok33753)
