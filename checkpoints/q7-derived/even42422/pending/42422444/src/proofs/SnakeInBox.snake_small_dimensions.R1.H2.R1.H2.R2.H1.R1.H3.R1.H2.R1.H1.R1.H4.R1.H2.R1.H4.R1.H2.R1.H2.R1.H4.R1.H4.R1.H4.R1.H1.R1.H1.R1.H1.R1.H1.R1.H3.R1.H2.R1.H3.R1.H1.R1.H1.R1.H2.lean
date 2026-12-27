import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s39100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 7453277314084833198088) (lf 57349)) (node (lf 1843345) (lf 15301640203) (lf 1071961177267748926) (lf 1843345)) (node (lf 869299194305118384) (lf 1117012562409111604) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930430971973) (lf 1130493675819008012) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 13490004101) (lf 3506553) (lf 6272631652368769122316) (lf 13490004101)) (node (lf 1400875) (lf 10469687324) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 109963645616186) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941677) (lf 1103472078994309146) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 94563771711499) (lf 7969741119849947774998) (lf 1812111379)) (node (lf 12819226795) (lf 954873077803057192) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 8486529204579442917448) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988130267224) (lf 138000118448170) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85232590831888008332066826) (lf 105562445103168) (lf 999900283352629284) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 8265096202707324796972) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696388194831515674) (lf 8486529217773582450784) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244315) (lf 16845176912) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335429) (lf 3277145) (lf 855758702970912776) (lf 1335429)) (node (lf 12013887651) (lf 774704900767809564) (lf 999917876880851032) (lf 12013887651)) (node (lf 1613893) (lf 837769592020877366) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1103503963892465676) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 85771235524636) (lf 7453277316283856453644) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 94561490010152) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746303624) (lf 126456320278586) (lf 118760746303624) (lf 118760746303624)) (node (lf 974947) (lf 1130525562596212762) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 105557411659787) (lf 999881587628425238) (lf 46732801187861)) (node (lf 12953460881) (lf 136347495612456) (lf 12953460881) (lf 12953460881)) (node (lf 121510599237829) (lf 981901274113589332) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007277) (lf 134703463465030) (lf 2007277) (lf 2007277))) (node (node (lf 8043618171440365453450) (lf 116557561380948) (lf 7969786164642314584102) (lf 8043618171440365453450)) (node (lf 9224218816401005428890) (lf 1008900881645305900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008927827197329564) (lf 16643981418) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326247) (lf 630578721601978376) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 74773770665992) (lf 2483101701)) (node (lf 125355869642914) (lf 94568469331996) (lf 972885277557784644) (lf 125355869642914)) (node (lf 8412670170696942895236) (lf 954863182332723254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 138001058529300) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647215) (lf 94567328481320) (lf 7969732111551181389844) (lf 647215)) (node (lf 130304007577771) (lf 116553870114856) (lf 130304007577771) (lf 130304007577771)) (node (lf 7315480645) (lf 1116998268757917760) (lf 7315480645) (lf 7315480645)) (node (lf 2023651) (lf 134701180911652) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 7113965579) (lf 765696604417376282) (lf 84023517546408279781031942)) (node (lf 1387172460461588500) (lf 136347495776296) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 103367511405016791359471638) (lf 136353669906516) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 1103500668712976446) (lf 3350935) (lf 3350935))) (node (node (lf 12684861581) (lf 125353386082390) (lf 7969885243834116915238) (lf 12684861581)) (node (lf 96111964126363120197550110) (lf 100062672109620) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269275294) (lf 747672312786239496) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309873) (lf 6272586614173472079880) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7969660049559096819724) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 9150422815860589019164) (lf 8191327257303536304202) (lf 1035923583015338118)) (node (lf 1035941177416278150) (lf 8412724203990356328502) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076801099) (lf 1103473178237517846) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7600842271574581133446) (lf 125353654517800) (lf 891794095449096212) (lf 7600842271574581133446)) (node (lf 1433647) (lf 100062672109608) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 8265096218100487585864) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 1130514568285077542) (lf 2007253) (lf 2007253))) (node (node (lf 1777813) (lf 1116992772475125814) (lf 6494019616045590200356) (lf 1777813)) (node (lf 101717107859607) (lf 8264961094718503436332) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 126450951569494) (lf 15101272277) (lf 15101272277)) (node (lf 3211535) (lf 1130525565549002822) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 14630469643) (lf 891806191687614506) (lf 14966579355)) (node (lf 1581121) (lf 981901273039798324) (lf 1581121) (lf 1581121)) (node (lf 6778806307) (lf 137997836746760) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 7010510420318724866056) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3178833) (lf 855785093397463048) (lf 548869)) (node (lf 2617548835) (lf 15436144742) (lf 972885284000301124) (lf 2617548835)) (node (lf 5033746499) (lf 123152416636980) (lf 5033746499) (lf 5033746499)) (node (lf 107598678058756990325784612) (lf 134702523580428) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 106507) (lf 3375485) (lf 7969732107153134878732) (lf 106507)) (node (lf 90067113590792198824411146) (lf 8412724189696705167388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852041) (lf 9150539925943575281722) (lf 48933703852041) (lf 48933703852041)) (node (lf 1648378493627121710) (lf 1130500273828397082) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 12013707411) (lf 1008900883859898412) (lf 792716004769005590) (lf 12013707411)) (node (lf 16040583343) (lf 13422362664) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 9150620998433449492552) (lf 14295916691) (lf 14295916691)) (node (lf 136905573990584) (lf 138000118644778) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 102815008792731) (lf 12886007872) (lf 882795693897973796) (lf 102815008792731)) (node (lf 1531963) (lf 116559775957036) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1035951066711900256) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391773) (lf 138003205652568) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3490139) (lf 8191237149027105013768) (lf 1335431)) (node (lf 29140078338083) (lf 900805692213231644) (lf 891817185193279550) (lf 29140078338083)) (node (lf 55531042054213) (lf 9150422830154240180278) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 1103512759985618956) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 702640716170477700) (lf 85770967367708) (lf 101164465651724) (lf 702640716170477700)) (node (lf 59926403964965) (lf 900814488306286632) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181262915) (lf 8265042170506912530496) (lf 7181262915) (lf 7181262915)) (node (lf 1007699) (lf 1103475378200330276) (lf 1007699) (lf 1007699))) (node (node (lf 14295408787) (lf 116557561364532) (lf 7969732114849716273178) (lf 14295408787)) (node (lf 3959857203) (lf 14630469672) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406036) (lf 8486511196778003169364) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941693) (lf 16443179088) (lf 1941693) (lf 1941693))) (node (node (lf 1279038238836817932) (lf 116555346771979) (lf 882806693175001126) (lf 1279038238836817932)) (node (lf 12685107357) (lf 9150611975841031946284) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034719) (lf 138001460928574) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244331) (lf 666607517010395144) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 5534689831825006821388) (lf 4630683653)) (node (lf 125355869642884) (lf 1026906483658752028) (lf 999906876395864132) (lf 125355869642884)) (node (lf 56630687899719) (lf 954863183674900534) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498665) (lf 1103490770289606676) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1302673) (lf 100059182333963) (lf 765693307493105684) (lf 1302673)) (node (lf 103915728511141) (lf 125351036878888) (lf 103915728511141) (lf 103915728511141)) (node (lf 1495254455284219972) (lf 119859653066816) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 2056403) (lf 1130525563267301412) (lf 2056403) (lf 2056403))) (node (node (lf 100615985488019) (lf 1105972) (lf 999900282681540634) (lf 100615985488019)) (node (lf 30239992635415) (lf 837764092583641132) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 119853881704534) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 1130534361105285182) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 9329000534) (lf 8781559997477323096102) (lf 2080595991)) (node (lf 106115691405487) (lf 102261695397940) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457315920) (lf 1130496974085505032) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473717) (lf 7453178234893030866952) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3342703) (lf 6272568601973985820684) (lf 319495)) (node (lf 26940786663461) (lf 8412616103305648078876) (lf 118754235842640) (lf 26940786663461)) (node (lf 48933166964805) (lf 8486529194683838267446) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 134702523662358) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5435957261) (lf 136347495235595) (lf 7969903248337021779988) (lf 5435957261)) (node (lf 7449485359) (lf 900822184887795752) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 116561655005256) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 1130525563401519142) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515657) (lf 954865384912748602) (lf 7969759141945038684196) (lf 1515657)) (node (lf 100617327796375) (lf 100067101294636) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930377) (lf 16643981398) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 1130534361642156102) (lf 3326223) (lf 3326223))) (node (node (lf 1302685) (lf 123152416636939) (lf 972878686393663536) (lf 1302685)) (node (lf 175926223028272) (lf 116555346772020) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459523) (lf 1130525561388253192) (lf 7181459523) (lf 7181459523)) (node (lf 3506497) (lf 8191102041038283653128) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 101164197216264) (lf 548875)) (node (lf 6644097059) (lf 136348770959466) (lf 999907981276201030) (lf 6644097059)) (node (lf 13624713411) (lf 125351439925300) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 1103490769752735756) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155211) (lf 3473789) (lf 8191102043237306908684) (lf 1155211)) (node (lf 102816082665643) (lf 1026906484061798428) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125765) (lf 12482953274) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407076245678) (lf 1103489671180615706) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161240211) (lf 94565113888779) (lf 7305766419586253045782) (lf 14161240211)) (node (lf 91880723694654925561987088) (lf 1035944469373550632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 136352864600136) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 1130514568956166192) (lf 1007675) (lf 1007675))) (node (node (lf 120409073885339) (lf 1026930675532202056) (lf 8191327236412815376420) (lf 120409073885339)) (node (lf 11585104751532957909018) (lf 94565114232876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224362949183415074970) (lf 136354475212896) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195173) (lf 5460866824533992112136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7969885227341442498568) (lf 1597579)) (node (lf 55528894308389) (lf 85769020833820) (lf 909831585313407038) (lf 55528894308389)) (node (lf 125908377182403) (lf 105565330604086) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 1130488178797658132) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139275) (lf 85769020735499) (lf 8191264172823892541452) (lf 139275)) (node (lf 59926672416781) (lf 1008900880973791272) (lf 59926672416781) (lf 59926672416781)) (node (lf 120410416439491) (lf 8043735284817523802176) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 101166076616740) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 119852807651339) (lf 7305658335394219212826) (lf 117108525670533)) (node (lf 12282388643) (lf 15033172008) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 8486529211176512684116) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 134705074077790) (lf 3187075) (lf 3187075))) (node (node (lf 156132597465100) (lf 14228185172) (lf 972878685722574886) (lf 156132597465100)) (node (lf 1564735) (lf 11543593004) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 1130480481410842632) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375405) (lf 6272568599774962565128) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 6272559594774731063308) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 7379517370382741323804) (lf 972886377069412422) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 1008906378532274230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 1103500665894404116) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433739) (lf 116557292929064) (lf 972878684514615316) (lf 1433739)) (node (lf 130304007577741) (lf 426024) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 1026926275271098432) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 1130534359360454692) (lf 1728691) (lf 1728691))) (node (node (lf 1237129) (lf 864791188308672523) (lf 84669375315994) (lf 1237129)) (node (lf 65424633159703) (lf 1008900880973856812) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 1035951066443415638) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 134703328395332) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 1106006) (lf 8781650069469870669862) (lf 6375596055)) (node (lf 105015911309487) (lf 954873077803057204) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025212121) (lf 1130507969201946632) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408183) (lf 828752500516749320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3424627) (lf 6272586616372495335436) (lf 1368199)) (node (lf 57727649128487) (lf 954848890023739420) (lf 1071978764487688286) (lf 57727649128487)) (node (lf 57729796874311) (lf 126456051843126) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 1130514567211335702) (lf 1941613) (lf 1941613))) (node (node (lf 9731940489) (lf 1138728) (lf 6272586621870053474326) (lf 9731940489)) (node (lf 4228243495) (lf 1035930175722176552) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 13422477384) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 1130500274902138922) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878684649324680) (lf 102261695397899) (lf 7453277329477995986980) (lf 972878684649324680)) (node (lf 135801968320663) (lf 864785693569187884) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454554312) (lf 1026940568922259546) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162391) (lf 1130522267282505802) (lf 3162391) (lf 3162391))) (node (node (lf 1843359) (lf 15033491552) (lf 972874283515314224) (lf 1843359)) (node (lf 12953575613) (lf 123151745466420) (lf 12953575613) (lf 12953575613)) (node (lf 15369789603) (lf 1103463281961631756) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7010528434717234380808) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 7305766411889671651336) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 16643981319) (lf 972888582535184458) (lf 15235063971)) (node (lf 14161600707) (lf 136347495776308) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 134699570298892) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 136348770959367) (lf 7969759128750899150860) (lf 1155085)) (node (lf 837765199746654346) (lf 126454307012636) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 118760746303684) (lf 9150593969139103825978) (lf 118760746303684) (lf 118760746303684)) (node (lf 15973843120) (lf 134700509823002) (lf 15973843120) (lf 15973843120))) (node (node (lf 46731190509587) (lf 11543830572) (lf 891795196571336726) (lf 46731190509587)) (node (lf 11879702701) (lf 119852807929896) (lf 11879702701) (lf 11879702701)) (node (lf 12544308436063486623764) (lf 116555346788436) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 208915397509228) (lf 134702926594110) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 120409073868947) (lf 13422878792) (lf 7453250308979743342630) (lf 120409073868947)) (node (lf 105015911211163) (lf 981879283881033772) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853149) (lf 15301689444) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 6272523563778688778248) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 8191264170624869285896) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 774704903586414620) (lf 999903577860980798) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 8486403093894271664182) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 1103475377126588436) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647179) (lf 10470088732) (lf 8191327223218675843084) (lf 647179)) (node (lf 11068532859376786243596) (lf 1116987273641295912) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 981897982089117834) (lf 9150539929242110165056) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007267) (lf 1103489671851704356) (lf 2007267) (lf 2007267))) (node (node (lf 10256632915856606773254) (lf 123154631229492) (lf 828755800259641370) (lf 10256632915856606773254)) (node (lf 837769598262853778) (lf 15301640232) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 1035944469642133588) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 134706147819630) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 119856096297046) (lf 7305766428382346068006) (lf 86322065875085)) (node (lf 35738356211759) (lf 100061329932340) (lf 35738356211759) (lf 35738356211759)) (node (lf 123160269373646) (lf 1130485978969063432) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522861) (lf 7453160220494521352200) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 7231790286609372577804) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 819740901202378780) (lf 999907975907491910) (lf 88859811120685952352403462)) (node (lf 127007486173379) (lf 8412697182392592056374) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282128667113555558440) (lf 1130534358286712852) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1695879) (lf 119856096297000) (lf 7453367392674450538516) (lf 1695879)) (node (lf 8707655931444491223180) (lf 100061329932328) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 1116998268758081600) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 138001058676774) (lf 958549) (lf 958549))) (node (node (lf 14563860617) (lf 100064886964278) (lf 6494001601647080685604) (lf 14563860617)) (node (lf 101717107957927) (lf 11543150636) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438565960) (lf 1035953265466703958) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244301) (lf 1130514570432561222) (lf 3244301) (lf 3244301))) (node (node (lf 1564831) (lf 119853881704459) (lf 855785095679164458) (lf 1564831)) (node (lf 864796144299327646) (lf 1035937872303685684) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709958095064) (lf 1103490769484300296) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522875) (lf 738665112659066888) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 7453178237092054122508) (lf 9740205138888510980100)) (node (lf 57727112224777) (lf 1008892084881113116) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 864793390150582330) (lf 57729259986953) (lf 57729259986953)) (node (lf 893029) (lf 1130525562327777302) (lf 893029) (lf 893029))) (node (node (lf 11879456905) (lf 819749699509993516) (lf 693636812966674454) (lf 11879456905)) (node (lf 11879702695) (lf 981890277923356712) (lf 11879702695) (lf 11879702695)) (node (lf 6510223377) (lf 119860189937736) (lf 6510223377) (lf 6510223377)) (node (lf 2039929) (lf 1103489672254357546) (lf 2039929) (lf 2039929))) (node (node (lf 50029859659795) (lf 12483354682) (lf 882806693040783396) (lf 50029859659795)) (node (lf 9076626847213796245654) (lf 8486403088396713525292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 126458467762266) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 134704670638160) (lf 3293463) (lf 3293463))) (node (node (lf 12953297041) (lf 125353654567012) (lf 104465953325118) (lf 12953297041)) (node (lf 106115557171377) (lf 704564) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930430972003) (lf 1130485979237498892) (lf 59930430972003) (lf 59930430972003)) (node (lf 3342663) (lf 8191120055436793167880) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 7969786148149640167432) (lf 90117)) (node (lf 1843393) (lf 15301959780) (lf 891820490707484740) (lf 1843393)) (node (lf 1597507) (lf 14630469684) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1130494775330652172) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13490069641) (lf 3539321) (lf 828752500785184780) (lf 13490069641)) (node (lf 58827831877675) (lf 981870487788011548) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166948361) (lf 954865381355978810) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 1130493676758532122) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 981879282806915083) (lf 8191102048734865047574) (lf 1812127763)) (node (lf 16040452267) (lf 1026930672914726952) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 1026930673317609544) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437720) (lf 1103500667370799146) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85232590957989897477251082) (lf 981890281211904064) (lf 101166076461092) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 8412670155297269645356) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 1026943867457142880) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 138004682096720) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 3359067) (lf 7305793433487435923464) (lf 1597573)) (node (lf 15235113123) (lf 85765396955164) (lf 118759604682840) (lf 15235113123)) (node (lf 6778560579) (lf 8043618185729653817398) (lf 6778560579) (lf 6778560579)) (node (lf 57731273252903) (lf 1130525561656688652) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293082253) (lf 819740903416971292) (lf 855785093665898508) (lf 95118293082253)) (node (lf 26941055131661) (lf 819749693805658152) (lf 26941055131661) (lf 26941055131661)) (node (lf 118760746287240) (lf 12483117114) (lf 118760746287240) (lf 118760746287240)) (node (lf 974931) (lf 137999044902938) (lf 974931) (lf 974931))) (node (node (lf 46732801122309) (lf 109960223064116) (lf 6272631660065350516762) (lf 46732801122309)) (node (lf 864788446912544912) (lf 704552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307415701) (lf 9150566961834990714964) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 108864000188486) (lf 2007261) (lf 2007261))) (node (node (lf 8043618172539877081226) (lf 981901276328181844) (lf 8191147093527231856678) (lf 8043618172539877081226)) (node (lf 9224227823600260169882) (lf 9150593961442522431532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 134700107522068) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 828743704423596040) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 8191327221019652587528) (lf 4630585349)) (node (lf 1026915284114751620) (lf 819740897712701468) (lf 999906875724660804) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 8265096208204882935862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870067985174806694) (lf 1103486372243030036) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 3489988615) (lf 828753600833699860) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 5771788328) (lf 103915460059301) (lf 103915460059301)) (node (lf 5033730061) (lf 12885606464) (lf 5033730061) (lf 5033730061)) (node (lf 2023635) (lf 137999715794980) (lf 2023635) (lf 2023635))) (node (node (lf 10671546515) (lf 9329000500) (lf 855785094605422618) (lf 10671546515)) (node (lf 1499191) (lf 868392) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1008926169741606998) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 1130525565012131902) (lf 3416479) (lf 3416479))) (node (node (lf 14832345229) (lf 125353654517846) (lf 8191246172719034187814) (lf 14832345229)) (node (lf 11732417495893667069982) (lf 12214255668) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610177917086) (lf 1103473177297993736) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375413) (lf 7010456377123196321800) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3244399) (lf 8191020978444014092300) (lf 1105927)) (node (lf 1035927981061849222) (lf 9150449837458353291292) (lf 972888577166475338) (lf 1035927981061849222)) (node (lf 1035941177349128326) (lf 8486511180285328752694) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801067) (lf 1130494776001740822) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187857) (lf 126452897726504) (lf 7969885233938512265236) (lf 1187857)) (node (lf 3288719403) (lf 1116992771199516712) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 8412670170690432434248) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 137999850012710) (lf 2023543) (lf 2023543))) (node (node (lf 12416360585) (lf 12214919222) (lf 828755800930730020) (lf 12416360585)) (node (lf 135802102669479) (lf 8412535047308448284716) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762026697) (lf 15435874390) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244303) (lf 134703462809670) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 14630871130) (lf 909820590197129258) (lf 12819095703)) (node (lf 175926223028272) (lf 1008922871206674484) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1103500665089097736) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 7305658325498614562824) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286727) (lf 3244369) (lf 882806691161735176) (lf 286727)) (node (lf 2885984291) (lf 15435874315) (lf 107764488405060) (lf 2885984291)) (node (lf 5570650179) (lf 1117015860944044084) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076771388835266596) (lf 101164466003980) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 221195) (lf 3391869) (lf 6272640659568023879692) (lf 221195)) (node (lf 90068884478223274941366282) (lf 9150593952646429409308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 116560715481146) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648378493358686254) (lf 134702523695130) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10403111059) (lf 1026915279751708683) (lf 909828289865531414) (lf 10403111059)) (node (lf 1450033) (lf 116554004594728) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 126457259802696) (lf 14698569923) (lf 14698569923)) (node (lf 2056315) (lf 1130534359763107882) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 12885426187) (lf 8191246171619522560036) (lf 120407194837147)) (node (lf 34638576115739) (lf 981879282807259180) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675210) (lf 126458870415456) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 134705073422430) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3162463) (lf 882780300735184904) (lf 1597575)) (node (lf 55528894275619) (lf 85767678656540) (lf 7969885257028256448574) (lf 55528894275619)) (node (lf 6778691653) (lf 102266795671606) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526599) (lf 1103464382010146836) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 774698310208405636) (lf 85771235803164) (lf 972878683977744396) (lf 774698310208405636)) (node (lf 59926403964941) (lf 954857684640038952) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181393995) (lf 9150485886046581620800) (lf 7181393995) (lf 7181393995)) (node (lf 1007667) (lf 1130496975964553252) (lf 1007667) (lf 1007667))) (node (node (lf 117108525670547) (lf 9060401204) (lf 6272640667264605274138) (lf 117108525670547)) (node (lf 3557187603) (lf 1026943867054456872) (lf 3557187603) (lf 3557187603)) (node (lf 9002984002601856041108) (lf 1008922871877861460) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1810621) (lf 16845832272) (lf 1810621) (lf 1810621))) (node (node (lf 156132597514260) (lf 116557561544788) (lf 891813892429758502) (lf 156132597514260)) (node (lf 12953559213) (lf 125355869110316) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001999) (lf 138002266234954) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 7969660047360073564168) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 5682263784414951669772) (lf 4630814725)) (node (lf 1368103) (lf 85769020932124) (lf 7969903275824812474438) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 9150539923744552026166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 1130512368053829652) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 100064886702120) (lf 792714905257377812) (lf 1433745)) (node (lf 97318390243469) (lf 126450682724392) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495254455284219916) (lf 8412724209487914467392) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 2056371) (lf 134701181108260) (lf 2056371) (lf 2056371))) (node (node (lf 819742003734659206) (lf 425995) (lf 101165405372442) (lf 819742003734659206)) (node (lf 34638307581975) (lf 954857684640104492) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 1117012562409111638) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 1103490773510832196) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 136348502523990) (lf 8191327237512327004198) (lf 4228112411)) (node (lf 106115691405471) (lf 954868679756480564) (lf 106115691405471) (lf 106115691405471)) (node (lf 193520556818520) (lf 1130500272620437512) (lf 193520556818520) (lf 193520556818520)) (node (lf 3506485) (lf 8191047997842755108872) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3482023) (lf 675616916899020812) (lf 581639)) (node (lf 22542605918217) (lf 9150485866255372320796) (lf 122052770775120) (lf 22542605918217)) (node (lf 57729259987013) (lf 1026920777712959542) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261609002) (lf 138001058545686) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288473609) (lf 136348770959400) (lf 972858889278717972) (lf 3288473609)) (node (lf 3154468903) (lf 102260353220648) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1008916274136924232) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 91267720347686) (lf 7986798679) (lf 7986798679))) (node (node (lf 1777801) (lf 102263910219834) (lf 765702103586127908) (lf 1777801)) (node (lf 105015642742935) (lf 8412553061706957799468) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 8412724223781565628506) (lf 15101272265) (lf 15101272265)) (node (lf 3178773) (lf 134703731048522) (lf 3178773) (lf 3178773))) (node (node (lf 12953313437) (lf 123154631311456) (lf 101166881767472) (lf 12953313437)) (node (lf 175926223028272) (lf 1117009263874179124) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459491) (lf 134699302060040) (lf 7181459491) (lf 7181459491)) (node (lf 3522881) (lf 747672311913824264) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 972878683709308936) (lf 286739)) (node (lf 11208532131) (lf 1106026) (lf 108864000032838) (lf 11208532131)) (node (lf 14161584323) (lf 1117018059967332404) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 1130512367516958732) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1269899) (lf 3506557) (lf 828755799320117260) (lf 1269899)) (node (lf 102815948431523) (lf 9150611967044938924060) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 8412697184591615311930) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960177) (lf 1130511268944838682) (lf 16040960177) (lf 16040960177))) (node (node (lf 7748434236364146507923) (lf 94567328989228) (lf 7969849206241004863510) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 116555346772008) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 1008922871206690900) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 138000521101360) (lf 2056411) (lf 2056411))) (node (node (lf 102815008776339) (lf 109958276907019) (lf 972867686445547556) (lf 102815008776339)) (node (lf 11585104749883086422042) (lf 1116987273641639980) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956382669815962) (lf 9150621013826612281444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227941) (lf 5534653800828964536328) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3342687) (lf 8191246156226359771144) (lf 1335443)) (node (lf 55528894341157) (lf 1116978477548240924) (lf 104460584615998) (lf 55528894341157)) (node (lf 125908377215173) (lf 900819986804178998) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 1103472078591655956) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 85771235967004) (lf 909804097522712588) (lf 253969)) (node (lf 59926403915789) (lf 1026915279751708712) (lf 59926403915789) (lf 59926403915789)) (node (lf 113263322349706) (lf 8265096213702441074752) (lf 113263322349706) (lf 113263322349706)) (node (lf 111830139851395718072385586) (lf 138001058660388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954848892909928580) (lf 119856096297012) (lf 7453232287984164061210) (lf 954848892909928580)) (node (lf 12282388627) (lf 1035953265466703912) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 1026937270387376212) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 138003608961118) (lf 3195139) (lf 3195139))) (node (node (lf 10537361557) (lf 14227767307) (lf 999900283486847014) (lf 10537361557)) (node (lf 35738356244535) (lf 136350985551916) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 1103463281693196296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440941) (lf 7010438362724686807048) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 6493920523659648335884) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 7822239228152575868956) (lf 108858631127110) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 1026920777310191670) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738601) (lf 972858891627593748) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695883) (lf 116557561364520) (lf 999900282278887444) (lf 1695883)) (node (lf 130303739076749) (lf 837769590141796392) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 9150611986836148224064) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 1130496976098770982) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1515671) (lf 900819990092513334) (lf 8191327230915257237530) (lf 1515671)) (node (lf 11437512784544503578662) (lf 1026915279751774252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 123152416637014) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 1103500669115629636) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 704523) (lf 828759099868315690) (lf 6375858207)) (node (lf 105015911309471) (lf 109956934729780) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321437) (lf 1103489669972656136) (lf 15101321437) (lf 15101321437)) (node (lf 3359035) (lf 7305649318299359805448) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3506547) (lf 6493947545257412608012) (lf 1630343)) (node (lf 57727112241161) (lf 9150539909450900865052) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 12214681654) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 134700241387542) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187981) (lf 94561490010123) (lf 828747003898052630) (lf 1187981)) (node (lf 7449468967) (lf 102261695397928) (lf 7449468967) (lf 7449468967)) (node (lf 1071978770998051014) (lf 8265123239698251857992) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 134702523826218) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 102263910383674) (lf 7969786163542802956324) (lf 1269787)) (node (lf 7010591510958326464662) (lf 900814489246040108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 9150612001129799385178) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 1130525565817438282) (lf 3211543) (lf 3211543))) (node (node (lf 1286289) (lf 15033171979) (lf 882809992917844030) (lf 1286289)) (node (lf 106115691389105) (lf 125351037157428) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 666609718919331852) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7231889363602151653384) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 7453340364479616499720) (lf 1106053)) (node (lf 11476983971) (lf 16644104312) (lf 111063023288394) (lf 11476983971)) (node (lf 15235342531) (lf 868404) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820014244) (lf 137998105182220) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 24740957921293) (lf 85770966990876) (lf 8191120057635816423436) (lf 24740957921293)) (node (lf 837764100167843978) (lf 1116978477548781596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 972888033719779464) (lf 123157785346106) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1949872) (lf 137999044706330) (lf 1949872) (lf 1949872))) (node (node (lf 46732801122323) (lf 11543085067) (lf 909809595080851478) (lf 46732801122323)) (node (lf 12953460911) (lf 123151745466408) (lf 12953460911) (lf 12953460911)) (node (lf 12544308434414017740820) (lf 1117009263874195540) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056429) (lf 138001461477438) (lf 2056429) (lf 2056429))) (node (node (lf 6862900449933387776138) (lf 13422362635) (lf 8191120071929467584550) (lf 6862900449933387776138)) (node (lf 9224227824150620029098) (lf 9150566939844758159404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305045) (lf 136354743648356) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 7010393326728413020168) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3514795) (lf 909801898499457032) (lf 1089541)) (node (lf 125905692565667) (lf 8412490002516081475612) (lf 891820483728162884) (lf 125905692565667)) (node (lf 1026937276696404162) (lf 900819988146356278) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108016365720846502) (lf 1130496974890811412) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385031) (lf 10469212171) (lf 972854492306014220) (lf 385031)) (node (lf 97318390292645) (lf 11543085096) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436432453) (lf 116561118134336) (lf 5436432453) (lf 5436432453)) (node (lf 2007251) (lf 1103490771363348516) (lf 2007251) (lf 2007251))) (node (node (lf 10256777031044682629126) (lf 125351036878859) (lf 7010528444612839030810) (lf 10256777031044682629126)) (node (lf 1387172460461703204) (lf 126450951569448) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232641372183) (lf 126458065109076) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 1130512370872401982) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230797) (lf 123154362794070) (lf 7453340380972290916390) (lf 121506572230797)) (node (lf 35738356211743) (lf 981884780365135924) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008928926708908190) (lf 1130488177992351752) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 675614716265152520) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3506539) (lf 7305577262904345001996) (lf 11074183301)) (node (lf 127005875298467) (lf 9150404801462079504412) (lf 8781650087062056714310) (lf 127005875298467)) (node (lf 927851487757353094) (lf 981884781439172662) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030211084363) (lf 1130488178931875862) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433759) (lf 123154631229480) (lf 882786896194338836) (lf 1433759)) (node (lf 8707709976289488486540) (lf 1008906378532012072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 12885770304) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 1130507971215212582) (lf 958517) (lf 958517))) (node (node (lf 14564139159) (lf 981884783653765174) (lf 828753601907441700) (lf 14564139159)) (node (lf 105015777091751) (lf 7379517379178834346028) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900407449987498056) (lf 125351439925334) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260685) (lf 134703462613062) (lf 3260685) (lf 3260685))) (node (node (lf 1826975) (lf 119856096428122) (lf 909828291207708714) (lf 1826975)) (node (lf 864796144299262110) (lf 1117002666804314164) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 1130512367248523272) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 6272640657369000624136) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 8191048000041778364428) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 1026906483659030556) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852101) (lf 105565599039546) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693613) (lf 134700241584150) (lf 7315693613) (lf 7315693613))) (node (node (lf 1450129) (lf 864785690750451723) (lf 6272631657866327261206) (lf 1450129)) (node (lf 12819243183) (lf 105560230330408) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502259728) (lf 1008916274808094792) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13872496543863466164312) (lf 1130511270018580522) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738740763) (lf 12482723851) (lf 891813892295540772) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 900814490588217388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844703002698) (lf 1117012562409242714) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326231) (lf 134705073340496) (lf 3326231) (lf 3326231))) (node (node (lf 15100780689) (lf 1117018059967332363) (lf 972881985465417790) (lf 15100780689)) (node (lf 12953559225) (lf 1008926169741606964) (lf 12953559225) (lf 12953559225)) (node (lf 57731139264581) (lf 1103466580496564236) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457353) (lf 828759097586614280) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 8191147077034557440008) (lf 155653)) (node (lf 1008911880251736208) (lf 126453166194790) (lf 909834889216999492) (lf 1008911880251736208)) (node (lf 4765294659) (lf 1026943867054456884) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1103475376589717516) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 900799099506311300) (lf 3187075) (lf 7010501415318493364236) (lf 900799099506311300)) (node (lf 58827831894059) (lf 9150566931048665137180) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259970569) (lf 8265096210403906191418) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1130494776270176282) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 981879286095626284) (lf 828755799991205910) (lf 10134659219)) (node (lf 12819226791) (lf 1035937872303685672) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 9150611991234194735176) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437688) (lf 1130522265135022122) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85232590957989897410068490) (lf 1026926277485690944) (lf 1071957877390688292) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 954857686116761644) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 9150612004428334268512) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 134704670769240) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1138823) (lf 3391835) (lf 882780299124572168) (lf 1138823)) (node (lf 8338730055520019054755) (lf 819740897712603164) (lf 122058139566174) (lf 8338730055520019054755)) (node (lf 5704851525) (lf 8412553067204515938358) (lf 5704851525) (lf 5704851525)) (node (lf 61029808136231) (lf 134699570495500) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 864776899690758172) (lf 882806691430170636) (lf 95118293049477)) (node (lf 59926672416811) (lf 837764092583575592) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 136351925076026) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1130534358689366042) (lf 974899) (lf 974899))) (node (node (lf 10182981046450943836164) (lf 109955995041803) (lf 6493992588950267789338) (lf 10182981046450943836164)) (node (lf 1466419) (lf 119853881704488) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 119860995244116) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 134703731900490) (lf 2007229) (lf 2007229))) (node (node (lf 1286173) (lf 1008922873824018516) (lf 792724800862027814) (lf 1286173)) (node (lf 12953559227) (lf 123156845821996) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034775) (lf 137999045009434) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 7231790284410349322248) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 972852293282758664) (lf 1409392645)) (node (lf 125355399856260) (lf 85767678754844) (lf 107759119499332) (lf 125355399856260)) (node (lf 1026937276696404100) (lf 8412670160794827784246) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66527500755045) (lf 1130507970007253012) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 9060122664) (lf 7010528441314304147476) (lf 1187979)) (node (lf 95119232770189) (lf 119852807651368) (lf 95119232770189) (lf 95119232770189)) (node (lf 7315529797) (lf 981890278997311552) (lf 7315529797) (lf 7315529797)) (node (lf 2023603) (lf 1103500666968145956) (lf 2023603) (lf 2023603))) (node (node (lf 12282159251) (lf 136347495333899) (lf 101165405175834) (lf 12282159251)) (node (lf 34638307680295) (lf 16643981352) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 1026940568519524438) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 134702925938750) (lf 3449251) (lf 3449251))) (node (node (lf 8117414155484147122316) (lf 126452897726550) (lf 891803992664358950) (lf 8117414155484147122316)) (node (lf 11732412989545260630046) (lf 102260353220660) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843297) (lf 1130494775062216712) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 7231817306008113594376) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3285391) (lf 666609717644263436) (lf 73735)) (node (lf 1035927981531652230) (lf 105563585773596) (lf 999910174930747466) (lf 1035927981531652230)) (node (lf 1646665) (lf 1008906379203444790) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 1130496975025029142) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 126453166161960) (lf 891794097059708948) (lf 1140957193)) (node (lf 3288719399) (lf 12214255656) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8486457146985404858440) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 1103500667102363686) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563844233) (lf 12214951990) (lf 7010528450110397169700) (lf 14563844233)) (node (lf 105015642841255) (lf 819749697295401004) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 136347495776342) (lf 14564368585) (lf 14564368585)) (node (lf 3260687) (lf 138001997692998) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 1026943867054456839) (lf 972870984980430890) (lf 14966579351)) (node (lf 175926223028272) (lf 1026937269984591924) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 1130522262853320712) (lf 6913024067) (lf 6913024067)) (node (lf 3408193) (lf 7453232278088559411208) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 891813890416492552) (lf 155659)) (node (lf 2886000675) (lf 15436177510) (lf 108863999836230) (lf 2886000675)) (node (lf 6644392003) (lf 15033172020) (lf 6644392003) (lf 6644392003)) (node (lf 107598678076773038304034852) (lf 1130507969470382092) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 352267) (lf 3416479) (lf 828753600296828940) (lf 352267)) (node (lf 90068884532267570048622602) (lf 123155772080156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57730333745161) (lf 102261695627322) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911055) (lf 138001058578458) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 1026915282369413164) (lf 972878684648833046) (lf 14161207443)) (node (lf 35737416605737) (lf 1008922871206674472) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 1117002666804592712) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 138001058758704) (lf 1007723) (lf 1007723))) (node (node (lf 102814874558611) (lf 12886040640) (lf 8191264186018032074788) (lf 102814874558611)) (node (lf 34638576050203) (lf 1008900880974135340) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 1117015860944126048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 138003608305758) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3211615) (lf 7453376393276635529224) (lf 1204363)) (node (lf 29140078370853) (lf 1008892084880736284) (lf 8191246185913173721150) (lf 29140078370853)) (node (lf 117111478853827) (lf 7379562420672666271798) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526567) (lf 1130485979774369812) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 774704907479523466) (lf 981870490002604060) (lf 101164465848332) (lf 774704907479523466)) (node (lf 26941055082509) (lf 94563771711528) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979607107) (lf 109964048269376) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 1130500274499485732) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 5771788299) (lf 828753601236353050) (lf 14295474325)) (node (lf 3959873587) (lf 123152416636968) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 9150593983432754987092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1126034063100707004) (lf 134704671424600) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 156132597514252) (lf 1117009263874179083) (lf 909828290939273254) (lf 156132597514252)) (node (lf 12953559197) (lf 126455380754476) (lf 12953559197) (lf 12953559197)) (node (lf 53332690001951) (lf 138003608412254) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309867) (lf 8191020976244990836744) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 6051198665889813790732) (lf 9463472261)) (node (lf 56628540153895) (lf 1116978477548339228) (lf 909835983359918150) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 116560447045686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 1103492969312894996) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695889) (lf 105557411561483) (lf 855785094202769428) (lf 1695889)) (node (lf 130304007577765) (lf 7113965608) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495254454881517580) (lf 9150593972437638709312) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1859795) (lf 90168208719908) (lf 1859795) (lf 1859795))) (node (node (lf 1237141) (lf 1138740) (lf 8191210137324945391642) (lf 1237141)) (node (lf 65425170161703) (lf 94563771777068) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769431) (lf 14630469718) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 1130512371275055172) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 136348770959446) (lf 972868785957175334) (lf 6375596059)) (node (lf 106115691372719) (lf 1116998268757737524) (lf 106115691372719) (lf 106115691372719)) (node (lf 193520556818512) (lf 134702523547656) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522869) (lf 6125057697579801018376) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122439) (lf 3359091) (lf 6051225687487578062860) (lf 1122439)) (node (lf 57727112241189) (lf 109961632350236) (lf 130849266532432) (lf 57727112241189)) (node (lf 40136939708425) (lf 125356540198966) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 1130507970141470742) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957257) (lf 1105960) (lf 81370840432660) (lf 5435957257)) (node (lf 4228243499) (lf 981886979388424232) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 109958277021768) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 1103512761730449446) (lf 7986798647) (lf 7986798647))) (node (node (lf 1777849) (lf 981886982677020730) (lf 828759099465662500) (lf 1777849)) (node (lf 135802505322663) (lf 837764095804915756) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 1008926170412744794) (lf 16711950553) (lf 16711950553)) (node (lf 3195157) (lf 138002265931850) (lf 3195157) (lf 3195157))) (node (node (lf 15100797085) (lf 1117015861950873696) (lf 891809490222497840) (lf 15100797085)) (node (lf 21475369008) (lf 14227767348) (lf 21475369008) (lf 21475369008)) (node (lf 15504023779) (lf 137997836943368) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 8781397851398063046664) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 101164197412872) (lf 548883)) (node (lf 11476967587) (lf 868363) (lf 1071965575314260038) (lf 11476967587)) (node (lf 15235326147) (lf 15301640244) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260004) (lf 1103492968776024076) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1400971) (lf 3539325) (lf 7010528436916257636364) (lf 1400971)) (node (lf 6862972516324592599178) (lf 125354795368476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502125705) (lf 119859250413626) (lf 119310502125705) (lf 119310502125705)) (node (lf 1949932) (lf 1130512368456482842) (lf 1949932) (lf 1949932))) (node (node (lf 1220629) (lf 1116987273641295883) (lf 8191210135125922136086) (lf 1220629)) (node (lf 11215908654132681342992) (lf 1117009263874179112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 1026937269984608340) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 1130525564072607792) (lf 2056379) (lf 2056379))) (node (node (lf 120407194820755) (lf 1117002667811340360) (lf 828755801064947750) (lf 120407194820755)) (node (lf 105016045559979) (lf 11543429164) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305051) (lf 126459138850916) (lf 15101305051) (lf 15101305051)) (node (lf 3309861) (lf 5682227753418909384712) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3408225) (lf 891787499989942280) (lf 1597587)) (node (lf 55528894275589) (lf 10469310492) (lf 8191327250706466537534) (lf 55528894275589)) (node (lf 117111478853765) (lf 8265042165009354391606) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143297191) (lf 1103473178103300116) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253963) (lf 1116978477548142603) (lf 8781559983183671934988) (lf 253963)) (node (lf 11068532859376786292772) (lf 1035922479140667432) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119860593516682) (lf 8486457142587358347328) (lf 119860593516682) (lf 119860593516682)) (node (lf 2023669) (lf 1103486373316771876) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 123154362794036) (lf 8191102050933888303130) (lf 1237015)) (node (lf 12550824099) (lf 125351439925288) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 9150611997831264501844) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 16443179112) (lf 3227907) (lf 3227907))) (node (node (lf 10537361549) (lf 14228217940) (lf 101166210678822) (lf 10537361549)) (node (lf 35738356244527) (lf 900819985864507444) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913148743045081579550) (lf 1130484879457419272) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457325) (lf 7231799291609604079624) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 828743704692031500) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 819740899860201500) (lf 8191327255104513048646) (lf 88859811120682653817520134)) (node (lf 127007083520195) (lf 1116992771199778870) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731139051561) (lf 134700107366420) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302663) (lf 9060401192) (lf 855765300040679444) (lf 1302663)) (node (lf 6936768500368374268044) (lf 900819985864507432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465223) (lf 125357211287616) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 1130500274633703462) (lf 991349) (lf 991349))) (node (node (lf 1777815) (lf 954863185889493046) (lf 972862188887408666) (lf 1777815)) (node (lf 11437512784544503578646) (lf 94565113954348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865737) (lf 1117015860944044118) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 1130525565414785092) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 1138774) (lf 7010555475006696325162) (lf 1302683)) (node (lf 7084410014100092207262) (lf 1008916274136809524) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321433) (lf 1130511267736879112) (lf 15101321433) (lf 15101321433)) (node (lf 3391803) (lf 7453223270889304653832) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3252619) (lf 828747003226963980) (lf 1122313)) (node (lf 26940786647049) (lf 116558702215196) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745223) (lf 136351656640566) (lf 57730333745223) (lf 57730333745223)) (node (lf 893035) (lf 137998776270870) (lf 893035) (lf 893035))) (node (node (lf 11879456909) (lf 94567328546860) (lf 7010456384819777716246) (lf 11879456909)) (node (lf 7449600047) (lf 1116994970222805032) (lf 7449600047) (lf 7449600047)) (node (lf 6510223439) (lf 981894677043822664) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 138001058709546) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029859676187) (lf 1116994970222805003) (lf 792723701350400036) (lf 50029859676187)) (node (lf 9076653869361651925158) (lf 8265042159511796252716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 125358956118106) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 138002266128458) (lf 3227927) (lf 3227927))) (node (node (lf 1581213) (lf 15033524320) (lf 891817192172601406) (lf 1581213)) (node (lf 12953575609) (lf 7114244148) (lf 12953575609) (lf 12953575609)) (node (lf 15504007331) (lf 1130484879725854732) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7305676339897124077576) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 855758701360300040) (lf 1138821)) (node (lf 12013854883) (lf 16643981323) (lf 118759604551760) (lf 12013854883)) (node (lf 14161633475) (lf 16643981364) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1103500665357533196) (lf 1892455) (lf 1892455))) (node (node (lf 1946263557) (lf 85771235426332) (lf 828759097855049740) (lf 1946263557)) (node (lf 837765199679471754) (lf 10469851164) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 110514207752328) (lf 1026922976736215098) (lf 110514207752328) (lf 110514207752328)) (node (lf 1933488) (lf 1103500666297057306) (lf 1933488) (lf 1933488))) (node (node (lf 29139004465157) (lf 11543863340) (lf 82470352060438) (lf 29139004465157)) (node (lf 12953460909) (lf 125351037157416) (lf 12953460909) (lf 12953460909)) (node (lf 12544308436063486509076) (lf 14227783764) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056413) (lf 134703329247300) (lf 2056413) (lf 2056413))) (node (node (lf 8043492070650799079562) (lf 116557292945492) (lf 765703203097755686) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 119858310889516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304989) (lf 15435907174) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 7305541231908302716936) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3391845) (lf 972852292208951304) (lf 872488965)) (node (lf 125905692565637) (lf 774704904928591900) (lf 7969885260326791331908) (lf 125905692565637)) (node (lf 954873085387358340) (lf 9150485880549023481910) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071983720075411622) (lf 1130500273425743892) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385055) (lf 10470121500) (lf 675621314945531924) (lf 385055)) (node (lf 103915728511147) (lf 100059182432296) (lf 103915728511147) (lf 103915728511147)) (node (lf 7315529803) (lf 981890277923536960) (lf 7315529803) (lf 7315529803)) (node (lf 2007219) (lf 1103492970386636836) (lf 2007219) (lf 2007219))) (node (node (lf 10256777044238822162438) (lf 125353654517812) (lf 7231889373497756303386) (lf 10256777044238822162438)) (node (lf 1387172460461703188) (lf 1117019159478976552) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 65427317907479) (lf 1117009263874359380) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293443) (lf 1130514569895690302) (lf 3293443) (lf 3293443))) (node (node (lf 10537312397) (lf 123151745466379) (lf 8191210143922015158310) (lf 10537312397)) (node (lf 34638576148527) (lf 1008906378532012084) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269373598) (lf 1103472077786349576) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211569) (lf 8191029983444245594120) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3539307) (lf 7453151215494289850380) (lf 13221666949)) (node (lf 127005875364007) (lf 100066027552796) (lf 1071965570348154950) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 9150566945342316298294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084331) (lf 1103472078725873686) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695903) (lf 125351036780551) (lf 7969876226739257507860) (lf 1695903)) (node (lf 8707709974640019669132) (lf 1026920777309929512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 136352327729216) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 1103490771497566246) (lf 2040053) (lf 2040053))) (node (node (lf 1220745) (lf 1035927979182309430) (lf 7969741127546529169444) (lf 1220745)) (node (lf 105015777091735) (lf 7822239236948668891180) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493385) (lf 1117018059967332438) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293453) (lf 138001997496390) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 1117012563684425818) (lf 972878685991010346) (lf 10671579287)) (node (lf 864796144030826654) (lf 13422362676) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 1130514566271811592) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 6494001586253917896712) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 8781343810401557757964) (lf 9740205152082650513412)) (node (lf 10920940892388331929636) (lf 85769021210652) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57729796874309) (lf 8486403096093294919738) (lf 57729796874309) (lf 57729796874309)) (node (lf 892973) (lf 137998776467478) (lf 892973) (lf 892973))) (node (node (lf 1204243) (lf 954857684640038923) (lf 828753600967917590) (lf 1204243)) (node (lf 16040468655) (lf 1116998268757737512) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 9150593976835685220424) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 1130512369530224682) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50031738707987) (lf 12483387450) (lf 909828290805055524) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002650) (lf 14630600794) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162395) (lf 138003608223824) (lf 3162395) (lf 3162395))) (node (node (lf 15101075613) (lf 1117018061242564708) (lf 999903583229689918) (lf 15101075613)) (node (lf 12953559217) (lf 1026940568519524404) (lf 12953559217) (lf 12953559217)) (node (lf 59930162520101) (lf 1130488178260787212) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490121) (lf 7010555456314998652936) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 792708308187611144) (lf 286725)) (node (lf 1335331) (lf 1117019160754192486) (lf 107764488208452) (lf 1335331)) (node (lf 5033730115) (lf 1035951066443415604) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 1130496974353940492) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3219847) (lf 7453223273088327909388) (lf 1138699)) (node (lf 58827831861283) (lf 119857237147676) (lf 58827831861283) (lf 58827831861283)) (node (lf 57730333810761) (lf 954865382698156090) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503516619794991923246) (lf 1130496975293464602) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 765694407004733462) (lf 10403094675)) (node (lf 16040452263) (lf 1117002666804314152) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 125357748158536) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 1130525563669954602) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 87421711769747) (lf 1116998270033264704) (lf 7969849213937586257956) (lf 87421711769747)) (node (lf 136352328261814) (lf 9150539918246993887276) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 125359358771296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 118755511042136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204359) (lf 3440987) (lf 7969876220142187741192) (lf 1204359)) (node (lf 1351717) (lf 837755296490520604) (lf 7453367415764194721854) (lf 1351717)) (node (lf 6778593349) (lf 837769593363054646) (lf 6778593349) (lf 6778593349)) (node (lf 108203214782563847118798886) (lf 137998105378828) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6346382602072256233604) (lf 954848892238331932) (lf 909828289194442764) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 864785690750451752) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107553867) (lf 7822320312737077985344) (lf 6107553867) (lf 6107553867)) (node (lf 1007715) (lf 1130494776941264932) (lf 1007715) (lf 1007715))) (node (node (lf 10537312403) (lf 116553870114827) (lf 7453223280784909303834) (lf 10537312403)) (node (lf 3691421747) (lf 1117012562409111592) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 8412724220483030745172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 138002266783818) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 1008922874092453972) (lf 855785095410728998) (lf 15944730714125)) (node (lf 12685107373) (lf 1026915280154820652) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034767) (lf 138000118751274) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195179) (lf 7305577260705321746440) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3408231) (lf 999873891047030792) (lf 2483200005)) (node (lf 1026915284114751620) (lf 1008892084880834588) (lf 972885278631592004) (lf 1026915284114751620)) (node (lf 1630279) (lf 8486457137089800208438) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 1103489670777962516) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 100064618266664) (lf 7969759133148945661972) (lf 1187975)) (node (lf 130303739125901) (lf 123151745187880) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436383245) (lf 9150566950839874437184) (lf 5436383245) (lf 5436383245)) (node (lf 2056419) (lf 1103503965503078436) (lf 2056419) (lf 2056419))) (node (node (lf 12282224791) (lf 136348770959412) (lf 972878684917268506) (lf 12282224791)) (node (lf 34638307680279) (lf 819749693805723692) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106603593) (lf 1035947767908483158) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 138001460822078) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 7114244107) (lf 909818391173873702) (lf 1302559)) (node (lf 106115691405495) (lf 1008908577555300404) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018385) (lf 1103475376321282056) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 7305604282303086018568) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3309935) (lf 8781316788803793485836) (lf 188423)) (node (lf 8486322024707295297670) (lf 8265042150715703230492) (lf 1071967769371410506) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 123157516910646) (lf 44535120453701) (lf 44535120453701)) (node (lf 58830516477995) (lf 1130500273559961622) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473613) (lf 9329000488) (lf 909808493958610964) (lf 3288473613)) (node (lf 4228259887) (lf 864793387331960872) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 9150539933640156676168) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 1130522264866586662) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139157) (lf 900822189384204346) (lf 7453250307880231714852) (lf 14564139157)) (node (lf 105015642841239) (lf 9150404810258172526636) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 868438) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 1103512763877933126) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 1026943867054456843) (lf 855785096081817648) (lf 14966841503)) (node (lf 21475369022) (lf 1035944469373550644) (lf 21475369022) (lf 21475369022)) (node (lf 6913024035) (lf 1103503963624030216) (lf 6913024035) (lf 6913024035)) (node (lf 3440961) (lf 7969741112153366380552) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 909828288926007304) (lf 286731)) (node (lf 3422871587) (lf 136347495776267) (lf 972886383511928902) (lf 3422871587)) (node (lf 13356277955) (lf 1035953265466703924) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 1103489670241091596) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 614411) (lf 3441021) (lf 7453232280287582666764) (lf 614411)) (node (lf 90068884532267569981440010) (lf 8486529180390187106332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877828) (lf 1116994970223034426) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911023) (lf 1130507970409906202) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 1035922481624170540) (lf 999900282413105174) (lf 12013756563)) (node (lf 26941055115281) (lf 1026937269984591912) (lf 26941055115281) (lf 26941055115281)) (node (lf 981901281160872082) (lf 13422641224) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007707) (lf 1130507971886301232) (lf 1007707) (lf 1007707))) (node (node (lf 120407060603027) (lf 1008916274136809483) (lf 999889283538616356) (lf 120407060603027)) (node (lf 11585104751532957909034) (lf 1026915279752052780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029609626) (lf 15033253984) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 1130534363252768862) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3277151) (lf 891787498379329544) (lf 1335435)) (node (lf 55528357437477) (lf 1026906483658653724) (lf 891817186803892286) (lf 55528357437477)) (node (lf 125907571876035) (lf 7822284278442500816950) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 1103466581033435156) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 774704907278172292) (lf 1008892084880637963) (lf 891789699013197836) (lf 774704907278172292)) (node (lf 59926672416805) (lf 981879282806915112) (lf 59926672416805) (lf 59926672416805)) (node (lf 99740291233317385788735498) (lf 954868679890862144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 134702523777060) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 9328836660) (lf 7010510430214329516058) (lf 14295408773)) (node (lf 12550856883) (lf 1117015860944044072) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834291348) (lf 123159530176596) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 118759604838488) (lf 3162371) (lf 3162371))) (node (node (lf 1279038238836817932) (lf 1117009265149542484) (lf 101166210482214) (lf 1279038238836817932)) (node (lf 12684992669) (lf 1116987273641803820) (lf 12684992669) (lf 12684992669)) (node (lf 52232909938767) (lf 1103458883646619656) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326251) (lf 666607518621007880) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 6124985642184786214924) (lf 10000343173)) (node (lf 56628540203047) (lf 10469408796) (lf 8781560015069509140550) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 981884780365398070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273269289) (lf 134700107169812) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302667) (lf 109960491499560) (lf 909828289731313684) (lf 1302667)) (node (lf 103915728511117) (lf 136347495333928) (lf 103915728511117) (lf 103915728511117)) (node (lf 1495254455284170764) (lf 123158187999296) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1859763) (lf 137999715991588) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 837769595577647158) (lf 891797395594592282) (lf 10134659209)) (node (lf 65425170161687) (lf 981879282806980652) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426882121) (lf 1026943867054456918) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 1103492972534120516) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 704519) (lf 999890383721447462) (lf 4228112407)) (node (lf 106115691372703) (lf 12885426228) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556769360) (lf 138001058430984) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359031) (lf 6493992579054663139336) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3391859) (lf 6125012663782550487052) (lf 1237127)) (node (lf 26940786663433) (lf 8265096193911231774748) (lf 999917871512141912) (lf 26940786663433)) (node (lf 48933703852103) (lf 9150620988537844842550) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288167125515646877738) (lf 1130512368188047382) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436219409) (lf 327691) (lf 6125012669280108625942) (lf 5436219409)) (node (lf 7449468971) (lf 1008908577555300392) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1117002666804428872) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 1130534359494672422) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139145) (lf 1035930178205564986) (lf 7010555471708161441828) (lf 14564139145)) (node (lf 135802505322647) (lf 8412580083304722071596) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885001) (lf 123159932829786) (lf 16711885001) (lf 16711885001)) (node (lf 3227925) (lf 1103500669518282826) (lf 3227925) (lf 3227925))) (node (node (lf 1581215) (lf 15033171975) (lf 909823888732012592) (lf 1581215)) (node (lf 106115691421873) (lf 119852807929908) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 666609718516678668) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 6494019600652427411464) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 7231979435594699227144) (lf 548899)) (node (lf 12013838499) (lf 1138794) (lf 111063023091786) (lf 12013838499)) (node (lf 13624729795) (lf 15435874356) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 1130514566540247052) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1663115) (lf 3383707) (lf 7453250294686092181516) (lf 1663115)) (node (lf 783720904639398026) (lf 1035913683316555804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119310502109321) (lf 1008908578226700346) (lf 119310502109321) (lf 119310502109321)) (node (lf 15973843120) (lf 1130514567479771162) (lf 15973843120) (lf 15973843120))) (node (node (lf 29139004465171) (lf 1116987274916986924) (lf 8191246163922941165590) (lf 29139004465171)) (node (lf 11215908654132681310224) (lf 14227767336) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544308436063486623812) (lf 1035944469373567060) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007725) (lf 134701986414640) (lf 1007725) (lf 1007725))) (node (node (lf 120409073901723) (lf 1117002668079775816) (lf 7010528451209908797478) (lf 120409073901723)) (node (lf 105015911276715) (lf 8265123224305089069100) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853205) (lf 1117018059967381604) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 6124949611188743929864) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3440993) (lf 8781541966586139164680) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 774704901304713244) (lf 972881980096708670) (lf 88253503491431971867082756)) (node (lf 125907571875973) (lf 8412616117599299239990) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 1130494775867523092) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 1116978478823964700) (lf 76972793921548) (lf 385035)) (node (lf 11068532857727317475340) (lf 94565113888808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119860392116362) (lf 954868681233039424) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056437) (lf 1130507971080994852) (lf 2056437) (lf 2056437))) (node (node (lf 47832447049751) (lf 123151745187851) (lf 6494019610548032061466) (lf 47832447049751)) (node (lf 12550824083) (lf 1117018059967332392) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 125358553464916) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 16845832296) (lf 3252619) (lf 3252619))) (node (node (lf 14832345243) (lf 119855827861590) (lf 1071957877524906022) (lf 14832345243)) (node (lf 35738356244511) (lf 954863182198259764) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195727) (lf 1103464381204840456) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506477) (lf 7305586267904576503816) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 7010429357724455305228) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 8412535038512355262492) (lf 972886378143219782) (lf 88859811120685952419553286)) (node (lf 127007486189767) (lf 12214517814) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500509225) (lf 137998642249748) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433735) (lf 9328836648) (lf 7305793440084505690132) (lf 1433735)) (node (lf 8707709976289488486564) (lf 954863182198259752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376005711) (lf 126456722931776) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 134702523793446) (lf 958565) (lf 958565))) (node (node (lf 12416376969) (lf 100064618528822) (lf 6272640672762163413028) (lf 12416376969)) (node (lf 11437512780695877238806) (lf 1116987273641361452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 15033172054) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 134703328591940) (lf 3195149) (lf 3195149))) (node (node (lf 1302679) (lf 1008926172627337306) (lf 7453277332776530870314) (lf 1302679)) (node (lf 864796144299327662) (lf 1026930672914726964) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305049) (lf 891787500862357512) (lf 15101305049) (lf 15101305049)) (node (lf 3506491) (lf 7969732104954111623176) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 7305604284502109274124) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 981870486714236956) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964745) (lf 7379562422871689527354) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742765) (lf 1103500666028621846) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187977) (lf 819749693805658123) (lf 8191048005539336503318) (lf 1187977)) (node (lf 11879702699) (lf 12482723880) (lf 11879702699) (lf 11879702699)) (node (lf 6510223433) (lf 9150566955237920948296) (lf 6510223433) (lf 6510223433)) (node (lf 136356019617974) (lf 1130507971483648042) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 50031738724379) (lf 1116994971498381370) (lf 855785095276511268) (lf 50031738724379)) (node (lf 9076653869361651925142) (lf 8412616112101741101100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1035947768177016922) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 1130534361910591562) (lf 3277079) (lf 3277079))) (node (node (lf 1843357) (lf 125351439925259) (lf 909831590682116158) (lf 1843357)) (node (lf 12953575601) (lf 136347495612468) (lf 12953575601) (lf 12953575601)) (node (lf 1876069) (lf 1103464381473275916) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 7453250292487068925960) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 8191210127429340741640) (lf 1204357)) (node (lf 15235080355) (lf 16644137080) (lf 12348883024) (lf 15235080355)) (node (lf 15235375299) (lf 7379535399074901999670) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 972854493581082636) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3020136461) (lf 774704907143184412) (lf 7010555458514021908492) (lf 3020136461)) (node (lf 1417261) (lf 136349911810076) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 125356808634426) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007735) (lf 1130522264061280282) (lf 1007735) (lf 1007735))) (node (node (lf 46731190509573) (lf 100064886702132) (lf 8191327228716233981974) (lf 46731190509573)) (node (lf 11879686289) (lf 7114244136) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 8265123246295321624660) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056381) (lf 107764488560708) (lf 2056381) (lf 2056381))) (node (node (lf 8043618172539944263818) (lf 116554004594699) (lf 828759099599880230) (lf 8043618172539944263818)) (node (lf 9224227824150619963546) (lf 8412724198492798189612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 136354877866086) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 8190984947447971807240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 999873890375827464) (lf 1409359877)) (node (lf 94569074278532) (lf 9150359765465805717532) (lf 891820485338775620) (lf 94569074278532)) (node (lf 1026930679425286276) (lf 109963377180726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108012517094375590) (lf 134702523645972) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647199) (lf 94560953106443) (lf 693635713455046676) (lf 647199)) (node (lf 97318390292621) (lf 109955995041832) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436432397) (lf 105560230510656) (lf 5436432397) (lf 5436432397)) (node (lf 2056439) (lf 1130514568150859812) (lf 2056439) (lf 2056439))) (node (node (lf 10256777044239291965446) (lf 126453166161972) (lf 7305676349792728727578) (lf 10256777044239291965446)) (node (lf 11363716796102272647188) (lf 15435874344) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038939215151174) (lf 14227947604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 138001460625470) (lf 3318163) (lf 3318163))) (node (node (lf 14832345237) (lf 123154631229526) (lf 7453376409769309945894) (lf 14832345237)) (node (lf 34638576148511) (lf 1026920777309929524) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926708908190) (lf 1130493675550572552) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244337) (lf 675614717875765256) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 666609716033650700) (lf 13221798021)) (node (lf 819750800901554310) (lf 837755299711893532) (lf 111057654382666) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 119858981978166) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 59930565173291) (lf 1130493676490096662) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1695919) (lf 125351036780555) (lf 882786897804951572) (lf 1695919)) (node (lf 8707709976289488437388) (lf 1035927976698888232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 954873077937373256) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 1130512369261789222) (lf 2007269) (lf 2007269))) (node (node (lf 1515669) (lf 100064887128118) (lf 747687705076613156) (lf 1515669)) (node (lf 135802505339063) (lf 819749695953223724) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930389) (lf 15301640278) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 1103500669249847366) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 14630838362) (lf 101166479114282) (lf 12819095707)) (node (lf 860289795624386718) (lf 116554004594740) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 134699301863432) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 828753600028393480) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205152083120300038) (lf 3473785) (lf 6125057699778824273932) (lf 9740205152083120300038)) (node (lf 10920940888539839889416) (lf 1116978477548617756) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 44535120437257) (lf 900822187169611834) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 1130534358420930582) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 954857688331354156) (lf 7010510428015306260502) (lf 1543675923)) (node (lf 11745452199) (lf 12885426216) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 123158724870216) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583256) (lf 1130514568553513002) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85231410240267290920763402) (lf 954868683447631936) (lf 972878685588357156) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 954857684774584364) (lf 12953526455) (lf 12953526455)) (node (lf 12765696389844702937114) (lf 136354072559706) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195163) (lf 16442523728) (lf 3195163) (lf 3195163))) (node (node (lf 1581201) (lf 15301927012) (lf 104465953521726) (lf 1581201)) (node (lf 12953526449) (lf 119853881704500) (lf 12953526449) (lf 12953526449)) (node (lf 55531981545509) (lf 1103472078054785036) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195211) (lf 7305703361494888349704) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p39100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7477b53cf87c24f3c9534c798e2a4f3c63c538d80d21c5499d8251271a3a1a9e8ce851d1e1b2c35f87151cb60df41a58c27279f31cc1d98cdaa79b0ca419d53cb81261c5414d82990066036c98f5279a4f21c6299cc1d526c939160ee93388373024c3898715007a00fc7068e45020e06e40d0476d8eda221c3a653c99d0e199474b45bd8b7a36ea9e3c30b278b1c6c34e53c3881200629d5c4e109ba4eaa9e0c71503c60d741ef53bf84f63a8a9d2c6db06524e929dec139020603fc71853bb81864d643d347a5910a1e929d7c8830df938069d78e011c0d4ee63898eff25a23bf239bc09506021c5414c829d053e081c39b53b781864ddc99d53b590ea1e6a9d9c0eb01ce36c29d8c26904de36fa9d7c2ad05463aaa3a7c8750e9d4eb63898ddd25a2376a9d5cee125a23b7a9d4c06701864de40a053a781de030a9d2c33b25fe0e429d1c8970fa54e86389939f812e12d29cec6db06764c5437e539b812202aa3dec7a70f7a0c4a700c2a11c014e6638a86cb0d7e07649a6837907bd4e5e4438756a66b4cd418952998d661c6494c886c814f015c05347998f324e5644387a6a6ef4ddc3cd537380d24e2a3cbc4ed27091d0602c80aa8e7f1fe406187410ed11cc63cb879f0e621cfc3a587f726e54e4e3b180c2a6e74dcc03d5391818611343b1938f90ea1fca9c6c20705394e2e1068252a7131c4c25a5387881214ec22953858e26170a9c1c03305394ce604993388017023415180e700154e069688f60a6ff01dc00281388f7b221c3de537da6f2030a39dc73b01854dee43a8774a6f31dd49bbc8750ec51cee39d8764862b030c3b383150f831cfc3e053758392073473c537380121132005c2e90e260c4499b87bb0016019c03587311cca39bc3d292d105161994738537181160234743536f910a1dc2999c07701864ccc3a5536d860a01c41ad825ea6d721943c153698e2a0fcc1ad83d68f3b1e7439dc73b0eee04e239bc2e500d21c5406193370ec60f8439b83d70f360d0c1285343812202a2998d3430f2d3e0e9988f82a6cf072409c5365836a4d4a9b1c8850f2d4d86443877ea6bf1c7c38d871505b60b7c04a830126bb085414e47ef910a1fba9adc77f26b3221c3b0535783b21c5417d935587ee0f6a9a9c7150e264d46049819ea69f0324191534d8e2a07641fa83daa697077c98f53498eee21943ce5347827201dc9a2c771268722143a55341910e1db2124c09504914cfe39f879ea67b1e7c061873f0ecd4ce638a8713267109261808298848309040108248a677083412853398216068a99bc311266b030c3dd9333910a1d7a998c71301de0c443dd87310ebe030c26984d51ed14cbe38984e109ba3da67b492d11eed4cb606480cb07bd4cae03883052653084c12f53278e361a52992c073081e117a991c023264300dc11f488991121c6298fc7150e261f4604981a28e9313b42e143d98a9e2e521ebc3d901b60f5a3a1c3910fa61f543a487430f8621dc3e8833b0dfa09b41a952ffa5fe1f4a10fc21d043e1b4a98ec6dd070a1c12880c24d22014c6e2b393198dba0e1438347038dba158c38147478e8e220298bc6e50c961bea98ac8790f8b22343e2474590f61d143f383e4a6271bcc988c6dd07061c1229fc6eb089214fa987c6f30dba0e0c38353018e321734980888aa61b1bcc36e83810e0d4c2e41c87470fd20f9a984c21900711f3e44b87cea60f037c2e053058ade4bba981c7270d294c0644688348f8f1f1c1f387450fcd4bfe44b87c2a5fb0cf495cc71925721f1a37fc6d50dfd4bee27b85c8a5f30c9c126835290e321c435952f78f16204e43e88129047208c44b8786a5eb203c979c89710454bc607d8322a5df1b74381481b912e206a976c715073a0e7c19a8296a5d71e2c974c87d0f8d4b9e190831b01c14b961118303052d4b8e1d6872ca5c30c0414a52df85fe0a5a96ec6fb0b9220de43d887d106d4b6e36f86130e4e149a96cc6d90a8e13fc28b52d7803e00d421e52d5842e085496452d3873a4b2404a821506020a5a161c21505860a52968c09709ce105c25c52cfa59e40f42389030a59f4b0c8208475205d4b3618992cb8f2e22143dd43a18e2a0e9c1d052c98e2a0e82963c4ed03ca16ea962c3ab0e594b0e243846f2069116e039845a80030024002800109aa11bc29a844b02764b063fa92bf90ca1dda95ec0d301b200e295dc719107e4ae643e888e8433085c10c86d2a56f01cc273845aa56b1a5434e82fd256713c407052b183b616ea957c035026520ae442882aa55b031c06a82048e1315a438452ab8dba1c22954c0db04094a9e38a8ca2a54b01b407c80848b7b37742bb8de88b7316f406e85b8a5471c641f2888b111a1f9293cc88f0e8a1f1c445874310f249e2950c3af0e594a7e38784ab0cea4a762bd929b8e32208c94cc89711114a5e10d8294a52b1c3c33a84ab0cd94a4e36a86fd0c0e4a4643c883d911a20f2947c70f0cfa4a3615a928b8e321ed44358890a5131c3c2558580a50f18d493a528582220672941c6cd0d8618fc31c830704bd4a0636a86570aae1c0293fc6d50dd21bfa93ec5070a1200e293dc6d524f31bfc352833aa4ef1c4419683b3071d49d610d82ff04cd49ce38785a50a0615ea61ac54b09ee123a619cc351866155c6284c358a9a153c61a46fb8daa1bea247c449091d) (ReplayFast.packedGroup 6 0xbcc27280a7280a102c129879f10621d9c3fb80c3081a039479e8e0d0aee4ffc66286651ded102e38986251e760f8e9688f3d0aee2be2053c2f300ca03aca05400b83aa3a3c04593d3038e032406d80cf00ca1c540f583ff280a03ac17283e31e92139499b829f05323bdc00582a11c1a029c75b43e385ca037406d86910c3a094c1a8d2cb062d0d2609a81d501b63b540ed834927323a3a1a4ced5062a04d406d834904e64e647a3434981b604d476a9417062a037406787130e2a50cc787834905ca0baca1a940486933c3c1a8834927a6040c032840b04a61e7c41887f7081a3cf426e857707c5103606e80cf0e264b4425c8f3b080614ec27084528817037406d861d0d223d243108f4687c736a404581c700ca1c2c3b3873d0f0a030c0c080eb034a50941f180190fca102c206886f911a21bc3594f0fa7a6071c0328f0f28620942787c0dd01b6033c389871505ca0bac78794359dee0a749ff80371c1a12e479f84bf1e7950ce09a80db273150c63cf88310ef24faaa0bd3991e853b5618a81350d961afc1d8834b06fa3b540ed8ae504e63e329e7c20d071a0a7c14453ab8b8a13ea76ad3cf0696505c76a81d50e26315c29d8e9525a212ac74b4ed5a82e30ac0bb8a5d03da319c2d28c5698571c546154315826a075406e80db019e1c4c36586bf0e2a3a149cc81db06fa3b6c77483151d4e15dc77092d109723b7c01b853b053a3b4c1c68c909d4f1c4c38a94170766325218ac1db1dd24eac06d813527323b6c0ea8e850116071c06e80cf00ca1c4c38a8ea71da60a7414c8037053e12e47708577285e0c7476a80eb05ce0c52a17c71319913a9e06d813527323b6c0ea8e850e2a0e3463d80db026a4e6476d82ed03b63ba49d581eb1d4e3b54a16c3ff1db13a9e0ea8e850116071c06480cf00ca03ac18a829f05460a8470180a71d4d50ae032826b008201daa14c38d0781509e3a787bea84b0324067803b007a02a470653d381b6033c38a8207041a4f4a768cf0b27e23b4271ece3d1d114e2606e80cf2711508e06e80db09b6137c7b08f8f284318d4348541f80ca010c2428078a7571c4c9d5541d896a3d62a0dc2f51e155066236844ca6ff1874130534780ca4dfc418879f04a2004c0039346a6ff01943a9877926fd4cbe272932ea6ef4ddc12b54178e26317aa0ac0c30786504e3b2941190ca1f72a07c2731e8d503625a8f3ca817030c3af88850f760c5aa04d3ff1bf1501e38984dd09c239c49688e6ea80b3c3c1a58e66a6b34dec3c04ef18032030c9ac87328f5b20c43d64ead8e2a3ab4778935d812a4d72a01c2fd0d215006a008ea4a7e308549f85401871a3c2a3fcc7e10ff14ffe0488715057e0a629fec7df10621e129fdc215047d4fe63b080c2a6b70e34061935b02fd4fde17e8694a7eb025472053f3a6520fb29f8c715012a0aec14d53ef860e1a5a9b6c21326d94fb603280e5014201e43a78758a7d7040c09c53e9871a0a229f3c5030b4a15f29e8c0fb27a14f960388bc0a7c7077c9f0c2fb07b54f460ea931f004e00cc72280930d961afc9ab93d106f94f7e0468288a7a30be407082611c031a349934a13861a0fb23b8cc1b0ee2075498f803326ca284c38a8ca327a23914049819f1c022ec438f86cb0d7e1c2c38d93a507620df472082db01f60be407082610d1a1a52700c1d5263e007c01993651c8a1b2c35f829f279608fc7008ead26ae03ec1bb837d06fe0be419153d18ee2024c5a1822703aa4c7c9b2803327a2306c1168bb0a7a31c7c38d871505be0b749dfc2f70539390638a8e40a77b1b1c35b871b0c291f5644687d48f5721943d5475d8f5a20c43ae4e9f807a01046fe8e3d9d0638c607a82cb06451dc63b88e3102be3a323b8c19f06862d0c08a8e8d06fe054c0b4816d1cb636ec74f8067007e38f474793d1039e4ef43b888850e964efc74480fb05f20c8c9ef807901ca37f41658e8304f23a8a9efc48d1d4538f61ad93571c794ebe04880f50596029a994c87b0fcd390610d82ff053938f6742826f1d1138b617c825e9b4b1bf463cc71910f2223444547a38f921d0e43587a2833f31cc6d2874314264f3c63c871f0e36067c7188e4503aa4c7c9b28e2d006637d41a58e411c6e0ffc12f82ff1c7a4ebc71d419f8e86285c9e78c790e261c540cf9328a75f0b6c1518bb0a6531d0c6d293cf18f23a3438e86b70d9207d454e816d183614a40908d3e9b4b1c4c38a8da50126041c0d981a09b4b1d0c9e78c7907621c7c6d2815f080136963a193cf18f205746dd814d1cb604545098e8d070a31cc6d292a70e862d0c196834f0696306c6d08e85067a2f043e68e830fda09e49d74f0d8d0a190a3a3c747102d2f0617c9328904b20dc2e547438e864a9a3f1c71507e60f5a3a1c74318e51f4e44688248e870cb45a1870b0fa6368436a86e90e86306a3e9c32d18361b6c3f18cdb16861c2c38a83910fa6225c3e183851e363a340ef83df060a0bec60d8ed91e1a09a419d47e396861adc363870b0e361c541f083d71b521f8c19683910fa6225c3e18c1b0676089c11886151b311f8e38a83e107ae2d0c6d4870b17820ca41c887d3112e1f0c3f1833b07ca09dc7a3419f83aa07d40cf487b90fa21ea9eec76701854f6e7478e451cd94d7e9ab935ea7b339ac9ebce451d1920464468810a7ab1b6c194833ca7a7)) (q (ReplayFast.packedGroup 6 0x1c4c6628ead0aee3cf4184934d1e4d4e269e08f328e6f3df404584d30e6e3c1c17593b68e6f3df4269808b0e6e3c549ff9381897e388a99ec08b0e2a0e3478380951c820c0c7a4829d1dd23dcc103821505e23b2413580411efa019407684d30786030c30e87610d22221c277873327863d82953cf3d06124f047934ead8aee05ec0458715071a3ab496580951c820c0c14e8207042a3c3c7a4c715012a0c0c14e80370e2613ac25c4f0f80ca3d647b68ee11d7e13bc07684d705e209ac348861d07853ab61c6817b1cff13842bb808b0e263314405c0650e2a3bfc7b680951c820c0c076880a9b4f18fc3484cc5812e13ac25a480b853a11cc770821505e23afc1a3c0c304d6010418ac7630e9e01ea005c1d5062a03b474d83470e261c5464a81d9062a03b4005838d1e7d002e005831501da1ffe9fa8f008a7b50847ae43499f1e14ec73f4347862a03740ed80ed019e1c4c7be857710150c5600581d501ba036c3898315068e3a5496894211e1d0d1e18a81d500164fd49b881c701ba036c032834703ae07640ed8ead2702030c3b08765110e21943bf87a70ffe20bc99e94210e264cf4968853d1b4e33140818185071a0d2479e4da79cfe4a9c7a4453d8e261c2c6d38ef7277239947838f0b0a7a35f299ece6f1dfa3cec953c103071a06120c1c1810306040c1c68e6c998b39b47388661095d1f7638987150ed30e3464a465b8ed2030a1a3c31503aa002c9fa9371038e037406d80d5019e019438981d703b2076c99e8ead25964e04061876510ca1f749c4865b25a24e349cc838d0e1633147b98dab0aea4a9c1a383c4998b0e3438a8cc4a73339e42bb8e70a71b3e3c2bb8f688cb74fd4965838d0e263d842bb8f59078a12e41a1865aa713002c06d80dd062a076c067871328423d842bb941c9d5b3ab417682ef1e7650847a44eada7ea3bdc77e94211d594e0606e80db0e264e049978f61284630c29c0d4211ec2135c7ae4f698e263da299ec7131e763d0c96885771e794b2e9dc85771e0d0c5618a93268cc714ec6a645b58e261c5464a838d1cca3c1c29d85b48cbb032406780ac868f197433183469f071c4c38a8c95192215dc29d8e709e1f002c9fa81d51dab1dc49e48ea4895f19942574eb38192033c0544ead85da506a6d4c34304bd0c5606e80cf0e260c5426d84d5101712d47b6431581ba036c348861d001607549fa9371038e033c03287131b520c547848f8105da11cc061876310ea1fcc25a844d08123dd218acda901ba036c348861d03aa002c9fa80cf00ca1c4c23c831510161144226853b0806102425c81d71ce1202e9b881c701ba033c38987150fe61fd443a88650ec61ddc06182ed1d0e075c73281030a7612d40a08eff077a15dc64a431580ca033c06e81c700164fd40ea937101b61a4430e8da908f2202c0ed8f071efa0bb427d80c30b8a1da43fc80650e26113420485b90629202e389880b101a21d43f087f30ed21134061840308120bb425c8efe9b534f1400581d51b523a3c9b48e8c9b53037406d86910c3a071c6d48f471f02078c0f384731cfa3ab47c64da981ba036c348861d038e019423c8eb303b2075c73681031b513ace0ed81d91e853ab608180651b5314ec09d92c108a133163328ca28cc30bb41c68015002e0614256828e8cb700dc12f434fa7423d6218ac0dd019e01943898f7325a212e47b0840308220c521a3c34f068e4a6229ec1030aee198432d81850b6a0e2c29e8537253130c69688f72985714ec9d4479f8ebe030a005c1d70015103606e80db0d221c4c36386bf0c7e3df496884d31ee5102e9b88e87041a0f0a1f1c4dd1ed90d361a682f305ea3b6a1a6ceef05e23d221a2d3811ee50c56a0c8f54814f0d341a292988017076c00581d5038e036c06780650e2a396c7318e790116029ca0383151cca0a7401b82151cbe09ac1f18e7f05e6102c1e180eb01ca5024733440b81ba035430e862508c639ba1f1c00b03aa396c0ed8e79019e037438a80db062a399414e8e63042a397c1359407014e022c0e380650d2218741f183c305e24e6473643c3a67a094a18ac00b03b639e4a038e63014e075472d808b038e037406d806505d60f0c73f86910c3a0c54129879f10621d9c06183e381da39d21e1c00b03b639e40ea8e5b0e264e247388577069319946be431584e639f2053c0db019e1c54103820d053a3992005c6cb0d7e04d418a834900160ec41a5837d014e0f8c205840d01ca0d2c17880db019e019438a8c2b071a0f0c128820704120a747568eab1c0e4ebc0f58c308787071c1e1440d838e0d2c17880a7268d102e18a834900160d2c09a86cb0d7e0ec41be80a707c60bc403280eb081610340ed8f8f01160bc438a8cc51e0e0e345694cc5838e037406d80cf0e261c5414e8299006e0a7c25c933709be3dca206c06505e20d2c05380eb08160f8c04581d5038e036c0678c2b081a1394a0a4af9a826030a206c7151f06500414f82988817037406d86910c3a0d4412b43e385e207540e380db019e4e341e1c79b10ea1f6c1e140a783aa09cc751826b04de0d2c06d8c2b071a3ab405383ff1861029e77a93f11d65002e18a9433281e0754a198e8f062a04d406d81db282e0d247878f1b0016029c7a480dd01b61a4438986c70d7e0f8c31f40a783aa3a3c04593d3026a071c06d80650e26) (q (ReplayFast.packedGroup 6 0x3b3a3d3c0fb01c116ce38992d10116072c03280c301461c542d987690eca219441781cb0146202a2d9c761110e1dfc3af88850e96072c051808b00ca16cc1c6934d030916ce38992d100e61d94432882f0396028c00587a70b6633e42e38e5f27723c1424884bb1df53b3e3898715192a277c1c68efd1cbf0bdc7094e278146002c38987151b4e0bf4348807325a218747098e270ed23b4a713c1cb0146022c00587130e2a0bc472c848b1eea3c2425f838d1c4e25b407a80e09cb338dc139826b1eea3cdc76784bf1c4e0ffc7184e3780ca030c3af88850e9601ec00383c29c271c5404a82991c1b0c7c07045b5854a16d479d84ef264d380e25f8e0c9b5b3bdc25f85791c19202e3d384f70b651e9e7b98f070af24e022dac2a500ca4c9c0e584d1011613ac2778f591dbe0bc40618761110e1e9c17880cd01a6022c25d84bf1e9a384c2bc80591dfa4f3c05542a5888e0a941a3cda7264d0a961528f431db607341a39326869318946bc434789aa022c03284eb1e7a0d1c0ba86231e8d0d1e3f988750ec6030c25f82eb1c1a15e477b42a588e61354223808b00ca072c405834d09e6030c3af8763110a21d43a587f3054a0d1c0a68079001200fc1468e590c4a38da1a3c08b03960194061876510ca20bc06f80d301461c542da8349068e4fc414e853b1cbe081c6d68e62854b1d8c43a87f301a611cc26a80650e260a92405c1cb09aa022c032880b1c06030c1788ee90a7614c473181551dcd380e40584eb08e6135422380a300ea1c4c3b08763110e21d43bf87f31ec20a347c18155254d202e27581cb08e613540458065101601943b08763110e21d43bf87f31ec2112a405c0c305da0bc44058ed30af212fc70152a7894233e27c1cf830c463ba429d8e629f073e3429d8e7c9ec3072c051808b002a10240c2838d10153c3e06193790275028e051871300163c3c2e14f5581861d7c3b1888510ea1d2c3f980790012112a799c36b07bd3cae07a8eee9e231c4c25cc09709713c3e0518f0b89e24c9a777c07105f20382768ce1b0af23c026d3c6c70d7e369a756c307284139fe36386bf05fa1a443cb863e8ccf072c04586668cc30194348861d0cc23e026d3c2fd1b4d390600593849b5b0194312826b078536ae3af88850e963c2c04a8e411dde50ac768476786964d1a39bc7371eb21d062698f5c8e6f136c26a8f6c8e1713c42e1466782060d2c9d4457985ee4ffa2bad3691e550d469c684b8854b112c20184b68513030c3b3817b9062219c345417982a63c9a051d3270e26331405140a789d64e82051c2891ee615e46d6817b011601943858f7d01da134c05182e105fa0c1c18483031e2a3ba47a18f0704de08340e580c30ec21d8c44388750f4e1e6c99a828f26760a9433380a681470a247b98f7d09a603b400580650e2a05e40518f070aea02f40e593751e860f7c1ed935706860dac1f08f151dd209bc1a845758d2218741448f7309a603b4045800b00ca1c542ba8f4307be1cdc0ba8f6128423ba47c682eb041a198613983c282eb134c032840902e915d6348861d09a603b4045806505da030c3b08763110e21d43bf87a70fe61e6c330828d1ec25084774938b1f190a36032817588e61132051c2891efa03b40bd808b0016019438f871b0e2a02547208299053a3ba414f8029042a0384764831f04d63c5416f82e5266a028c0ba8a2682f30a247b98f7d01a603342778f61081211cc2ba8f4302f23c1c146938926e90d461a8933a851b1c5400583db05123dcc076817b0116019414682e31e2a0fcc799428d89a60a3239bc3431ee6134c076808b00ca1fcc3fa887510ca1d8c3bb80c305d63ba41b593eb273105e6005871507be0d0c7be80ed01160194720829d1dd2081c10a8ec904d6010403d874b110a1cbc00c81790e6d15d614484ef1ec211cc06680d309a603b40bd808b00ca072c1a38f0705da0a360618761110e1e9c25584bb097e0a347aa8e23053e1d021a3c0650e2a390414e8ee9042a0bc41a38ec885130a2418480df01a215dc389940d05120c1c17e82e101be03442ba8577039a05ec04587131cfe12d46d54315862a030a6d5c0650e1636ac7b68f111dc203b426b820d04de030c1e1875f0ec21d8c442888710ea1eec3d3879b06260a3c12886770bc6029a73fc289060615dc0e68e7e85131c4c756939f051215dc79e935727893ab60bd82890aee13bc2758f59254e3e0a144c713198a3ab4176937f0aee07340bd808b00ca4e647b6810301da135c061875f0ec21d8c442888710ea20243bf87a70fe61e6c0bf82890d2218749db8f5928423b841a5820d04b10a267b684d701a6036406684ef1eb211cc99e8f0f05114dfe0bd87131d5a0bb46628577039a022c0328f6d01da135c061875f0ec6221443a88090fe61e6c9bf86910c3a4edc7ac94211dc23dd49c5c27327154ede26b80ed00ca11cc27d85a508a14dfe04585771eda03b40e6806509ae030c3b188750fe61d8444387a70efe1d7c442874b00de034c06684ef1eb211cc99e82891e1e05fc9a6c00500f14cf60328207002e0834226937f1dc13c3e0d2829f015a027c70b4ead8aee07340458ead1e9239fe73f93b89d5b1c547b68eff09ae0254720829d1016081c10a8f0e82f705ec0be8ead269a0c2499e8f42a69b4cf47a1934d1e654e3601580e09d5b) (ReplayFast.packedGroup 6 0x3a32205d3c50156028c00586cb0d7e1c5417d83db07be0fcc9eb837887c7019406180650ec621d43ba8da902710d3e29d8c56815702ac9e24345811a4ea20dcc4bf1bf902ae99380a300161c4c38a82fd1c3602ac7478f3f0126068c01387a701464f6c74781b900ca134427584f109de3cf47a18f3b08123aaa055c2fd0146002c3898715015612d405580a3001612b433183e31b4e0d3c3cb8344869f0bf405586910c3a0d3c70d80a30016019436586bf1b4e01cc3cb8e1325ce20bc152837d1c8a3a1475182f104e6102a331c44707c6369a256c0930122025c6fe84bf1d2d0f8e0058ebe81570d3c051871307c602ac74d87ff1c8a198c73a43e3814613c441784ef09a203640698e1b05fa002c03287130e2a36ac74a808d05da39140d180c31cde03f43b188750eea04e4725834b1dbd02ae05184f109d60d3c38980ab1d2e3dcc72286631ce102ae25693f5014613c441784d101b2034c70d82fd001601943898715015639140d1803301fa098430e817507c61fd417688651e0e39943bb877e8157023c25693f508e6028c278882f09a203340698e1b05fa0c2c0328e8705da030c25d84bf0ebe3a4c6fe888500b202ac3a5831d1d463a7c71e827900f512b605184f1105e13ac26880d31c360bf400587130e2a12b47708e271d2e3dcc178808d185512b605184f1105e134406982fd00161c4c38a84ad1c8a068c019829d0ee20bb4618c2f11da51dc6204808f08e6386c03283e301861d8c43a87f31f06112a256c0a309e220bc2688e1b1d0a0bc41f186231d450d3e70d82fd0146002c3898715069e3a3c79f80930346009c3d380a327b63a3c0dc877100ca134427584f109de3cf47a18eb71e750d3e70d82fd0146002c3898715095a0d3c25ace9b0126068c01387a6869f386c25680a3001612d41a78ead1d2a024c75f434f8e26386c2568da725a212d417e86910c3a0d3c176808d0146002c73f882f068a30c47708f750916396225ac2fd1c3612b4348861d069e0bb404680a300ca1c4c26a8e41105e030c618875f0ec6221443a88090fe64edc7508f73012612d270dc0a3001603940768e1b26ca3a6a256c0a309e220bc27784eb09a20364069834f05da023403280c30ec621d43ba84ad1c76392e051800b00ca1c4c38a8e951c8a068c737803301fa04e41a18e2c9c77028c00580650e261c546188e971ee639140d18e7101fa1dfa256c34f011a0bb405184f1105e134403280c30ec2221c39984ef09d6034c71d808d01461dc400580650e261c5474a8edf1eb2068c10684ad01fa041c00c803f1c9538ee05184f1105e13ac26880d300161c4c38a8c311d2e3dcc7708c2b9c8a068c73880fd069630aa1a7c2fd0146002c72f8e7927ea3c04743834f012638ec75fc0fb1ddd38ee0518e871c8a399438987150126002c0d181071c7600fc3b8806509d613c42778e271e0e36ac75bc4ad1d5711cc29d807908963a9e3f7874a9cf3397c17e80a300161c4c73c8da70d2201cc22392d10c3a384c9dc8f011da63c2404784d305e2122c3cb882f1cb139e617e80d309d630c47134e5f81ca03b47684dab8146002c38987151d2a36ac77e4e278146002c38987151d2e3bfc6d5d383034530c605184ab0ee120be0e781d31cf2391475045759dfe4fc475f43e380ca023c39f81748147028c07580ed1e264d5c1f1453da6c21fc21f1c0a301da03940758f131e7e0f8c76842a59d4e50ba0c1c38d0696308a051d3c5054a0be405184d1069e060c1a784d109b64e847b6434f89a2135426c84d31ed23ab41a741838a7a4c9a051c183054a15d405147ff89e23df2051c1831e7e028c38987150ed2060c3ff82a483070a9417c818300e2028c005871301f6278c07044af881212ba0c1d35703051f76389871519291dfe29d813a83074c9c15293f501461c4c38a84f109de19840c18f3b0ed23bf2330c1cb039a3d0a0c1c183054a4fd477a8f1b07c7028c3ee418389d613c406682a505f24fd403880a3011601940c180c30d1a0994130836104261984389877f05da39b47a383e31d6d1dfe3898f091cca3aac1f1c53b04f22c620c1c2a508e60be49fa80710146022c00580650ebe1d843b183e3110a221c43a861d10121dfc3ba826506860d8427d85c507fe08140d293eb03063992330cf4305da3c1a1f1c76310ea1fcc3b088870efe05d41468f611e790d369bb80c2854b4d5c152434985d64cea152c2a51e7e0a94051800b0e260d2426885c309a21c4c1a6932f1f1e138c26f8c311d9d0d3626887131b4e4b441f18f7c86930a9477181cb01160194152882f0cc20d3406180a30e261c541a4876900e6028c005871313c603ec07082f71e010d26051800b0e261b1c35f86431d9e0d246d546618016369c17e80731c263b8c78082f1041a1982417c1cb054a028c04580650e261c54417834d01861d7c442874b1dc632541c68f0127e250ac7614dab81461c4c38a87691b5520be0e582a50116019427584ef1eda3b8c7ae840905e2030c3b188750fe620bc22684791f0120be3118f80854b0a9400587131e16170a405c80909f516d604a82f701c116ce1c6896c854b022c38982a50b6a0d142d98f431db63cec0e6807325a24c9c00582fd0d22384c30e8f471dee122c1758e58868b1c4c26b84d3068916ce2da82a50146002c713834d0b66)))) (q (q (ReplayFast.packedGroup 6 0x1df60058dd08eef002c6f64775856e1dc63e4876990d61ed23b2c3ab05ad1d8e13483128ec3072c034834b27d502a604880f301511d7e94d92728b5f16bc0a08779095a0f122d7c5af15f20f12231c07308c51d5e2ea874183b61702331c7ab0f0512b641887de88170bc403481cb28524cec3cd88750fb5068e8d6834b2215060e3f0880081574d5c05140a7910a1df2051c1831e4e029c055818302e61b2c35f8e4506ee067c38f840101463c6a0c1c0ab014e002c0b48ddd1ba2023c0ea9353036606949b28e450016372c6dc93b31b6236d41738067039e01140d180a10eae221c3b081831bc1068e005829f05464f2c6e440ab815601c405380930e261c540ea81a300664f4471642a5806a110a055c0a701261c4c38a81d5034600cc05581eb8e2a4efa055c0a71c8a1b2c35f837d001602ac0f587130e2a024c0ea81a301fa4d4c07d936502e6067c72282a503ea12b4331840b01463bfc7bb8e711eda385c04681cf02721364074937c8cc71c4c38a8093034603f40138173033e391417e80e109a213c4277882f01463bfc7388f6d1c2e3dcc7ac808d0cc512b62568e6a8af3002c6e742a587fe05a4152800b09563772256c34b1db1103611892928817019c0348e62814f12b40538f1b081a029e9e29327014e002c20585791bb9102e0538741081615e60b480fb05f201c436586bf0af2008400e8e2d04c20ddc70086b783ae03822bcc6c70d6e1c6c2bc8615096a03ec038871d0d961afc3648151010a0ddc0b5815d1c5a14a424c8037088515e603886cb0d7e2f040a88376881712d42bc800b1bb6102c20484b50016376c6f08ded08e201ac1c682ed01f60be49fa93710d6e1c4c363871b0e2a1d7c1918e31053e36fc30a820b27d21ea443a87f3089a187434884f10b7a2bb43248c928ebf002c1ff8dce8e83029c00593f51b9205a477a473784260912330c1450225197610982428b67032406685c28af3136c3a0457588e24e42147d3bb051d12d62778eac895b3a3400581691b75103600581691ba10d3e1818690868f01b40288084837313b432140a7814e4f12061c7650185060e26993a6814f029c0c18e8f1d2e0d1c76a857903710d1e74282f100d23a5c04781c701ba036c06787150d223a8c74d861d09a60d3c9f88579053a3a0c6fe820704da0d1a1a7ce971d36134c06d80dd0d2218740478e85001636ec0e3840d01d20d3c6fe440d9d0e08341788069001636ec06187631d1a21d43cd815704b20d2c72d434781d20f0a0c1c183068d0d3e0f4804d1d650d1e00581eb9ba205a478d4183a64e029c0e380dd01b61b2c35f86910c3a060c7708f7500d20bc40eb837d1ce2040c1a581eb041a1e7412c41eb8aea09b45724183814e036c06786cb0d7e1c54330837d03d64fc42bc8299063a0a940ed857701b60374348861d0116071c76485b31c46060c2068ee91efa3e34136806705e203a41a641eb814e076c36586bf0cc20df41a38447014e0d3c0f582a52596060c1c684ac83d707ac18e865c869f16cc25a838d095a060c1a5834e8cc3075c05344ad8e261c5425644b59e0212fc7034347814e03741a344ad984e12ac611434fa85a0a92053c0a7264d05e6281929e814f05e42bc80a71d2e06e60dc8e9a814f05e41a784ef0502029c79e8dad1e7d0d3e38a809505ee0a740148e12814f022c1a78179012a0bdc38a829d0af2029c39b84b5095a19847708e711eb23db470b8f7305e20d2c08186638a7603a49d44661814e1afc365837d0af21c5404a82f7053219842bb831d054919869c08f7c8b6739d425f8df8896b002c2058ddc895b00cc01486cb0d7e055c1ba814a8817002c6f084bf1b610d3e2058e8f069e20ba205c661069f1e5c05341838aee4e641a58ee882f34c9c36586bf02f20df400582fd03063a3c6dd8e9b00da03e41a784ef09590d3e7428e5b0696029c74a834f1d41060e0bc840b096a01cc277879705fa1b2c35f837d030603e407080910b663cf47018f3e8b671c4c38a838d129e25b44b9939909560d2c77044b58d961afc1be87131b4e029c25a8f3d1db63cec7a18e6d0a7615dc6278b19049a1a346a344b5814e1c541c687dd273212d47708f591ee60d2c29d8c20896b1c549cc85771dd20d2c2558c2683071b2c35f837d00161c4c38a8dc51b7237442de818288170bf436586bf06fa002c3898dc91dee3bfc7698e6500da03e41a5840b09de03844af84ab12b5102e7328713014e3bf4783853b0aee313a0bcd327081601bc00582fd01f605e46d380e10f2e05446dd800b0e261c542de85b31ba105e6005817902a236ea0bcc4f1001605e425a81511bd112d620581510aee002c38987150ed23742256c4ad01c1102e00581511b9102ae05582ed05d63b6a055cc311ded028e25582a480174f1c20580ab0cc64c9c00584b501260c1403893530e2a0f6c1ef81f901c213c41b580a31cce074478a40a789e2369a051c0a3014e4c9a051ce1b0156102c0058715060a0f6c9fa875f014607d49a940a38156028c74382e326ae3a223afc0ab0816002c38a830507b601c40328713096a024c9a981a301fa07e407084d10ebe030c046808f1c4d1d7e055800b0e2a0c141ef834300ca1d8c43a8775027202ac0058715060a0f7c1ad80a327b1198e9ab80aa896b02ac205800b0e2a0c141ef835b0146) (q (ReplayFast.packedGroup 6 0x21ec79fc7190d3e1bfa79ec88906524e8c1c94f3b98f21bea79bc31d0d313c9e19483929e2b085414b4f13811e023477f4f0b98f21bfa780cf010f153c26045808903593c1e6498f05904e3c0643d86fe9dff177c3374efd8a02160277dc0690fee4e3c99f9393001e094a77bc09101e6038277ac01f047d3ba6207849108b53b9e02c93429dc70e341e24ee19dc607247704ee39dc643d40e8914c9dc7073c0e581d321ed3b860e681cb22293b7e20484791d871134753807a8b0b13b40ea8ec30b0a07ec2dd4edb80ce14ec43892c102813b5636f82449da7010c075827b090a01ea768c04308da1134767cea700f13b260ee810b03353b0e2c28bc09d7f073c1a581389d6f1d2c03d4eb380b24e6a756c6930e593aae31586310da53a8e39486949d4309ac1a44e9f8b3e1cb220dc41b08321b4a74dc08d05da4d6a147c08d05da0e341474e93a662094a3b0c34b0ec24d2412841a3834647da747c41508790ff61fe872c9d1b05448854e8985f603ec1fb83229d070824a15933104a139fe3b882b49cf301bc0f180e087f30fe43964e75891201e43aa880d09f5399e1ed83dd0752399a738c2fd06451ade03786b69cdf01549a14e6d871a072c0bf4e6b87ba399e19792c89ccb0ebc34082dc87970f2c0704e6383ce396a1b7c05f08790d9e1b783670da5397e17286210d0d396e18492b29cb313b42304e4b881e3916276845a9c830ca41c74e3d90e638ee40284cc9c5b0cec3e287e507c9389e09d8e23a57e1ce270dc40f08b5384e207843c9c0700dc21f4dfd8dba1cb26fcc7290d3937b696682529bd304ec9b7876a9bcb14ec0a04de18a2a04926eed2d5047d376e20784629bab18742314dd180ae4d0a6e7c4ef081e11726e5c73d0f853726202844c9b8b01349a14dbf86120b6627780e085ab0b6439482d49b770c241ee4db9a576182a6dac0f3273536c61c483e107a936b605087590e9e01da44bc40f0881225638c87eb07cd07060e081c30e59105620a84130da5224e0e6879e85a7015c16940a980ae02a2169c2d3273522461a987bd8f9e1f0a3c9c2e30542082c3de828a846f08dc3c987a8911b223c41c85c8911714042128516910f01540de80a886f705441b9c3730d8a0dea1f1c07107c516be0e985ae910b139434543c380d20f0a1a6c069069921f602e92ae8e6301ac3984875811a4fa2257c08f095d199e178866690e313749c3486b81124fb2434c71525a50a3626a828c8b7b1c449d2400b801616f2433c05b047d219624492c28e131b74384407b80ca01ea03bc06500ed01f6032807c80f3019403c407f80ca01fa336c70d0cd919be386866e8cd71c3433546698e1a19a22bfc70f0afd15ee387857a8c131b5c304460b8dae182a0bfc08b02fd09460348250851702341454181811606020c2c08b0309113e035844e889b01ac22640a181120282225c06b0895114e035845288a301ac228425580d2095212cc06904b1094e034825284af01a412b414180ce050209dc067027504f6033813c827f019c09f413980ce04e219fc6db067d0cf636d833c86831b6c1a0451d8db2147228dc6d90a35146636c851886771b6c19d46fd8daa1bf21c7c711071d160638785808afb1c3c2be43938e220e4a1c8c71107211c0636a87008a2f1b6428b460d8dae1832302c6d70c09181e36b860690bf21f4438481d90fa207241fc87d107d213e446888a900722344014789911a1e2239ac8750e6920ee43a884e8f2721d43c9476f90ea1dba3cfc8850f3d1cbe442872e8fdb221442f47eb8fda1faa3ecc7ed0fb11f363f687cc8f731fb43dc478f8fda1e3a41cc83b107120a641d8828902f20ec40b48079076201a3fec83b0ff91e3641d878c90b321ac42c484990d62122402c86b10091fee43587fa908321ac420473d912e1cf242ac89710a91f863f0886890a71f8442948338fc220ca406c7e1101920c6418886690a320c4428479590621e52410c86510411cce44387328f23221c3c84719912a1c62447c8930e31222e445871890e7224438c486d911e1c62359c8730d651cf643686b280331cf400c47398e72006239ac73500311cce39980188e5f1cbc00c43c1871a072c17683c0869301a41a44dab8206019c9b34da980e238b26d3c6db2799324e38793e6986302549724c2b812a4b7a613c09525c10b0e04a82c2815f024405746158dbe1852611c071250d097e038825e8967025c25944b7812e12da133c07104cd098e038826284c301c4130426580e2099214ec09505390a5604a8294852f025414b4299812a0a62610c095252d0a6e04a829a873b1c541ce45298dc214a22c6c7130b19163e389858e8b231c4c2c8458b8e26162a22ec07308b9052e037814a815b024405646138dbe184a30dc6df0c35185e36f86168c331b7c30c452f8dc214ba295c6e10a55149e37085268a5b1b84296408580da0212382c6dd0e091c1e36e870687471c541d1439f8e2a0e7a1cdc71507352f060499284833b024c0ce419b8126066a0d0c0930341164e389859288bf01cc22f446180e6118257cc4a5015507ae04a81ea95db002c9d6494f8de24bba417c417256d200602892a48fff01c493a47f3801637a23efc00b1bc91f760058de08f6b002c6ee47ab8016376a3cec00b1ba91e6e0058dca8f2f002c6e44783801637123bfc00b1b71) (ReplayFast.packedGroup 6 0x1ba436a8711012e02440438095012619f4447884f107221e437f854d13920cb4141838f2272441484991db077e0ef404d940b09a613742e648f5913e1b5438883fb0aa623d447c86e90dfe21e442786770cf627e247cc5530daa50dc42788790dfe1b9c4ac48f58aa623e440b8511034a1c44048802d003a23d409081330a321a8c37f9055283621e247ac5530daa1c4447f88f5012a1b54388943712be1c6414187b923be19344ae867f0bda1854113809f056d23d693f887911ea213a47fc5530daa1c4447f884f10f249fc46548ff8cee239a47cc6d50e222204447927f286d227e47c889f11fe1ba4388907304062422839c6d50aa61bfc43c8913109d227e47c83fb28920344048802f01265134482825f113e41cc47c944901a2033c049817721e644b41a583df2285227ea268905065a1b5438880930b3e227c0bb891321e644b438c834b287141ce44f83ad11b10fee1fd8ed5123941b619e87cd11061bfa489c675122541a62ae85269fdf21043e44ed58756024404a831d2889247e193833c87f70fec4be48db8122024c2cf88d9825a0712469c70d12e5227641893dc87f70e1450f944903ea0fec48f8ed5113a0344017825f07fe0fd40b4909502ee23642cb85952876234c46d816d20d2154c84c4ed5805e0a7c00e823f1daa0344017825f053e02548ab8fef22c209c48b54fef81a2503a76ac0d1005e097c14f809502d23b547ed827923393b560688095281e3fba48fc0d1053e503c48f4943a6ee1c6248fc29f0122007401783f5123e0e344a1823f2109247e14f801d005e45ba1fdd449070a287c14f943d003a00bc1ff83f502d2247c84a907320da3b541fd509581a200bc12f8095012643c4895913722763f041a59094923f07d4101891e9fdf09ac1348feea12b09bc46550698122025486291d5232e42547f881a704de22724a1c2a70542427a1fdc3fb0e5a0074017867f0485247e1fa83ff01a200bc12f90fb123e250c834491f8e221b544659437123e4596116908ba572369a834c091012a027c8459069069642524a1c28311ce45941168942a2cb257c8b286e9289a27ac37f894328b721e43e28da6a2df41cc11f906ca0e7024404982a7054241ca87dc29f003a00bc11f80d104be024404a88a3113a2284116906d21f60e34842d085054645baa2cc5df0c0d50f606880cf012e0f7c0515165a87a22ca7c7c6d50aa6223c43688171f1d43ee8b290fb0696455aa2bc4ab0af551562808518a89b025c04985972899514e2ef8283095619baa28c519289f0cf4892c7cd103141b60488095012641b489182a3224951362828590a8970074017823ea893033c016814aa88f3b5416e54458d020b6aa21c8731082181276fc4db1dbd510616e943f803a00bc122543d82ee276a863c711109d23d647a867712850e3e388838ea133024404a838d2132069c86354258f9a5092a1dc02d003a04caa1cc7d9072150de33b895ea86b0ca497e5433805a00743708132a863268c2a989d693d726ac2a989eaa85f154c280942da21621b2a14d33b0a2d509644186fca19b450c85181a7219943468689147034e42aaa11c2ff04360982a0fd41f28434d1409c541d85f25052a0dc6db0f8a213c1598340871f19dc141888927460e3aa0cc22104461b4aa0bc08d05c64f72a0ac21304c1504e03482090e5d503e07d83ff064550363128450a817040c7875409811e13743cf540785e2074c9c9540583be0e640cd540181f64ffe0ec80e0a7e303ec9f6c1db01c14fae2778460a7d30bdc14b429585ee0aec10a8294a7cf177c30553db897e12ec82c53d98daa4f5e63c927e9d9f3b3c22553d381e6417a3c9c6650f251d76151875ca7a31f843d7475d81421d749ef53cf8392040c0bf4de19072223a024c0491bc11a263328688a79b025418080e0a7970c1412f53c98b3207123b6c4830a2a1db403c53c381fe040c825476d8eda0492787c0671e1d4d660e4817f26b204ea9e0c05f00714efe10582a727bd4ee62f993b78dea1b4a9d9c1dd0216052a9bcc4e726f14eb60ef839906020f529d3c399184d0b4616880f527354e9697487e6a7430f1c197839aa73315b495553918bba181a9c6c4ff0a8a14629c5c59b0e594e262cd8526a70f1bcc3825385820e066a9c1c42109994b86044867925c14e063668612a6ff0c041ee537d8a0a149a9bcc41708b94dde3c781aea6eb20fc42b5371867e1abc30553698cfe1a729b3c67f0e594d9636e8445875e1a04396443b8876008c222535b8d8e1cb29abc41108794d4e97786c10c294d3640c933d864e1f3419d533b902e223a998c5970a0a14a2997c6731e254b96408883d0c0a1ab428b52e18856133296fc5050a594b6e0c881c4a5a719dc966c88910aa19b2965c5530dfd4b0e219852ea56f03ec2ec81db25694ace43988590cdd4abe36686150c26017c209843ca54f168c2c6529b8a92453428c52978b324a1a2e4c8350b914a1e0c8858ca50b10cc96d5275864a0cf28a6c81711021bfa885c8130a3143de18083daa1eb21e437f4f8f90f6146435186fe9f1b17c42f780389f0714142c54e0d863238327bec3a70e593dde99483e683f707ec0f680e09eeb21ec93f4f738ac217627b6c5431ed304b42944f61824206ba7aec7b9056d3d662a486fe9e9b15247854f4790b221ca7a1c78b0f1e))) (q (ReplayFast.packedGroup 6 0x12147d190df294601cc87250df842201cca3d50d79f4608447d480732406059c86b4fab8cfe424a419c5b110661dea7d1c47908da08447d4807328f6059c86f42119f521194015801b1f4610f4291821100da1194015801b087a148c9384fa380e63e8c870807300da3eac7d354a5836a4d0a7d1cfa32947059c7d4548f8f9a0d027d1c06d291e3e8c8088479243d3e8ea47806d1f5211cc0b08fa2a91f01cc906806d00e6523c806547d8dce1bfa7d4d47d02be3ea2a4bc07329054c5637e93150679438e075826f05ca1e7c787874b000a01da7d4c0731f52525c871848921c1525e23b847321d53ea6039806d1f523e9aa3ec07328fa525aa50c07300da526496794a108de4102a50c07300da4b3c822549f841a0f0aa4ec2eb277d526e7f7860ca93311dc23c847324d14dce17593729d0709ac741549780e601b4806901308de4042a4ad3b504a5524e1ea9018a8bb09a4a2e5491a84a247a3dacaf90f69523e03984730916484aa46d01508d6402aa45c6a50679520ea4184890916495aa41d251091a494a7d5c48b21c908462399482841f0844107873c9f533eac2378fa8a4e349c47d4548988d64092a43c5df0ce6181a803c5ed0c293fae8038feaa90b0bc43b3548388f243b2a40c7c50681190632086c10c7951f6a3e848d28ff11dc909547da41e11e4911547ba8f612142369212a8f7480c23c920aa8f311b490354778dbe4d9aa3ac0d9005612caa05c1c9281551ce43c94718f8a0ceaa37c2311b4d51b68e1900ca8d701cc036900d08e24052938c07300da3ebc2388fa69d87005c0038ec2a4b719fc30951c388e611fc90151178de60e0438251038d061cb2819d42b0e96093c3cf500389fe145a716c3271c593b462028ed0918f496c46349c584d209ac80149579fde0cea463c957070a51ac8198071239601bc88f89d1138a255c06b80d50706440c463834b07ba48d2881c27324dd40cea3589d1206601bc039911700e2440c4e291210c4609cc4a788e2a067255c1c2807100e6274429a91c328d627144ab80d701aa0e0c81988c706960f74916503380e201cc8e1827324b12716039806f00da410c7de85352065255ea35925b00de01cc03892212422443c8d9853525de1bc437989c512ae093446a525b81b203542e051d184b24d240a051cfa4b6473c8e1861f23a1496e93892590c42496a938c6230c4a49c2a35c16d01aa03642e0946b0e0a1bc44e8946d08922822a36c56f133151ae0399210a00f09a480354698e5a167c21e4fcf84e23f3aa33c2bb064551962cc872ca8c709bc135916ca8c301cc038945f8bda18faa23c725288d517617283c28e631cc412942258d9a1b441125453853a0a5ca28c32f288b0e9c1ce543d880a11a4225543b804600ac018803724fa14aaa1cc4ef08b90b0610d82c118553cce1828f32a86f03340658690a743104425c475d843e097a3adc38d05461d6c0bf800500261d723adc78526d61eb43ad8875000e02829bbc57703094dc60e982f507891d76171875ca6af019c0e893dca3b7107c369519d8b0e4b428b7c2eb04b122760788084861f023c332820d061e094c44e87a0861f0c3c3d7c28b0f5e22763f08686861f0c3c44e8686a2d713ac20f84b2a2c321cc8abc8590cd1452642a87c2a2870e949d04823904606b289dc09f13e944e638a83a50e59441637286faa18b19e486250fb902a206442087cd26e143ce2ef8604a1e31a8c3529450a18b109c3288604a13f1a9437e509983b24f3284ac6ad0a26182a849c5ed0c25421632385dd0cf218142649075900e210a839c6150c26017c9ab4f598cfa027c4398805099d3a4e2178437007127d60d892f70a350a9600f82a493af158499849af80b202ba4afc6db211525668ca91ad0cca46da4aac24d236922de76a809a9143045419f45bb90da4ba419d42b38ace1c1a155ce9300f5090e25d91a8813725f4121809b123a07f445e83fb05560fec4f18595012e024c450409b848607f404d83fb122e22dc04f82b305062842159c091012a424a121c09b07f6025c04a85bb122e090ca2689dd05662842484c6ed0bc64a6247cc2ad2125090e1fd809b0b76245c33e89af0e22025447c88eb048619fc508869d05060c2c48491df056a09b48ca49098db24a2a121c8eb135e245c018801d005e27f42218243085608bc8bc48ff8cea514a2ddc9d503ea16ea459c6f10e0916ee1fd80d3019e024c45985bb11fe45244f18177117923fe4f185a513e923e606888f5805e097a459c3fb0e0a229e06980cf012e024c36185c10b25228e6f085ca91431644361889f8ada1c1a04dc09b12c90aae0bb80910126027c83a409ba8920fec44f809b03ea2284a2688a30556080c4eb42ab8daa03440488095005e024c0bb832d0e2244e483a90f305561c643ec83910696097c89648a3a89a22b41fd8097012a0acc45948a1913e026c50b89b5040619dc36a8711109e21e43748f59137d1ace35983bf902e145a159c2830956476a04dc1f5113e026c159944d115a1b5438883bf11124bcc45988ab0b9b12ac93943bf8cee22ca159c1f505650e3e215851685670fec1c786e90daa1c440488095114e154c45086ff10f21f144278da705660aa4849438f83ea228a04dc89f0daa1c4447a809b286e2554444944d25e6256c0bb8c9312b1026ea2483fb113e) (q (ReplayFast.packedGroup 6 0x4e7c2598505082214b27e0d39f096600dc20e9287053515fe2bf87b70112023449286810cfe09043d890809ebb00840118931852e1a4e06f84b28aff24942bf868118561a4c7ae80df060612cc20b89309ebb30ac14b8037096613ac27389318e1a19c4047808d0c82282c49885e30cdd3c1631287308f6f24943db80f30d0219fc9cd8057015a1ec4045808f036a449a4fbc1910b1d1ede49289f7019a12cc01b80230d0218f449280af0cfe091c3db49f78d0202b49cd80210046015c25980df052e1eda4c9c7290e4e24460c889038b1a1b4496447b78116023433f87b1036a448a3d8d001046208b448546938e4e19c40478089011a244433f89f704660adc3d887b725e6201c26684210856109c4d489930d2627a42b285270a0a271a3d9c08b011a3c9a3bfc02300aa4b7c25b46938e4e250231ec0cb019a0a5c01b84b28aff249439386710116023c044808d0b4618f4488867f13ee08cc15b87b30f621edc97492f3100e15fc26689d9084210ac4d485051e0918f649285a30db619c40478089011a1c343408fc10c7a425c349822700ae02bc38c8f5d12051a4e047808d0112425c33f868122ce1a4c16891e3009a3fdc13c90008d27023404791670112425c33f868123ae1dfc07886928eff0224046808f212e4e6c02686939fee09d4800463d9f82249433f8681011e0224615863d01960a5c01082150d2603d4859877f210e09b480046938cfe023c04486930efe41dc84346938cfe022c04780f11faa02ba31ec9250d0230ac7e0867f20e218f4120907c8c7b022c044808f20f20784615877f0d260bdc85990b5052e18840148223141616d4276863ca0fb022404790870efe19fc83bd0a104d24002838cc2b0cfe022c04780ad273600840268057052e0bdc7eac1b52266449c7ea900191be08cc45f4fd5a0023f541379170a00309a413590009f83249433f86db0d021c3439486710162004400180b90116023c044808d09d212cc9cf80370046104420f84170b0e091c83b9071224644f489f939b05a203c48a091371f82119c13a807b0e961fbc22685e3256541de045808918560a6c14b80cb06020c0c9cd839d20fa41dc83786c51e2718943218a0a9dd313b477449038e4e19c4045808f01121a0433f890b1e26216c4038829099a15fc210842b120623f428294b5825a14b2488c681122152ce38c878f035952c638789e0938f023c4e3927313b13d1e11982b69e0b14b408a8340928315742ec493b832251aa49bc21304bd24c636d8f46899721cc40284ca925b0cbc1ba49278dce3c1493949258e4e19c404780890cfe250449d8f1310b6201c41484cd084e2494a588937124e24c4939892c924f1c9c33889410cfe24ec789885b100e023c04484cd084e249421589270842215c43d85050a4e150c2b1894528fa24b2a58c08b011e108421589270aba149c27e85050b0224c2a57c649045e19ec9c854ad85f209927aac033003e0912767cf55000600447674c31873a0e8c1d38c30a9570d6413154a987fe0812a53c21304c53b0e7618254a9471b3c31f54a18da20de2398cec30e6145be106916ea933016c099549788564f9aa46c59b0a51522637586e71b3d520e2398758a8f71bd42f68638a59f51ec9674ce3a5920aec4344865a8f64104432904494d32f5c671812114d151eea4c9482949300f45244e5b80da03c472d4dc581e23712a35c5050b195176369841524e317d401c520387be0f746d6c3a5259130ae10d8c2a949303946d645bf89d2161c2df4a37a406292451b823114752926116822f1491480e5108a2f0466288a870c681064511162ce8444a1bf0be413049bb8cf218124d2c9bb134a15344ce49bb8aa615244dd50d7864e4a62847c74b00ed40c62808516918b21e428088c49fff0824a2e4de19bc2173a161c39505853ea611f86189f4f0d0c9d648d187e60f723bfc089011e423a0b3c16702da1dfa462c8110a2d226e468889b024223120b3d4a102cd3e9636192ee9bd31f7c39649ed8af21cb23bfc77f00da51ac808477f82ce11e4239921e8edf074429d813a82cf059c039876f2426122c906476f82da525c0b347598eb211fc24292528eb348ec245923e84234e5c050416780da01cc0b3900d042201cc03689ed00da01cc232802b00361d642888515087a408a3acc06d00e6045406a80271f4a1d647ce876f1f8e06d40ce476f80da01cc08a8fa50eb23e74063801b268601b4039806f1f6e03fc0e4813b0ee64d043ac8f9d034a04940238fd3018e0b4c03680731bb21eac0e0475980da01cc0378fb701fe1d647e381c91bd21dfa3acc04500da01cc0378fb701fe01c47f180d701aa009c0ce87d1034a04943b5876f26de1d6475f813b203202cc1cc80a11fea0a7c151940f1ffd3e962a19331133908460368073205e084443290309f474cc421e477f808a069c09242118efe1584232802b003610f4108477f80da01cc806806f1f6e1dfc4f6c16d20611dfe299854b0a9e231c4f6421180e601b41089023205e11f481a4211936e40ac233904082cf3e8c108807300da059ca46900c82cf3e8c7d4807300da1dfc0b38fa6936f11c4a44477f84223e8c7d28fa88017168c06c80d500de01b401580270e261dfc788931f0a76002c4db4fa5a1ae01b42358fa4a1af01b40b38fae9f4b059c7d24fa3a1ae) (ReplayFast.packedGroup 6 0x557c38c81210fd61e3c0d581b102e602641cf82db0762556aaafc70d0db2304c8509555911e21cc215880710821334aaa8dbaaa9f089c16e54a98e1a29eca5b8553295219d4aab8a4ea9531c34a548f8f979e04847c754a98aa60e9ca549537aa6e0c2caa7954ca953154c36c83a7094a52a42c18f7d2abb1af41cd83b10e1a1b6433a87190d3a1facaadc30b07d152a61cf92c907620cbca548bbf2ab345843428694aaaf1b6438c888f109e3c2c3e6881710f21a8c380927b0a2e180c54a4f8f8cea3e3aaaac22701320b72aa7c22705ad29eeaa78a7aaaa712ccaa8c4eb0d29553e34e82bb0c2a45ac34a55378242154c8789536aa9b048487892ceaa97025c74986130c36107c11e8038aa8b17b430a8613047a54ee20892bd096554e62ca8f7caa6f154c9f954f98a1a06642c654c984624e42834c4f720d152e61bf8400a903191437e510b8f961f3440b87190d52146a607cc112676303a53dc281094a29ec69b92cd1a7d2a2636d8f0a94f7551436d8281296e0e9c38a84a514f637f42ca8a890a86253c88592cd1ace15146c7510ba2164cec6ad85451b054cee33a9480a21736042a28d5895130a0454492cd153a4b3436d8121085619e428e8815102e210444786a72992182a544cd9905022a5438686db024219d48854a7baa8a1b6c14094b7094a29ec9668a891b42150ca9d85950bb12a269668a9d02422a246d052cba6761472544d0f10dfe21e43e2913d2a6d29eeaa294b7094a2a242ca8a7b2247150c2ec4a7ba9721c3436d92cb02422a4c53d867522454b2e38686db2596357433a84ff28592a26a5c86db05022a24a9d94f91b0952e66cb8d5b29722a42544c28115120484a9c92cb8e1a1b6caa54a89951219d4965554ba1e2552633a8f0aaa8f10ac80153b98e2a0cbc9dc5545894a0a04aa29358959b30443298accaa8b1b6460d91371829550e33a9080aa83105ca9fc4e7096554f633a92b2aa77154c2a48d53226e353aa9cd4f71b4154de40886db0a32145c090953508562a42a9ac70d2a6719d442755318932014c25054b78b320644a5b4e6b833a39aaa97c3270a064a62a96c54914f154ae36f8f7caa531c342ef86732a4f4aec3035525864e51caa91c3090d31458638685df0ce64582a90c8790fa649ca599c6570c962ccaa8fcd6d2a3b15346a452cfa59e1bfaa8dc09724fa149c2948411025600e2a8cc6e11efb1c547be551781ba0f72a8ac4110ace149aa89c6d50dae304aa88c5570a9e354aa87c3b3295154360b38998932b059c4ca550b82ee3c9aa84c6e720ed541e0198035053a037c25c54e781b60374a73550583be0f6a2e4c7d30b91540e27f885eaa030c9c19f54ef805653baa7fc30b07d94fce9f986fea9fb153468a54fb8a92353a77fc6731dfd53e62a28d5ca9ef1b6c89b8d9aa9eb05cc77e54f38ca62d0aa78c1e901c153be06c84b8a9db1c44a1ac6db286953ae40b8842a9d3107c20886128447088c10a8614a9cf0a7401b84b8a9cb15246a954e3864e372c48f54e18842184a0eec1dd02160672a6fc6ff227f21e43e28811227d53768928518a9b7089c21086189e033c040d5510ba56621b4356910aa5971c3436d9137109e4acc54988790d424b2aa6cc8790e01535e427886d10f24ba4a4586fca9ab1ab495954d38bda533aa68d33b0a35533e3788638a99b1f0c19d54cb8ade1262a64cb4304623662a40c5e32565337e2a6855719bd4b3ea408878a3af475c2a38bf090cb4b3c43252f58a024bd477e5377a6ee146a97ad2f50a2d1036329840ca6530fb499486fca97313fca5c54c780460912a62c6b50e59530e2758698a5ff3c9c97f8da6a9831b9c5fc54bf82424e32a5ec42925b152ee2a18706a973048494d54b78b1a1aec3898f7ca5371b9c94d54ab90321f3448f54a99eee49faa4bc23d0c31511e38c92b30f9a1abc19e540da5d20cf2a03c6d50db22faaa00c1d501c14ace38692b29247059c49153e790f21bea975d2eb06814dde8928340a6b32f945f492cd8dae44da943c4ff21ad475e2a8854517a545c61818696a2cf086c17f829c99df15442a9854519dd45060ea8204a26f1c343399136a27f146489ec6b106793cf63888f3ca26f177c95949438db204844a1512798f21c02891c6e71e1542d63748bc2a143304c3398c1897931c443868bc8a10f154c2a28bf6a10b49fc5e150818e1a4b3283ec3871e5941e63868c1aa0ef1534785400b80161cb23adc2e70eb53d0e36a8f429d37072c74d428f83960a3a838c721288d25563268954a0d3109c842500180d2501a76dc1d11db53b8e1768ee28ec30bc43b04c318d9e30c27a4c0fb29513cce33994969cb7024472d49b788f226da789c1cd26ed3a96271940c9d2f0beca004e9582064d6243ac2ed10e912be26d84ae90e301ac438486b807a21aa743c59b20d127de2cc89f69277165c49d4e85843a52aa2dfc1e10b7d36ee33993e683c7078c7994c2183ce36ea492c08b0e26023c74b92d11d2a023474393f51d0a3d2475286c70d7e3c4a3f9c7130e2a068401a935101ba12e40ef80a28017035403680730f561c4c06c800b0b861fca161c3010585244e33e891291a71c44469489d809a22723dbc2ff18411dfe9a180590efd1ec631e8f5d273515fe3db857f0112023c340867f124a1ec412090868f6319fc34087b09fab))))) (q (q (q (ReplayFast.packedGroup 6 0x2e22ab2cfc117d9553e1408efe9f830fa434084a51326559454e867f0d0219c46cc954f176204847e0554fa0f2553aab2c4a50e1a55a44889564a89f513c28e556587d219fc3408993152a5594ab483e90ce2027c090870d0db2223c3c681b0aad30fa4ab295690d0219c4ab6556f865e450c1e386f3070230ac1ba556d8e1a1b6443988411e6655ae1188abaaad319fc3408baaaacf00846d44f5d8e1a24422c4c6f50e2a025ca6f91430b123d74a0c93b900715596ab283e90d022d624c9c7270962264aab2c4a507d219fcab1c70d12223052ab0c0cd06461a6aaafc3270dda1cf2aadc6730cee2d4aa7ed4fd1a4d55667f78340aa87194c58b53f7a7ee1a72a01d4030d3954963678868aa030cbc37a8378a95752ac9c654dd89fe537448f4ceb8a92155467554298db250a2a40d52524fd51ce19394730dfd476e615892c9eeb21b42a98f749e1b3ea47865075899a41d43054fc1813e476a31ec56925dd160e372948087d318f4481858314ea160c69f83e91f82160c1f49500aa7b015c0575501894a54f436d9500aa7b2f9436b9558aa031c3433a87190f722e2469b809f04664584a7dc2b9296f1a1451dc30b0d35160e31e89030b062a741f48fc107d218f4481858314761c342528911152928ee36c84a52ab228ea9acc9571e654cf6119933b864e0cea93ac5151b75244621586750db2223c4369137100e20fc26682a71e65240e2cc83a91221160e1f48fc107d2160c4818ba7024212945d8809f1b32476e36c82330856442c266833f100a1aac4394943883a476a498d48f0e31240e25290791f82553a2c1c3e91f82160a3d8d0070c821a6ca3d93e48b0724c431e83e90cea048438686d90e321f343d8872b0b0649d496447b18f621c3433a809f128605cc481858d074a1074786cf0d09651ec625287b117554b4e2a485531a9d4206119834092630fa44988fc1aaa63ea601b80231f513c3606f80cd298524c625286d92ab230523d8c6d92ab108de60a86d9226e10ac2ef870d0db2223c4369161100e20fc17784cd1e6626ec04f809d04164efc3298236896324c47ae87b11856025c7e083a90322037c06e84b1257a16340e292ed04421b0c0a6815f03ea0de41ee463d8c7a0fa449894b7210234fc36d8c2b050255042528f0ca10312941f48281126252dc31e93589e1b1c349668b8326764b4c69886850c81368e99e87188c7b18f48408da307d224c4a5b8c2b2a823c3454e544786161a72840c599032244e435d858c9e1b0a042528f0d0b324b3454a4f0d8db244e435d86b50d7216340c892cd0cea4cec8408f0d151d368e31e83e9126252dc7ae8281034a04cc6d194fb288e2e9c09083a50db21c546d08d991bfa160ca6f842b22162ec4a808c72a88f0a042529446aa0308cca8054478e1a048436c8675288d53ee25290792a9e1b64aa084a52a8654f489b86850bb6303ca678c129b4730ac1409541094a556ca7d8ba702421b646cc8da30b0610ac885891f18e6537e1d2832f078e0e726d1d1390d76368c2c6871902e6537a5d3c6790cfa2e9aa7dc12105021c3436c91370cea223c95988170d5a14642a9820329f5556e83c954f0db2550c89b86850c82303a31ec3e90c7a556c25980372abb0a5c17b9170aab7037ca61c3232985555604f928b056d553e36c954e926300cc01a8930aa9f2d54608867d085638f604f8e3ca96f3d74a5b80371f53107c2088fa8a96f12cc11192bca9672d5433e8f8f813e52ca53dc553148f0484a5443e9874e1c54a5b8a7b07d237f42c1839f25921b3c19a832f148e3e3c66983dc948f032406e84b3004610449a182dd0c2609121f4ca471a7e52dc5238a75148e29ec6698bed19761b6c38683a707d20c9433a87190fd61f3419d822729fe0b5a1f4c6db0e1a19d41f48718aa97210c42287cd102e555419f553986160b5a94dc7cd0cea1c62891c553295144163229104948f52dc523929b153a54e42ca8c1b0242448c6d055399b1a302409094e529514a6e52394b714f6334c94d8a650e1a0e9c54695390d7a0e6c33a83b10db2225294dc70d074e29ec66986d92a9e4a6c2ca890302e6552c5e7554f874e29ec94d955d2a71552e09086752a6f1c64a6fc78f0355448e89194a9a1e2537a94dca47181a3644090870d0db219d438c87cd067a1ac494d8d56976b15245f84a47a96e29ec5238a9d19a6336c6d083a72951291ea5b8cd30b8a291c5da4f8f8196037c18c84b305b6008c9a14cd3863a1a725daca9f0e1a154c527867515121b9c5404a478e1a29ec52386d9176a334c5e686750242223c40b938d1981334e3868f8e976b1c3436c83a7176a307409086750e321e3c3e683e903620c9404c954f067d2ed61d385532a6e154c38686d90cea1c644278de110f213dc93f83e9066a0cbc19b89492a962ed21f4c78f0fd60e9c1d0839b02e60ec40d683e901320c2c16d4a4794f652dc2528cd3148e363aaaac6b10a35291e36c83a70e1a19d452395551b09291e33a870d2ab6291ca969556aab719d438686d9074e556c38c81210f9a0d0419e8227064a0b741d0809902e6250aaadc70d0db23014339955499a729eca5b83a719a6368454e8cdb2953154ca9b8c1a99a71b6453d94b7074e129438694a90cea334caaa8a9299a719d438686d9074e556caaa8cd2aab719d438686d9074e) (q (ReplayFast.packedGroup 6 0x4b342c48281064e450c52d44cb8db6103411b85050b2e28e437091390d0219c438684a50996177ca5b886d259a0a048a18b67064e2ae41188588a96f08dc51c840d0b2e1b8489c867109961b6c25294fa9c7721b42c4d2e9107e0cfcad7860a89971b6c28285970dc244e433f86810ce21c342528ba9013e132c2b2852710e6108471d44cb894a3e3c68285611b0a13dc265440d846e24ec2068a4f081a28e411b85050b2e163437091390cfe1a0433881730e1a12942c485df0daa1a04338870d16b2027c4399519100a133430194b6aa331b54a948b53845e2b422c4c6d516a65462206ca39046e10342cb86e1227219fc340893b152a1b54ac385838ca628d2206ca39046e1b5428285970b1a1b8489c867f28ea1a04338817329f21c3425295610b0616242ef86d5094a53ec5b486e9081a2aea2c1c6e122721a0433886d50e1a21b443d94fb0b062eb2a7dc70d29f55586aad8baaaa3321cc38c88050f1e56c27c7c5970a0a149c998841100ba10fa51cc2370b2e3e3c51c4f0d9efa19fc786540d813e06b29dfcba5045a2cc28b0ca8910da4316352940ca14319fc786867f2b513e3e33f8f0d0cfe54625bac82f0c8128e65ba8673046e24ecad585050b2e163451c8f8f0db61c348508a3f046621b441f8dbb0842109c293856514d5428611b85050b2e24ec2c68f7316ea177c33995ab14723e3c25290a1174608cc04f90750842109c293856519f9428628285970b1a05ccad34b75846e24ecad585050b2e163451c8f8f0db61c345d4867716ea2a4a7c7c70d2a2642845ab8a4d16eb05cc7c74b6f96ea153c5c64ab18a9e353a553c22d165528e611b893b2b564efc2cb8f73154e1b5433a870d10da20fc43d92e90b2e141454a8b6f0a86149c55884210a9a36ec1198a3896df49ec1198a40954f56ac9df84a5046e1c3428285970b1a05cc33a916116de177c36a886d107e43142938421154e36ea862c6d510da20fc2b290c519592dbe36a8b6f2ab7223c04f878d100e56c28b0c6750daa08dc38684a510da223c42792e910f61e343f2955b22c21a14ab04ab18cea165c2828527084243cc6dd865304662ac2ad9c2331749558651d83ecaab714142cb858d02e606b40d583ed022a14a42a1927b055a2eaa9dfd3bf046e24ec52753d181be55829dfd5ab046e14142cb858d0712556c36a81730e1a1294436888f10f620fc3c681ad03562d4c08a9161259a14a42968fd505de150c21084d1220a36ec34593d1277d56c626681af2b5f108408a852c96a7027c5a955ad8d0256a2ad5c681046e56a62cb9518ab4f19d438686db111e1e340d581150a52150c6f084f72b4b159468855a38aca14a2ad0c1152661567e37a945cab3b165c282959b80be016c2964fa98cfe3ea21f4c6db1b4508de11b83e91a7d566636d8d372aca2e22ac8c67f0d29562636e8715065e1bcc36943e987d25624ac88f378cfe4e7c25b84eb1e6e3ea2acbc6c50c7d56561bf892cab2708b415a5591ab1208dc1f4939f096e037c27580372b1e0a5c8a18bed189a0c9c27586db2b1e19d43868b8910da4ba419d82332ad1563e3408f368e8b1d1437e558987d24e7c06f80cd09d61a54abdd0e10d3555de19783a2aae7223c41492731a39558e2818d1aaaaf19ec42743bf877e210aa90c5011a9713fc6a54aa7846608c4553542f8d021a527bad5210df539ae95d90f2846f0fa473587290d024e7c25b80df006e0a5c11b80dd040600d40fb8992846f39ac1f4939f096e19fc208841f09d619c496884a5046e533c7ba8d7d1b3256443878501085612642a194289eeb0fa473582370d0219fc25b841f273e13ac96894cf082212947ba94cb1eba56227bac6d92ae6361a11bc3e91cd619fc340958f07d239ac33887290d0219fc11b4d778bbe1c3436c90d716c1169e12f8642846f1294ab1939f01be037425b8035006e0a5c11b870d0712555c8a18d772aee3dd42d3957a9eeb1c344888ba49aef1b647ba8d9a846f0e240d28993046e50bcabd4237846e307267acd711ada35dc8348cf4ab2336646c78d9d20d2343a1c7c87910220e3a2fdc5fb253149e636c8d7d18362ec46d08d8f0e1e19ec119855324f155e63e69578ab1f2e9c6be8d991b42363c38785010aa6562aac6c6792b1710aca145589974a2df48348bacab0f2a54ab28a40ab0b19dc447558382e60a0496455818dca2a22abfc501285143d6193886f21e955f643c886188564b922d4c22f2525169e2a986730a021c3436c9161259a21b444482ef10f6204c97991050a3215ec77e811b0b4e16a4345817f26c221827bacd871eea31b2abcc6a50675555e9cf80df096e00dc14b80dd0cea1c3436c8097094a558cabc888925e655ec77e955702e60ea473392ecaaf7366c7ae8bb2aaf335d4abbcf5d1739558eab18b58aaeb15246ab55739aea140494f95718b4a357aaabc70d151a19d42a99556a9eb19e4427542f82421c3436c942f0cee21b444492e925e6247c8408c6d1aea53d4a6f542f8e1a1b645d58b9d174a19cca175565846654a2735c3e91cd53f0635a86b90c7139aeaa8939e93270674735839e87d33f0469f83e90d02264c7e0956514e952de3b48859057252dc334556d8db616eaab4c22d161d5596ab28fc107d21c3436d867f0ce2129469b956929f708cc04f887322c21da4a7d55698d02) (ReplayFast.packedGroup 6 0x33bc66f95d499d756f41cd4ce199c233ac67e4ce19a2634b42a78ce099fb33f42a38d54abab346c2a58ce6aba71ba43728c70aba3167c09681f31d6607125e9c54d17a5573e600854d17dd1dfe2cf85430efd2ffe387870d17fd57363748f3aab9716945fb55c989d21702ae3cc030b4a2fe2ae2cbfb25123022ae1c6d5224d57061ce839f012a56f2adfc093012a0e7aadec335066e00e2addc09301220712adcc2f11d054bf636d92fc9af71c3c3868d7aab6f169494f55b58956172262dc70f0e1a316a79fc8831e7d56c644492f3251156be20884b2ab2b1b7c38a83350be21b4aabfc6750cfa2ec2ab0c70f0b4a228aaadc54d0aae33c22e4c5a50b9249caaa8c6750cfa2ebaaa2c59f26cf0ea436f871526cd54962cf812d0aca14ba6b0d4df228605cc6158c93125a1bd46b0551b8cfa2e62a8ac325067553e633f8dfca9df0f1caca54cf845a0ceaa65c6132a4a186aa5bc63f0c7652ce277845aa5db036c0f392ec9ee70ec47b950778dd241daa45c219047d3dce379832f07523dcaa2ec70f1af94b3e116933aa4771ba454451db8e1e55fa8b0c84f218b1f941f650a1a9f606c283ac121147d41a62f686169ee70e6c61594b69e87450c1e391da9e030ab41a04cf589ee3d62676c411096d31963748c7298231b9c5444a3fa2c21a7c355906c8ebf4a4c43c86af28e110763528956835f08dc91d81af273e13aca17841d081a06bc25b8fa9174e30242528c110dae2ffc3878f00883b06bc9cf84eb285e1b6c0d784b70822107c9cf84eb25a210342528fa9174e10746c78da1299e532c67a870f0ebe356c6b0906919d9107620681af096e3ea45d38037273e037c14b84a5083a450c51f8d7d0db61c3c44492f324e6359a51fcba70db635b45d08d8318ca1c3c1198da2883b10340d784b71f5208dc51f8ba7096e104420e8023006e53bc2cf951b0a5a150c08a948b0e1e1a7c5cc92cf1ae13c0644492f324e62fd23bfc12d0a5d06be11b85971ee608dc0d7877f1497159c49dc38525551dfe11b86e10b2e06bc78685050b1a05cc49d840d1e021dfc5258c1120f21b5ca59477f8b2e14142c68173174e2a7436d8bb11b3208cc3bf8f4303551dfe08a8567266106be11b85970a0a16340b9893b081a1b84252877f227219c4340867f035e292c5aa951320f2556a0d7c93b153a165c282858d02e61b842cb91390cfe1a043388505094a1b6c5d88d99013e08cc0d781150a5a10842669075100a1a9c43941af8db606bc7a1c78b0f1e4ba438c86ab067d1dfe206877f18353c363408f7c9e0319fc786477f881a08dc8508f430d0236841d385970a0a16340cb94f912761b8438a80971b1e3c042a1854d2662149c02e84110966036406f80cd257a1dfc14982dd05b6517410c830b197e356c6b086e30c8a4ca2780ca9d02e6165c78081151faa03348a04f0183563c04862878a9e8710346d08237081a14142cb893b0b1a05cc8508ba71b1e3d0c2a1854d2662045453e81ab29f71b6c3c5878f25d21c64355833c9e8708dc206893b21422a745d385970a0a16340b98f43281a2ec2a7bc54d0aae33b27c7c67b07d110367c7939f081a1c9caa8440d9f1e08dc20684b7083a545271dc2331c753e3e11b85050b2e1034aa09515096613acac894f70ace3e3aa7bc56326624aac0b184a0a96f0e0c49645a785f21a5a206c5a7183a103425b8411083a08dcad5840d273e13aca5b958f074e12dc01a80dd01be169c2528993050253dc206939f09d652dcac780dd096e00d406f83a713261a04208841f2b5d52de206823729f652daa8cd2731ad153ee25b841d082256aaa5bc40d0b4e12dc7d48675094a366c36d8bb329f62a7a1f4c23307d1303e37a85f50da52ff607a8698947308cc1188ab88b4f103425b8411083a558411b8a392b564e7c06f84b7006e13acac7829722863cdc1d2841f006a0374968819d0b4e30545ac8c170c8a546251cc2372476103425b8411083a08dc51c8bfd2b56177c33983a7096e00d49cf80dd01be1b5425294b697fb103425b8411083a08dcad5840d2ac24e7c25b803514720e9c06e80df132619d434084b70822107c01a8037273e13ac38684a5181e55145fe4c0f85021b542528c0f0d0256be30c82bb0d3128e620684b70822107401a8037273e037c11b8297147256ae2cf94b49473037406680df1471190e615839a8b4f56a436286430b4e30ac182839eab534b241ce8301052d2ff636a888925e62ff4602927317e5558620682372ac212dc01b8411083a008ca7795a90b3e546c2968543022a19d438691618daa4582ad4d39f09d6563c25b803701be0a5c208841d006a03741d2819d25920c9427593030cea1c3429681150daa4bf2ad3c70d2b0f1b5478552cf84664b3aab0c40d046e558425b8411083a167c3868675291555869cf84eb285e28faa61c6e50dce358aa2ec71500660cd4a2e839b0dea0f72a5bc99305024aca79dc6d51e75522e36a886d25d2149c2968543022a522c544523b8b363dca51fc4b7006e4e7c06f8297006a03740668a3993261ca4a614589890e120423a923a8997209437f440d8e1a08dc37084a50a0a165c49d858d02e628e489c86710d0219fc20684cb2a262934aad8b568997103411b85050b2e28e437091390cfe1a04338893b0e1a129436d84cb147e2a4c11985df10da))) (q (ReplayFast.packedGroup 6 0x173410796091eba167cb004f5da8ba1b5cab795852c1e1b5c436888925e6177ca81960b2b96140494f85a50aee3d745ca560f9afa359c69f85a52c1b1514451560b9a3a3134281885f864e1bbc42f55039a9a317c69283270dde540ab04c5cd2c070ea40c895ff0d861b441ce83f50e09562e36b8bf91836562c60195c702f1562e5fc8c1b0ce641e4aff84fd0a0a2fb42a2958a8ffb1ff44215601a6361b0c6da556baad62d62947c22d061a4a3a2e6c4b1041e17346ba8d991abe305428185a50db64a7a2e6c20f0962580cac283a90b9a5802b03c2332c11173636b945d11124bccb038bb10b9a2e52b03c6d728ba21cc420888925e61c643e687b92c0e306c6b3823319264cec0b98c73065e4b245a182812c130c3415a560789563d749398d1d17f208cc99d8dbb18ae109c379870319e158163789310ac031b5cb005603841e561425886d728ba35f45ce8c0304661c6443987cd10824cec7998dbb18be349421386f30e0633e2488c4ab122158066618cc92b2a336aafec4210c1536d609685670a5119ae2ef866a99df08c4afe44b18b3206441d495ff0d861b44ad492c9004230ac6da84b119de4dfc1c1814d06f112c62cc81910962163aaffc59903220ea494b859119de5722735c70d1cd557f699d8fef28b157ee387870d173157de387870d1ae1189e1268626abdb13ac4a184b885b301cc16c55e98a3653ac87955e589ee22322ddc2330b75577e99d822d1669553e255842b20624bd440a817310b2553c96455b784665512acac5032b6d561633a8ba6aa531b5ca9455458e1a1b6495d8f32a3af0c1c3ae4f078c26132602f823e841f0ea426485990e2a53e41074d1f8e1a561239cc6e71e0d13262648d1f183513262648d1f180513268eb95450992347c1d48be30db2140439c51d79a3e55145f68d1f0db21404ae3929e996713a49cf4c09a6821fc22bed2f30af9132668f9545075213245ea8be317f610948eb8c09095632cc97a44c9abd6300c5ee8bed0aa21322a8cc6c5263932ce0b98cb2a5b315bc49d4d1f841e0ea438a8d1f0b3253e2943ce930c25347e10795450cfe347c378894f1f56401c2b7805f255e565411f4d1f8752083ca8c945d1a3e1b6caa293130cea223c96c882902e6572c6bc8d2518be35342f186ed250d572e64995e51a39571630a86132643017c990843caa33347c1d4945d0db655fc44792d9105205cc6be8c931acd536eae48590a99707649bfd2c926fe0e729b3c033006e143a6eec2270842186a659ccb30cfe532c30a805f1bb9347e1d48d1f2bb6363c38692d999661b6c33f95df0c2a0c9411385ba9a3f06446b681730db65514aed888f1052363c68f95e51add347e68f92890a06344a83bcbe9176e2f7c386907697c303342e0420f97c2083a959c70d1b412f862cc9366927313a42594935884a4b62107d545041e501caf58935180255145f08bff0bd22fba49ad545041e24d45f58c0b280e140460c95cb253d24d61079545280e24d4af58bed0aa624e436791db1af7108492d4939aa8a083ca0395eb17da2ffc4478817105257a249ad54517c657ac5ff85e917e11ce649a89392bd62ffc44788292b8a05cc33f95df29960cd419b8e92841f083c39c8d7e93df0c1c12f4869864e4bf239cc6db1af6554444788291b4236442559518841f083c39c47a984161cd43d493de8e73546c39c88690aa6546c36d945d13de1a8c78549efaa36154c36d945d10da4ba4a14842125661a943728d790bda27ba959d45d1511350e10a93e890d3551469247399ada551468f86db0bd2350a107c73910d2083a4f7d5f7067521a62a9870f0db621a44f7888f247620a463984ab24e6315a4f7c70f29b521a62a9957f065e140438786db111e476c40b88290842146408a886902e6324c9448d6690d30ea443445e98dce3d32107cd8f2bb64acc36d870f111e20a42809289011621b497488890f9e06941c495730a923a544f78c67064e1ba41ab833b25fa083c02385e8aae748ec63352b3865e1c3c36d95db111e20a46c78501075212ac944817325920a0495986af2ae5579e33f9006aae70ea4ad4802125fa0454af695de8bd71b6c387886d25d24cec0238327111e20a486b85eb0bd11ce639c95452bde1c3c36d8d3f095655ca39cd5451a5d17a6387929f10be4a240e685e902021ce25ddd3d71775132628095e7099157e628084ab0aa2132621284f70a2e13244028814abef089c30b54db8ce257cc37494daabe31ba4af855f58cfe186aa6ac4ab099213342e382a729aa15eaaf9c67d0cea2d92a6dc5010db60c9c37f88790f8a2044437833b2062176ca6d55f1a29a40c239cc17f26d61ce2af7c67d0cea2e12af4d5eb07521404af491db0a3205cc210811510d332cc43495a90c320084af6c7271b6957ae33a867d16a957a677e95e78956306a6dacdb5038957962809288abc7008401b843c9adb1c3c3868d6cabc3109468555df996621a430a53b78dbe17b49db545d8e1a5172aeecf3f0f9a0cec35586a51e15546e33a951aabb719d433e8ba096232c44325864d16015766355833aa13f109467f4ce5a13e0cea588cce50cae2c42aebc70f0e1a3482aeac6e90dca311a976c5f1047d34b611685ba99fb0c9c374835299671b3c2f895a8994f32cc2ab8ca699df033c9764ce181260094ae04cdf99c2) (q (ReplayFast.packedGroup 6 0x2444566c6730e1a1dfc46c832f1eb91dfe46c86d1159a167c7b688d90efe2b34ac58b5316aa0cbc192820f174e1b5c79f87cd067608ccafd8b6496ab167c19783250da2064494b859109d235ac08a8c6520d92d4eac58acd0b3e1dfc46c86d1096251645d792b31ee52b363bf8911159a2d3e2a98d3e959b2364197877f159a2e4c5d8945d0cf60fa46394acd91b21dfc5f48911065e2d5433d820f159a55f48424b4d8a062ab2412c5df0ce61c34412477f9736167c5c98b670bbe19cc38688d9065e0c9436886d70efe2d4c4128b5f0a8615342ab93d6904b1b5c71d477f97262d9c46c832f0efe2d3c5a6854d10491dfe5cd8b9316ce236419784b1220a1dfc6274b9b97362e4c5b3867311b20cbc1928b5317762dfc5af4bbb8ce61c342ddc6d70b752e6e5b386730e1a236419786d709622eeca7790769727560c46c4b8b91b21b4460c4b6789622e2c2ef86730e1a236419786d71b962d9c5c986ef2b0654bc5cd4dcb97162364368891118330c941198c189ad7167c7ea4c198b3e0cec3e488411b761084a5a4b8b91b21b442588c192bfe300246cc8d91716363a630c70d2b61107620e860697172e2c63088d90752540a5ffc5f324e12e2e46c8b8b1b1d2fd6339870d0dae08cc43692e9107e372a5c5c8d917162444339870d0dae34bc5d2886d25d220fc84045a98b522b1a5c5c8d9181927de3298b3091b327dc46c8bff0a9a359a4fbc67311b22ffc2ab854d0a862fd45c5870f0dae27dc2cf8d6b27af167c38783a916e6549409695d10a5205cc27e95b09ad719cc2a186d7046621b4974883f068236ec08a8d6a97ff4f5c5fa8b8b11b2083c5ff4b65a4762d92608c67b1ee52ffe3878bff17222e9c6084bff8dae19ec5ff53d797ea2e2c46c86730e1e4f5c3399278a7af30445ca4b5f8e1e304491d8b5ea4f31b5c5ff45a98bbe19cc2d44bf591b249e42a68b4d17ea49e45c593d70eff177c339870f0dae1dfc2108d1f10da201c414883f29aa182a9ebc8d924f212c45dd527998362e2c33986d72ac22fe2412cb4d168e1694412927ea26f20e42e54c4f8dae313caca8bb8989f19cc38786d727ad2eee2a6908717bd2dfe2a6855316fd2e2e4fb8c612a362e2c46c945d1a9a15346084b8b93ee3184601495792ae36ea5a9cb53177657ec5c5854d15112eee5dd854d2a3e313c38683e8a20b573c5dd4f738dae08cc4368d61907e4ba41a0833b022a1abcafe852c91b312c46b08c1d0e1e2444a2c88d902e612c438794590dae22249798c931ad135ae210852e91b3167c36b83a925922ecc14087190f723d1c04c88d8983312c436b8c192b2a2fda6b0c911096235fc630c5052bfd1ce62a6873896a71b9c3748c4e93ef244436a820f13ee35ac2a9927918c251747b983c716a635f4427888910f24bcc882837f1ac12d4e2a98b53226e55ac4f34b538aa61b54aa1956516a6279aaa1c6530752553c5944f73a8ba3dcc5d88c7307d2306a7b9d45d0aa61b542ef8f732a865594ae68bc2aa875174ab74f73973a1404adb4c61841e49e44888d6b0aa627dc36a819129be31845d88c731ee6306a630d5ff09fa0644a6f820f24f224442a9870d0bbe5664adb8c612a8556de36a8b5921ea2da2630c6d52aca08bc85a8c60ab330644a6f820f24f22444ab7c6532a872b4457283e9157549e63398ba69ad724441078d3f17da550cacc45a98ca616a24fbc9110daa12c41d489f728ba35ac2a992790ce61c6443987cd1082553c5ce9081180553be36a867310e6210438c87cd109e21e4842923b21022da289bc653157535ae36a8b891a7e2fb4aa1956493ef244436a820f1ad6154c4fb8bb1174e2ffc60d49f7922235ac2a983a903224b2414086d50e1a19cc89b84a513ee168c4514d6b875206441ce83b1197634fc6b5870d0daa2252488c4b1041e24446cd5275985653ba488c1f509622ecc2588da1096249d4ab789111afd55be25895832ade2ecaac1c6d12bfd55be25892b30dae516438c87b903220ea496482812ade306466c9607168155be258945924ea56dc60e54598cf619cc5d7527589623502840c6d70cf608cc84092752bb92eee33d86d717762ffe11995dc97772ffc5dd52918ca62b5a4f3c9e70e0143d637490f49ee708cc193833b0f9a3cfa7aec6d727ae2ef21c7c4ff071d372e6dd8515068135ae33d86731709332e3868da298c31bec4f3d29128b1206e40d887693cb1bbc6ab45eba24a146a2e6d4eb1e6512c610785cd0962360c5cf870d0cee17acab78c61180a1b6c193886d25d2533c59545eb8b9a083c2588d83173e19dc3868ccb0bd6301436d8b2b061a3dcc95145eb896217341078b9f1b0619dc4f389e5034a0e246308dcb1ad630146a7870d064e4bf428186ef0bd5372e25885cd041e31846e58d270b3e3d726e5c4b10b9a083c5cf8d830cee1c3436c886d25d23014553933a896317342588d8e92231c344884643865e190c49644b1896217341d48dcb065e540e339870d0dae35bc6ab8503111212ac97995029b9717342588d6f1b962e92a81c5812b0644da6e5c5df0e1a1b5c6338d57181a08cc19385030dde372c99d4351812e0d42258d60309613d762828db4921308ccab545cd8b9a55bc1078f5d2c1251746af8d751b322eac60a8c6d0a06169433b86db064e24246ca86f12c1a4c6c69b4f5dab16) (ReplayFast.packedGroup 6 0x39fcab74f0b9e161b548c28ad117ba449e32b9126a30b1b54ac0962a9e171b545d686e51e15459638a83a9079531ee09689d696fb0a841f2418b83ea31ec0c58fab2c22589c107867f200e089cab98b7d251e2eca5bed62f2afe2df436a95d12bba21e48c2418b98f6584433f818b041e58bcabf92ed22ca2eca976d57f041e58bc5be962d0a0a14b4309861b02624bb25bec6d52c4a449a0c5c20f2c5e07d463d961108422df4abf818b22cb2d1460e8ca50db645920c5d57f2c5a1414b13818aac5f1c443868ca2ac5b1b54a2e8f0b0dca305cb15cb3f045a57729dfcb45183a329436d822d0cfa1c448454b9599364efc6064b7d976658945d28bad16fa1c0443f87fb172958a6387871119292e5661a8b94aae714140c5d5730b2207840c58f070b81589ead784eb27a1564e0498095259131ee63d92b3041e07d4a0395510e321ee466e8c1d17662d14ab2830d2b25474e33f861491f3474c47c9162ac1b50dc34d534b812e58327b9c1e707391c7e38f80a30fbe4d2c7b956259576195c5be4c7b98f64da2b11c15f03894efe9df8da6ac430314068832298f70c2c36a8c7b2afe0fb43f58f3eac3f195c3258b3e98f707d4b0b820f18f535ae0c78d6aac3b0bdc14c561b8b82163ab0ccfa909653c1e06f8f06ac2f19fc7d59321200d07ce02981f2ac2358449b4561580be184ab09c65716514d3e06d934eac2307d42cf867f2c221a54b0793211f55584633f900703ea5644b07d4371ce13c1e0668322842f1b3c10b8f069deb00cc77a560d882200e2a31cd4128c63642b05c0ff027553be18e82dea8c7368468894ef1afd4f1e180829c9e7b4f1c3cd488b8f8a20444458da728c63cf45f6488b991632544458c80ac133c4405154b5a4fa52d23e3c7c7067547a680991e904de46c2b03c6cd0b21501e36d9406ac070c1413053fd86121a42771c1011cda4ff477155cf86fa0e1aab2d5651765502e29d940aa34732941d98c74a20b580c02b95cf23463eac33f939b01ea1a62462d1051189427e6b78d2f213e40c2ae7d1a30cfe573c30d5603a34657d2b00c5990a1a063c7ae95ff927216427aec5991eba1634259818f2579352e1f48d4b1a4557f636294612b7957e658384f7165d5746a2e9599853e55fc42751a38cfe468cacc55cf85961a7294dcd1117ba343c64086d506520cec386929aab9b1bd4a78d4690da5068e63a8da11afe12ac0d1527f87ae53c493f95b797ba520461f527fab6e49fc9408ae4ab6f220441c951aab6319d469f55999d6603d434e5595807e01e2ac5c67d0571560e685864d161155f65728af707662bfaa31cbed2062300a97fc22d25fd3fee7fd8fd128c6456a947d56519ba30745a28d7f0db64a3aab9c5051eb909f6116827caadf08b46d3556ba0622ca234cd4370d3155966d082831949558e83c884eaa9f11c4245900caa931b54ae98f0aa8d30cc4a34554380e2035c6e543d987b22ecaa6acba5173a16945ca4ffba9aa3fea0c5c5b90a0a062aa34c3330071468ea3482cb26d1401680291a304f63fa2a97cb23168a1ce4594500584e209cc80250e3860e09820c5c5b90b3216440c585c109e21a6a187c2f3061d38ee03490e298f731ec71d8cdcaa3f19345a154f198ce53c40d1551b89ee173aa84d1b122fe09ac8094c7b99ba31ec66d86d50e225522a81c675194553c66c784ab1add51a602c9468a9df19d4afc54d584ea09a47ef5469875e19fc36f86150d8e17bca3449df93e2277c2d289d0a7af26c42a289d0a3d740548f5826f23694c5e2cf927d007204ac294527ba156486425f921ca4e349c45a28d110c9e367a938cb1124e240c4594864d1af149c640c88170f9a220493d9185981a2f749408ad0a2fb07140f487d0a20b32b42128cba9e7b10945ee4cab9916369c5f64a49a02629248554ca98da20dd2653c6db1e7915466538cab197215446664ca7994e15542a98ca8918b337466b8cad1976332446293169ff7467ca318ffa9d9f01ac76750858a922b0a840c6231db541de2cf816d0a5107ce0f98084a0db07cca784fd583b20f6a60ccc19233e09cc7fd4f7382c207122a3cb07162a151c5904f6da43642b425f921e9ebb16642c54f4d8892484271dc6e519ad372e03780d507b60dca6bbc6e7164535ae286858c989f1b946b14c1984e209ec7ef4be98daa3d321e5c59d0e5906261d781890376038417e82da87930f241e54bbb803600ac03680730886126a5d7c4ed09410f661ec8b7c974f343c2a78d66973706442c84b9382ba126a5c5c0cb01920f725b3c6c31ed12d968b191850cca45f25afc5df0cd10d462758350963313fc58c4b558e1a34fa5a9c50109fe32f2566c56d129d24462458dbc91b307dc10748258de618f22bec57d111112c6378863c87d31404ab1420f87d2083c6c3820f07d236641f4820f104a12c438683e9041e1dfc6af48258cee2eaa3bfc6d52a1116a62a68bf28963083c1f484b11b350fa63bf8d8f11b21b441f4859f1eda24442d483e90b3e177c386877f11b20cbc19286d10dae2e4c4128b61172e43d42818b8c92232b342d4c4b10efe302c5d18b8b07d316a45a989110efe23641978b930ce60fa45c08b61172e1ba42808d7687d319cc3868bf507d2310a2d4c9110efe23641978b51177a1ba42d44b5392221dfc46c832f16a619cc386957296a7)))) (q (q (ReplayFast.packedGroup 6 0x4c869908a1a8937108424d535f88da4912990d2d92a19440688088eca5db165c965d4750b15470603980710a7614cc50488ed049a4702950c43324b54a6e2a984caa51f01cc03891ab0a7646ca8c9c56523251cf638883290e793ade02094131d6d49fe19683b306a549c643c8811200519ae140866aa3d31bd40c586cf06f9464e2199164a30f19fc8c2c433212545c6181941928a545a631a90e296bf19cc5af4b9b8b322e6a6dac59f1b6919ae339866aa1e719cc8794e5b83ce396a6b5c5991ad527b634189eca2cb165c9be51298db6544a44fc6f30706227a86bc6db21ad40ce03490328b5f019c2d7488585ea221239dc0670e75431623f804300f13c0678082b18e2e0ac4a0d90c49e03213c43687e525d23c041f651058dae555a860c6d9259541de09093d49e17017421e4ee38ac2523273fc2fb2a45380617e93f09a8f500c34a41ed8bb207b495a4ce19ace363c2d28d7c98f705141bc49958d1e1a6a4a9c6c30d8a044a491c3a90126025406780d11cce3382078c0f12735222e2f784310c251d6e073875a8e3f44a4860918722d246440e68ee28aa31b3c360837687b34d843a641f38c661b4a0c7c5010a35062e37a863e8313062463d8fab0862062c1d791050cfe1b7c700818e838b1c7c16d418f83ea062c1d7818918f63eac21c867f200e08ec46d83d9111610c42f686df03e615e40c7954303471bd493e94f0831f31ec7d581890b3e062c1d79105025a07cc0e281f5087219fc803823b11b60f6411393b302e2150c0c78923132a059ca408952831f06242cf818b075e441409681c511b619fc63d900704763eac21c84310072063c0d1868d0d1e41b20d1c18918f63eac2cf818b075e441409681f303ea10e433f90070476236c1ec81c5276605c42a1888b07ae089c218869b27ca154493f81a287b30e1c09686f507b241da63dd50d031644141d7888b18f6351c11d818911b608f42cf94b49c030f2c389935f1bd312dc0514c7b911606242cf818b075e07d48828c7b1bd2009c06a95432c4604b43e8850520ed37a60fa818b075e062446d867f220a167c21889ed0872222c93e80390256071408590771bd2037c18c82db069e1a6a6f4d50504c20dca63dc1f503120e1c0f985790b3e1b7c33f92a1031527b62f8823b0c29222e0c4859f1e15088e111829c8e3f1a3c14e45518cfe401c40083af0dbe025c4f6867f200e08ec11e83af070e588c37a9461007251a40f481111c1a38049db41898aa217b433f90731f56062c803823d087a103c0158031255e4b5c11d83af03ea441436f8189111607dc8c282db100227b463d8cdf0e3d06262a885ed0cfe3eac0c59007047a10f420792af0476089c1d791050dbe16740c48e7f100215c4432929a98f70e1c37a959f06b218fa0c4c02b00624ee434e83af063e0aec9f2863f0c821b14346818919c529263118b048aa3062c1d791050cfe31ec16d82df042a45c48c9818b220a19fc1d78c7b05b6508c2a8829f0dbe45942b88cdf14920644a314c7b83160ebc8828c7b232647a40fb880103160ebc33f8de8a3d319fc36f8f7d1a8d31ee2a8899503160ebc33f86df25ae31ec11e823b10024d2c3da872d0aa2062c1d7867f0dbe31ec400899504764b5c11e934b0f6a0f2c2cc946298f7062c1d791050cfe1b7c8c98f7d18f5468e8d18cdca32716742cc855128c537a636f857119be37a2524c1a5038a588c0ae91e9149115460fb8550a30b0a5414e83030d35427e9cf80a28aa344140c583af0aa2427c63d823b0cfe1b7c2b88cdf22e20b6c4008de8a2e30a5473f509f8aa23c2e0c5888b8cfe54aa2a8c18b075e0a7c882867f034a16742a8888b0ae2337c8558c7b047639fc4009013149221ac32b922298f719fc16e82df18f61852627c5f123a5222e2a8859d0b3244144458c4f0ae2337c855921909864822627ccb3046d2c4601c818d2b81222e0c585510b3a0a7c882867f034a222c2f7840f0ae2337c855920f0c2a1a749118801202611e4435488b8b3a337c33f818b220a0ebc21e823d05ba508c02985510b3a0a7c0d28571202645fc524826b236115462ce859903160ebc8828551189e351c1138cdf111621e437f87010dca49c4af08b109cff0b6c8b8829c9a8f19fc16e82df0c3231ee18c85f10539313e0c581f5070e15441d7867f0c361a7419781b719c52e560c688c5824e19822a8c59d0b32062c1d791050cfe10842a88cdf172a00dc5b38227111649c4a6c45518aa210840fa83870b3a16640c583af220a19fc36f832f118a10f411e805319be0b7416f9423061615c462786ff10f231ec408909e989f52246274c7b90f2220c40887eb07ca0ec41ce81732a5e31ec588864d0a2e40c427f8d4698f7464c822826b239923161c3832f0e3a0ebc20a835f036e0e722a8c1f50b3a16642a888c4972b0ebc33f843d004208f45b3c2dd05be0c6414e43d9a8c249f20c5c3d91f562e54218867f200e017c2f6818b2c2208fc109854316ce52da5cad61707b307dc1ec42b585060ad21ecc20f03160f649df955b166233fc6c58b950cae1b94a12418b8cfe3c2c8038fab03164c8463d81f51e1617b47d5867f200e4c84218805f047e084c36f818b296e1b8c8b2945d2afe561c73f4f0b83ea1b7c33f818b22ca55fcb178f0b1cff33745d98b45183a3294ab2830d045a) (q (ReplayFast.packedGroup 6 0x51d636f86e1161634541188bde9a4f1b7c3708d27161a08c45f14ea79d4e2462a0dc67b283551ce0e7960aa8d703b486249c38dba270aa31c6dd0dc2339c5ed812114d539ae3398e6a93872fdc36e86e11a36048453f48978dbe1b8444b49c18e421a5427784a0933b1c8c39092b691af380434a41ed8a861c8c36e8721133a270446a8ac31642235c0908553145607b458d49c18dba27046b441ed840207b24e0c5430e461b7c39085530ca6353c4e189c1256f4adc34e499d8dba1b844ce8d1a945b04845164a29957e04845144d138d1e1a5a4cec6df0dc234543298b0a92571b8453c8bf10242344a454c6e1133a22a4090892aa8c31bd41be47a399f654446c6439386520a0c1c946278dda189a3afc75f295a1a5a13ec7a304f9515e1d9927707ca0a04a9c54538e1a177c86b543d8dc20ebc74f541b84661072972d2e527cd380e0108e02a34b0d9412f5175846210728afc6830c2938062788e009ee707847b94feba8d2567a0e0c6df03821a0c7594fd9a2be3fac7ec515fa2be09bc1359174a2bf457c13a91a4a833110c2ae843ea24307240e69120a82700dc017802900420ea46754311a42209d418852dd8dc21c4c2cb872c96d71b9c2d292dc93a3167c4e840f1809a03c25a4cb6b169208c45525403ac12104405153f38aa657c29ebc50328ad4ee62cf852ca6fb47d431191a699531b0c654535584260dac9e54f0589c63c1299bc303053949fe376824d24fd4c86990827704da467a990d16d04e2456a933c4271375493e36c884ea393157c97751c7a37e471c926862524cd46fe92791bf0c3e4722927c6230c42493a98dcb37159e08cc55c5319845a08bc6094b47968e2efc1168b62968f08c41178b46a5db0144a4548f591ea0382908c04124214b2e13d807ea55b010403c40a1807a028209dc10302754a6e0818180a4c313a49d052558ae60672188d4270621484613a8076a39700f403c4391865a0e42123c05f007210c412351c1811a0b8c1509336a2a70b8c18b511f80a2091411f91018d06184a87ac21b05fe097a85cc4e7082e118a008c011002e0f0a821c41112713ade69f85611b1d388e033806906ad1d96340876493e30d5c4f880671c451d7e18382648b6f16dc2ec441d8ebe1a8420e475f8ebe1bf26f2c5a50b951d1e3a3947c9b971b6c87a424780be091a3dec7bd2675286e02f94b71413096c11f49418b3625024ffc6cd0b1a164420f893893e30d4c1ab81cf027522e638988b893bf20643f5944707d920b62d8818126c220b24e8d27d0a4d26c602f934a934b1a0489c499980de57040858038931315dc896497983aa066a4b1c1d926a90c56032831487b306041ec807892931384a1e491989b61024225476d807e1db21f8c3f10e5923b60e88de4918f165ca3548b98b3237f23fad3d50dc744949c6416784d63ada005c00b1291018e21986832125002e00580630dc627440b685430fea51f443c881102ce4ee44cc47f58fea258ca3e88790f8a1b9c038806d13124cec11393f306163fec47647f581ae01c403787f51b951b8e3718a1a8feb0cbc1bc46e380c615bca86449b89c6114407f81cf01b31fd495f813a80c7018c00580d902ce26644e889f100e601b42a6947d10f2220440888390b96277c998849b1361018e0af806281b34bbc50d40639172274400589f100c6153450d931b025a4ab2031c9d101b203542e086e300c522e64e88949022a002c4f8802700364f5c4d88133271a206440b88110f9a220441a88b90dc6172a45cc9d101b203542e080d727aa25e41d4947d1436231c98c838313be0f7494b81910da20e72031c07300de443c91085352421002e36188b900c636d44f893d70015018e03192ac917327c4005937d1435132e2a18f691349002e00584cb118e286a265c9d10996002c50d46e380e601bc907853b2219132e37986f112c6059c4cc856f099514de911920f0c4646c2265ca0900e201bc8e091008017132c00589de8937126c801400b9292132c4f885370b2e1b8c37f88790f8a002c53d89b08017168c00545378a6e132a005c8b9001623b229bc6c30b464b2a005c6b50d864a5c2cc89791b4e55bc118891913fe0ebc341800a899727c437184ca849f0ea41ce4063a8064bb429b89f126421b8c94d80d901aa170436180c700e601c4037806d00c600ac013801b2a1a11942b291cb223e410c92a8f6909724d0c0ce92612172454c047840909b600f407281c900f21d2c3f7936f0f3e11341278daaa8074c849be89f09ed3167c7b4537d8a9a2742976d37d01b203542e092eca6fb14dc4f893210dc64a6e94d89b09f7f05dc6494a3f8242247a2ffc59f025a568a2f4c329072114de4e88fbf0a6e27c4990854d13be252436a86e30d821b0c0b3947d133221e43e28811147e25e438883291b4e4f544378227022a4df445c8599280626c480185e9084217fc338861913fd500e296843313fe19e43bf4a3fa64227c42a6947d10f220440b3899913be168c4a486b50d864a5c45c937d271a28fc4d88671277f165c89c537d822a04849be89b09f7f25244f893210dc627442a6947d10ee1f3c9df837f12c623b4193835728e601bc036826b04da3efa9dfc9d1264227c42a6947d10f220440b38999129201bc88693b98aca27c44d8938d024207d445c537d8aca4cc2976c6c325d9) (ReplayFast.packedGroup 6 0xbc1338961130e25dc50383b326f9027604e80e701a2033c062801d010a0f74081d2d9143d039e073809d01a2033c04a809307ba480c1fd86c5263a281a073c09d01a200bc12f80d1019e02540498c312405027606c80970122021c04a809313ba16f44b2889912c228444c38917123a51244bb88cf07663f0c7f88f9b20363ff47d98285050e039c26d84090392040c0618ef109564dac04e8180923b034404a8093073e27f4394891c922f0364508870d130e25840688095005e024c50382671b82375c4bb83a3073e35744a386cf0e52245c30a8677044e368a6ebc8cf0766188c7f04dc19bae188c6e0496581b2034c06889650d2219fc34b43fb81a2034c348802f04ce0fec816496581a219fc4b248cf812a024c7fa88cf1f8d0fee31183fa92cb17b4378863f123b24dc80345bd943e3e4c78b80c5012202544b283b31f2a247434182d505b625341138347075e4c1445e85bd114e05dc4f14f958766285c04a828323aa0c344784f1792fa0254049839f1aba1ca478b4f9393ba263278bc0c5003a00bc042856f047e4d4a4eec091012a232c04d868307560b6a06cc0d913ba287a618c6c5294527f6320809501260e8c618959693bb031400e80850ade05a495548a7812e024c36188a70b2a16424e6c28322c5265e870869481b303645068a030c9223c24aecfcf1f991e6606880d30d210fee06880d30d220fea2bac38d12f90fee068802f04ce025c7f2809507f63fb430f8a0486bb1b1406880cf012a024c9018a1728920344017826701a60254348835d07f6188c50643fb9fb619947f6435d81a200bc133809720363ee47f291bf0696257206cc0d1019e025404980d906ba1b1437a920286bb15d4470835d01b20fec06880cf012a024c3cc86cf24064c4404b89dd1422273429d84ab20711e6606c80d1005e18fc8d2863f0f3203622bac0d9012e024c2ba85930d861b34368863f0f331e643828a1e8aeb03644388097012616542c886c30d9a1b4431f879922ea1c144fe88eb0caa265a1aec0d3019e025c0488031003a0d742ba8f931f722384a2685c109863ed48ba84408aeb036406980cf012e00b4049814b0b82170c1b585952c0e062a1aec57501b2033c0168f170296025c1ae900e9e2f036478b80cf005a12ac0a586f506ba1c145084f17819e00b40a5809701261bd41ae836b03161b342c9870513b915d604b8fb901223e4c25f8fba81b318741fd80970122021c04a8093143e5814a2480d91f2a3b8478b8f931f623ef47dc82ed09c210247dd806b01d215d27cad6052892036406980cf11c251347ce8f950b82025404b8ff701223e64018801d096211042618ff29f2b2384a268097012200c400e8093071a3e547e48871096211042618fc49f3b238406980cf0b82513404b8031003a025404984b10b2a11042c886d1136e0e8c4b34f17ac0a22cca2480d90c3a024404a80931e2e3e7c7e58ff9071a3e743f89361279e069c0af8fac9f3b025c81c840909b600c400e844d08ca11ac21f90289e2f14ec4ea40d98c3a025c049901b1f863c5c7d980d9203d3c5e04b901b01223e6c3788031003a21c425891c90882130c80b487181a6033c2e040d98392040c29d80d910e136b645b88cb812a024c4654d5d812a024c1d3839e91970e941cf453d90e214f478943fb91960fec50f48e181a6033c2e148cf871a40623ccc0d1019e0254049835b24050fee378870507061bc430e80d1012a00bc049825f0c7e1b3c3cc8dad07f51e66068802f04be3f8c00e8d5d012a3fd413688cf0f324dca467c0951fea08340498fc701223e7406880cf054e527443a83892925232e7e99303206e2384324864701a2033c016802f04c2233c7f183830296232c7db834b20324b641ee48e181a200740178f1711c14c0e4fe864911d545d6018801d0942506424e50378e0a034c068802f0de61a44133902da06e18847f14fd391ca034400e802f1e2f09847f1826d1abb09147e94d1b812a3fd404b902d206e199450894d314090ce601b8035067134563408dfc90bf19d438686db0a0612ac42f88570cd133be3398cee99cb194c8ba4cc1874e33041498cea998300e40cc95c0973f1a0c21c949693970b744e0c0f526850cae1958117067924ae98185d8915710ac87947e79bd63dfc2398f62899705541bb41ed899607b43f38f34899722ac36e86bb1152132c4e547e79e2e0ffc18588ab03da1b743708b9f1256346ca3a8caf07da1f943f387c510f63392495c8ab173e3c5c1ff830b03da1b7c36e85151256154c6ae8cc1164208c41f687e5107a1abea3886af0c1124ae4558f1701f605a468a94f10a8624ac4df81e9138254e25cfc6dd0dc22e7c5ef4f45a84e0c5a78bc1692a0a53c40f686dd1bd639ec78b803f01fe03ac7a24d15915634527a2c0790e964dbca39813d1e8a0d0c1fa8386aa731ad435e86dd1d2e0ffc77795ceaa0b22ac36e86e12a0954be777863aaa5703fc09e550588ca337a68ac6dd0dc2337a4e1cd3504622c52455d5050a8607dc45489c3024222ac4ce49c3aa0a07dc4e181ed0dbe1b8468a55238dd2509499d5513870e3cd2a82c54303ee22a4497899ca9e307b40a98f34973f421c5f84b51958e30141178b50954f56cc5538b9ea9b308c451954b58462522e33c841ca9131abc19d4d159a2a51d420e86731a31))) (q (ReplayFast.packedGroup 6 0x1aeca30837903be058c08941658d020c7418c831f00961a54013802d00661ad435e826102ca24bc0a2837d06f239ec731816302de3e2c72a8f850a6607b20b2c165063200cc130831d00961ad435e868112ba2584152814502de0de2152c681063e007c025895d0549258636e83871e42188c76b495d8d2a00d44ad41658d021a5401a816512b713bc231416580961b7c7aa816512b605bc7574165863e012c340895b003e021436f849702de05640b2893f1e3a3cc47348f210c0614ec6ac495b863e007c02582a5810a1b7c37082a509311e463c886210c463d9a3c8ceed0c3e3b72025cddf0dc21b7c152831d12b605146db806706861b7c7aa8dbd01fa009c01680330d020a7c6e9804b1bd61a543018e011bce074409c87730f22131c6d782bf1b8e02341058733047210141368dd922d2370a4adc6dd070e37324a6c1430225251e2a48c0a927f009c01686bd0d764ad40f281e1022524f65148b00922f508ca0e82dc921b245c48684650dbe1b8421d8f50926710ec7ab4917922e120c2428f8502da245c2428f34922f243448b8dde925f1b74a894929806e008c8384917921a119418f808500a63d444868f7f09023de40b78f28921b243423e847b08fe3e146f5890f82de3cd244bc059112d243623286df0dc210ec7ab848b090e374c7a9816f1e39241636f86e1087523d67078f4b2a8212fc7a748f1802a112a473c8e7230646d4135901491cf239c139826d1fa1239e8ad82791fbd23961d081df073522b660c91ea842f085c12043fb9fb222b41fd895c917b313464583b3197522de6488c570766330a456cfd904ee09e41368fdc914f19f415b47598db63d62334c3230d3918f6239846720550c8e07c81bf80a60212081c47d24a1039e2b685b8804b00bc00e80c501a2009437c88a70cfe19a408181bf053e0c8c45e863d11ca09844b780e7047e0e1c990463d837e229c14f801d005e1d620dfc8f1004a229c3348103037e195c45e88b70c7a239c4b9463d91ce259c4b78fab084210cc33a863d1159239e06880cf01b20f746ae48b7803a00bc11f88b6917b22f433a8a16917b06fc0128669114e1c3c36a8a0d2bce089c845894c8b7b19d463041039daa229c33f810301360dfc334801d012a00bc11f95e7116e2394502893f12de08b44e64103803a00bc08185bc8cd3009432688e7037e12ac33a85e3005e034430e82610e1e1b5406980970062222442a86690d0a118c8e348ada3b626d2453c02511e2194c501463d92d215244b5458f8dce2fa20dfc58f022a009445381f7037e04b431e8933286252a44d148a78b1e045406780c5005a00740999433289a24cc4538ed50d0208142cd8f7d11a625b4194890d25f9229e45689051226229604f90a08b1f278c012944d0b1e2294453890f12262534a2688bd20ea26d2453c58f122e1ca40fa88a501a24bc434e48a5819e031476a8205075e245a2c7c713004a034c04b8093040607dc2ca858f0b22175435d88a50ce2244c34e872d1a8e0b24af386790cea27e2452c093012e164427e944d114e24744528929127a24bc21585492851229600e944d0062110c47a897f130a2604452842b0a92048486e491d8e1a285a47ad44d0daa213c43687e525d20f9c1d888f512fa22f483b89b4914f4da41858a17131a1c3445349178122024c9e4490f921e15242a989be921f26842a689a6921b19d44ed48f5812e0254049839f07461cac368859091d7048497e48e189564b32467c43327023a1a465c59b0aba4b0a460c96d095625ca45bc0251182194c326890d2bce243a453c6d522c1226604880951cc91ef62ae948c8eb308fcaf34025804a287a31ec0d3019e025c049961a804b009406980310c7a118a39fc2ed0e7518f60698031004a116c2e8c6f1260916f61d295928aeb1b143678638899f027c26742858ad6128204ec4790eb1009604e8a1f262623c401280cf01a6031406888f50b7a007401783dd050a3574191823f07f50a16067802501a6025c0178093050a23842ba8a0d2506253c2c885d10b8115d630e86490c9e238445380d301a2033c2e086910c7a56444c84285804a025c01780930aea164c2c792830e4e0a122bac5bd004a033c06980c501a223d413987bd07ba025c04a80930aea44ac8cc91970aee25b44c183b312b515d62de8025019e034c06280d111ea09cc3de944901260f747708065012e02440438575226644c483790ef225e137423c80e50a760bb439f89188aeb51242de80d1019e0f74139802501a6031447a80970aea46ec87f91b90aee14ec4dc47bd81a2033c1ee80950126466c8de8575226916f688b88b7019e034488b80950126232ca8c920287f709cc13d827922b1027604e9313143d0d76197959281cf034c04a80932aee4ff434b40d9812a024c19783a0813b036404e80d301a2033c01280c511ea517c3788a1e813b027406c80e701a2031400e8095005e024c191867f1b5a22dc1f792c9020708fc367861481cf036404e8103012a024c07388b71aba0e841f983fb0d8a1c1450340e781b21a0c04e810301a60344073835306ba1a441fd8d1a86a74bbc143c16d0e09040e0818683050b034c6a340e7812202544b08a0711d60e1c4a386ed049a039c1938d5d074e0ec416e8353044e1ef2081c0d1018a007404281030645039e06880cf07aa) (q (ReplayFast.packedGroup 6 0xc6418e829f1de6082c71f8237034a06d40f48e8b0202399c78c88750cc639b211bc01b012200ac020831f06320c7411b81550d6e075c79684d10882081211bc6e10096006c0de82bf1de60244015831f063a08da35dc021268508de71f8e6900ea05c4105808d00ca0a7c794895d046e08148a081c703b607647458f311e32135c17693bb10e908de03285d51e62135c35d874b046d1aee79881d101fe02349b7879f2c161dbc17682eb05de4a3c7908f191e7213bc74b41bd837a258211bc6df0dc24ab4862846508763c7200dc02b0082089c0258725063e0c7434082dd121a006c07680790e964dbc11b8e0902da057c6f88e1d03da058c0fb86dd070e0d0c0a987611bee36ac6fd423780362434025829f10d6131c25f88f5063a0c7c486829f10d6006c01584c70d021c9411382dd009624140af890d053e21ac0d2801b097e131c02587230dc21aec72382371c9924160d281a7012a1b7c370816d0ec23a4474e843b03da058c5dd899c8ec30254a0281d522821d840ce48f5834a1c8c37086bb1e3a3c9411bc411046d006e48686810e4a00ac11382dd00960c7c18e829f11ea05840af814d1252006c0d2886b1c31006e37081330036017448249298d6a1af41bb90f51cd2382478c8ed701ca0d2cadc49058e4607649e682051c321764274896a91eb393c48686810e4a00ac11382dd00960c7c18e829f012a386443581a5034e3a64a0281d5033a450479487618e461ad435e86dd070e05b40a9837d0b6e3bba2d6d3630e9650aa015c02b127e16b423f88f48b5b24fc0158905057624a449e86df0dc2259c07680651c1e12ec8628e150e961d5440689690fde38140468e290ec2550426c82ef1c42384427d879f080a16b4225496989d612ca49ec93f0056241415d892900961c8c37086bb053e25a425f84c7127a3d3a49fc02b120a0aec49486df0dc2259c486802b1c3200ac48282bb1252012c14f893f12d73dac2618f50927f1c8c37086bb127b08dc0d2886a846f12cc49c84b701ba08dc0cd858c920b3b040158dff007a2434072831d00f21d54406829f10d6069436f86e1063e12fc2638ebd1d72104448284431d76017426a8e3309f6069c2e291411d012416039802b1bfe00f4340872505ba025448284910d2a3b147008ec707b3135c0bfc5c7125d00ae1658977005605fc232847f112e3ae20bfc02b12ee25bc16582bf1d52023418f83190d020f640d281b5037a3a04719803f020201cc04880650d2a13bc70080791dee1adc74b8ec70e96071c72e8eb509ae4dbc053879f02fe0ef409c43d9805625dc16583d900b23ae4aa0893e87b30c7c9a1402b92ee25bc165807500961b8418f8ebb08e650bc765802b093a0f6449e8e3312c30154099493d8dbe1b84a318a690ca624f21ecc2cb1d760c644b7897709aa0afc75480650d7a06940da81bd1d020e8471981011d3625aa015c4730596024436f86e100b2258475e84431dce00ac0d281b5037a38047408e331d8e040401f8577039a0f624b0c0590dbe1b844b0497785963b024b7c2cb01da3b024b6c17b0fed25ae4b18eb491eb11944828f5108e623d24b4c6df0dc2259e02f844292cb017409949618822110a49fc4bb1d791d8649c84bb1c29059e17982731c6d041636f8725063e1a0470685b501225102025c16702be059c025831d063e1b7c7aa8eaf00820414013802d1c1a13440938161040a3cb4220c5c5125e3ca2082c0dd02ce04140838e8b0dbe3d54757804b004e00b401983191d2e39a435a86bd06ee3c6412f8ed704d608243b041678d7a1aec0b3814303aa044a0b3c16702aa03f436f8f550096059c013802d1c1a257401a801f0dc21a0449f8ec11c66397401f844108ca259403c8ebb0e964dbc3b78ec709d2110c75e84bb1d71110626886df0dba1b842208eb908fe259c862493f8096059c013802d1c1a257426886dd0dc2010449f8961121a01e44b3c755101a4eac2b84961809601d401a801f0dbe1b8434089650886127249fc04b01fa059c013802d1c1a257418f86811ce625843a5936f12ca3d6c3b7893f1ef52596277869492c3012c48692ac92bb03b40b68f2882cf059c02580750dbe3d5407e831d1d8a01041528343028a05c473b80bd02724afc3a8890d00fa09e47c240bd868602f405981cf1d063d041ad8ee4854b1b7483e416780960c7c18c831d0a861b7c7aa8027005a1c8c14f82a50b8a17649f884ed09d213440b38153128e38cc7278041125d251e01f81ed125e3d6c29a8e72925f03b473a41678a8601d436f8f5501fa00cc0b881450216097c7458f291d5e3c847928ed7011603b4244840902cd0a9636e86e119be119436f8f550d7a1aec152811302a63abc0b28e3e854b45040d281b510d637c46ff816583da058e36e86e102c605942a2854d17d505960b186dd128e349a0b1c6df0dba058c69385491b0a08c459741638dbe1b7437085450a9a270a025c31f003e012c042831d0dbe3d54013802d0d721ad436e86e106321a0434a81650d1a03840a182a5125e18fc0b18493092a0e1c7578f1d1e5a3b5c301826d161e2cdc2a48b1c925f1a540a1868d00661ad435e8da9125e05a41bb492f804e00b474b42a5838e187423280fd1efe24bc73d834302721dec3fc81630c6a3d8c26a8451089a14d42028f85092e3d5a0b1c6b50d7a) (ReplayFast.packedGroup 6 0x4fc06d80d504c2097c03e861d0686419c6d587791062221206ac1d920ae0754825813f01ba036c06a80cf1bde37cc10e82130436413482883a3071a41b40f78a2715ce06c43c7878d0e321fa41548aa529fe0b5209fc40520ca3e440e380db1bea37c40ed827904f6418c826905520a624dc1b0835b06b20d0c1b1904920ae0754a07904b27860aec6d590510ee61de41c69361095a3c4c0c2937120ba15ccaf6906680fb45a482d8bbb01b6097c0a3904900fa14ec0ed906280fb036c12f8147209241941a182610c3a071c09f877b257e1fe43a888a91f2211e403e8009089d2eee06d826120ca45a482d825f068618740e3906108ea051c8248535027e1dec3fc84511603135482f4a638a761142524c08b0e7528a687a808d20a1285e1a1825e941b0f0c3cf8007211d27f6039802501c24f34170830505f641448279053041a27f412987a10fc2397c332954120b91a2e17984d10d1516de0768314880703ec829415b868601d403584d501da16dc3a5874f0fde4d8c201815b20922834827835b2846415c5039050941b11e413986231d85056e03a85b70e961fbc2018479088e0d840ad904f094209cc52445b788e603b4965807f255a414c139904d209e084c9f28361141a4122201c4d51f221874239828d02ea1144201905d02a6412429d85b6942314d40b69060941b03b417c8471004a01c426a834306b60d8c1ac826120ae18740e78ed120b2283482692ad0e961fbc9b7828d002a04e2506c1cf1bea37c44b6805f047e03f415d840720a1281e0e789808a1f01c41b486d3082a043493e850e940b10242264a0388ca121422e840f20b127f601286230c42416c6df906682f7187417f905105f2414c183906700ce0b840bd941693c7073c033834b13ba4e4c9d493b5002609624eec00d001e47424edc30511ca413a187c4df061d2736824836b20ad270e4e180f71f21270e31a905b20ca038c020847904f201ec3a980fb0f82414c4dfc2e305420c4a4dcc80d275617024d3c3f318410c4617182a1062236c49ef49a38a762572152c1d1209205441528f9093071fbc4948c230ffe416c30e898308a1268696590649323136482f498d8732459a4c3d05526da41324c2c06d01f203824c1c47320bd260604682ed272525fe0a9905492fb09cc8324979a7a625de26a896f89a6135c26c905b20ba418c83387bb217125b620a93c092d741541b0904891ab11bc46a4963889a1cfe3119064854b24fc035905301de09d4020807b0e964d8c39f904f05ca082444d825120ce0d0c27884eb20c64174a0481d1039a0a94824473f927e414c0778275008201ec3a987c10e961fbc39f861d12c6419c27884eb20c6417448c853b0a6241240aa906092c7414c13a80ef05d2508c18982a120a11cfe0ba905d09d61cfc833496181ee4f4c7c8893f04ea01044a3495d829641224a3c0ed00f524fe239846f11aa3e423b1c2a10ec524f6ab380848f5f0bbc3d7492986b64152486c493037d0b0e1cb82c319c52416046949e91eb4eb482548e59136197246ad061115305bc82a489b81de0bcc13784731e09218e8ce905c80d30b9403483c31ffe4cd4103820d209a0a7c82882c3274e309c1cb95a882cf18840b382ab8006003c15547bb83b613b40399065004a1a3c3dd80e08fdb023c2698e368f77076c27682010b811d9e03f8f908ec31d9c824473f802e4192331d42320a1005e00b827b0cbb3e44202c16920a9005e30f847105d2135400b896d0899005e174861f09aa005c431868a802f101482c801700120ba4077866306260a7c30f84710e9e4ed441d807b04a619647c8904f0bee014c32e904d054230ac82846638c3e0ba426a87bb0fda1a2a2dbc93920c51106271916b20cd0a969d9904a846f335c65083b318e107b66368cd50766327a0deccbb199e154c66e41659d823ae42638dfe82c70e9c47241059972298c0908bcc817b4f6c86d404b8096439c261905e8097131c25d905c8037006c05e810502be05b40a98db31bc636dc0f685350a6637646f380730095041600d8dcd017b0c7405e810502d60a92082c31d0dba02f41c381511cd2057471f806d03da14d42998f211e62012e0ed804a817b05a405e816b1e5902f60ae8e3f00da07b40a886b50d7a39a41bb85350a6607647908f31009713b4082402b8dbe1cda00dc31d0dba06f41c3834300360afc048802b00961c8c35a86bd063e0c6414f815f02da054c0b185c503e207dc0b282370742258c1be8eef09a2176427689471cee02f47a08f7901fe03b47818407811a1cfa11bc7230d7a1c943708979033a0e6c2db835b2a7201cc44d88a904d6398476e85351dc9059639186bd0e4a394471c8e2b02ca38bc4bc819d073616dc1ad95391c6a01cc1358e490a6a23520b2c20b068636ac3b98779272a4cfc43a840682c706f436e831d02a605b40af83870686006c15f802b063e0a7c0b28e511c7238ac0b1820b046e06940da8e2f1b563a543bc838d267e101e721835b1d4238d211bcf492282071c0ec8e2f027e390c3b9939510e905960de86dd063a054c0b683870686006c15f802b0082019418f829f02ca3c0c73b808d041603fc05e81390ee64e5439982371e9245040ec8e9d10ea3d0211bc4030dbe1b8405284431ea610142038f5f2a823dba0dec6e10096006c0de82bf0056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e444be897f209202fc1a59057002a043c30e84df080a3e443d0834300fa4154034905307e60f5482f8885120a41449d6904b01160f0c10482c3209901a600a80eb09be043c30e84051f2209bc482905112fe412405f834b20ae0d0c034831701160f8447a431781d601a418b800f292a1efa3d0c2fb0602414c82880eb04de241206ac4051f22137c05f834312fe412403380331b5243d412f906520a6414418280eb04f6415c0e780d5282e0ecc3e091528f03033422d44df92ee417a087c035021e118a24ac4bb10c50c3e1cc9050821f25fc824801501fa134427684e720c6417482f81d1011e2214787905f110a25fc824806709a213b483181d1002a139c82e808f0f3e1d2c01a853308be4184248849520b243147c840bf817e13b4831897f209213440e8905f110a03f400a84e720ba023c39d40bf806a116c23280bf257e1d442028f9109be414c07589a0817f11944bf9049006a01f46fa8df10f02415c3d380b3017e07440e484df20c6412c8298405021e04447c8830f209e09bc23187a11d564f4c3f090668f43005401a807d08c6187412b89b90f410c3e182830e8f4f25fc82480fd02711e064bf904901fa073c09c47798c6a1a6a26fc97f209203f426f82fd05f20bec17b9067209e415c82890650c4245bc99f87791d7d16be9a4916e89bf009c016807d0f4d0c3e016802700fa03844bf9049006637d46f881d10392418c8258585021e02ec13040d5811a25fc824801501fa00cc0e780d520a60c3c82782f9095a1cec4c890670c6a0982256c2f9078b00cc50b430f92fe41240e7808d00ce00541a583c509a213b427780c320c6419ca08937081ab25fc82481cf011a019c00a803509be417406a904f069612b4187939309a6417a256c4d109da13bca0b9063095a419a06ac0d520960444087897f2092073c03380331bea37c405d85af01be134427684ef04ce505c8319067068612b625693708b5f37c46fa80d52096043c08880bb12c5137e06a904b0222043c01a8df51be2139c26f895d209d137e27383c592fe41240e78015006a0d2c18787db07890c3e9da8dd522dd03564bf9049039e03f43c081850ae6035407e897f2092073c3c08185002a02342b987ad09be413c1a585af20c6019c01a84630c3a0c3c3dd90668f5b13b427390630aee417226fc01512fe41240e7806709be505c41880350f5a419c4b1861d25a24174332868692df4ea443ac34304c5137e01a84d109be1eb631a846289bf419c26f80d48f0325fc82481cf011a019c00a936b01860f043c0904e8f0b3b4c832478189a200d423186351322419a1e0c785095a1eb43c093b5041a0d2c43a8251061a0f024b1c03508c5257605d846291cb239482f48d580fe119422d47e193fa419239ad05d0c3a42e2345c93f1e0a3e421b8c37120c918de0c2853d8ae612e2226c27300fd0e560c284db0ae612e482e437180fa09c41399053130a3e42176c88520bd078e310906481ab4b4482e40bb8c5e18dc369401581760b84019825f0176005483382f501a905061768140802b02ec17080fd00660e5427784f109d6417c82d906320ba078c1338343127e0054824853b11da0bb69608918802b00cc05d82e103c6099c6fa8df1021604341b8836b20ae45c400a41e3872a13bc82d84eb20ba1024278906320be02ec06080fd006a007c013802d1bea37c430e906508e211343f8936103c60e24ade8f1303e6044482541e3872a1874275905d09e2418c277905b01760b8407e803300fa0a7482882ed20ae0f7c0f1834307473b6c824439581760b84013802d006601f40708395053a4144176905704c2270c4c34395805a0b8401380bb006a007c0198df51be256f41ca826103e718b40f94395806a0e2405d82e101fa01f4086850d0222412425c904b20ba1a4430e863520b614f42e19062852f511461583a281770b84013802d006601f482782e505d6414c82880bb1c1a0a5a05dd04f05d641441708033053a0bcc83384eb20ba13bc82d840909e2418c013905f05d64144172905305e2415c06080bb016e03f401a801f005a0e24ade8399072a412c7898781271e338c82682090e6a01047c888d512c5198e0e8897f209116b631082f304e6094c3d087e10d150a36332905084b31bd412d863a805300cc03e895d09b2221430e803700ce00a412c904f0436414404682ef27ba20c434386652a7e417212cc029110a081c017807d05e60964046808f20a2417417b821509ce41344c28f9104d616b4129425985e6019c26c8885040e01f49c993b504b20d2c82a905705f62342014c02f005207440e7906320ae13b474b401585da4142004c1cf00ce2214004896f0e961d3c3f7936f0272003400a844f20ce12d482d84d5051a260430e866292df221403c88a989164192004c1cf00ce22140018009000a010409c904d0ef64deca0e87f90c3a0a3482d863520ce113e26c82f527250b5604682a1266901f682f807d05aa25ba03ed05f110a01f482781c703ae07540ec844f20912216076865c8ccf4f6c82e42d585aa075c824444fa0ae412c9e182f10696292216ad05f09aa01f4827840503aa076c0ec8f912096418c82b80ed0a76199a0b3c27305e6059a154c7270d3903ae075865c80fb075c03e413f89ae417a06ac92920ad01f682481d920ae076c83181d52096) (q (ReplayFast.packedGroup 6 0x74418a844f05de415c82883f706ca0e5c1ea4295880a3e4414a80bf817e413a10fc21f04c101ee2028f9108f20104268801100fa3b7c03d905d0e9613a43f7906308a2298c4b589a2852b0b5483384051f2201f4179820d0b6a4144176937326c61d2c14a905b09c60bfa14ac4051f22280c2028766841b0bcc2028f9109a20bb417f905b09da139c82f906320ba122c3f685ad039a074c106904b20ae41441cc82950412413217fc4790e610b5601284051f2201f417e905f01c2221424584ef09d6416c82e81750ff21d5417f83451dbe0104826941d05aa413a1a2c4051f2209cc13c904f283a413217fc02520be10147c884eb20ba13bc82d81750ff21d5427890630916221416a904f0c6601e42028f91002237d46f880050086010482c904d27ca084c4b6834306d20e8a16ac405089a3e42152c4d508ce3722146c30b20ce13c4831806b110a1344109821b209a414417182a505a9061682980eb09de139c833905d04c2084c10d904d20a209dc3c9418383a2074c4e6417b89da043e231840f082e199a05fd4ad20be002682a834306c20d6c824800920ad01a6008807d0a6a41241b5814a804f09bc075874f00fd005682481cf0ec1004601a806920b602fc825801109a2138426d817b20c5004682f802705da01a482d8405127e3e4400887f90eaa01fa008c06920b624fc00a90670022418c0c184f1017e412c01a891902f5009e00a9067021e413c0089063004e00b42028e011f2209bc8294015868a06140089063004e0bfc829905f030625fc824810f209e0bb400a806920b618944f19057005a10149f883f7127e3e442748f071d4a09ac82e87f7209a20c415d828d0d0d0d1682f806920b6043c82782ed002a101434542ff80d2416c08788e5209d06160c1810f209e01a482d897f20920054176818520ce18944f1905705f6414c4ed905e830b060c087904f12fe412400a80fd06120c0c82b9051039e0d2c1a2418380d2416c4bf9049142241520bdc18520b9043e087818305f2414c075897f20920c1482b81cf02f5060e08782ff20a2023400a82f920a603ac4bf904900ce0c1482b81cf0cb6060c183906701be004483180bf209601a482d834d0a6a41842ea85bf256241742b984ae869b043c17c905301d625fc824830520ae073c17f9051011a005407e803312dd043e32e897f20920bb400a80fd00660d341f181cf20ae00cc087439589e21d5a1a6c01120c602fc8258035011e4174161c4e9030b161c25c40d5931a4142008c2ed0021030e30e8260802301a482d80fd12fe412400881d10a7600544e993a88023004482784ad20a603ac1a1897f20920744019826302f6097a008c01120a601a482d80d520ce18940c2897f2092074429d80bf2096005403e80c3011a02c44ee905113c60d0c82b905507e60e641ea418580d2416c4bf904901fa0bdc17d905120ae0d2c2d788ec81870bb406140d58022414c4bf904903a201a482d853b002a03f417e82ed1e1e02fc825803500660234047905101aa4172008c65d01d625fc82481d100d2416c29d80bf2096005401a803304de0044312906701860234047905120ba0c0c06ac4eb053a066425c40c392fe412400a81d100d2416c29d80fd1e1d004677d801108a502fe034905b12fe412400a808b01aa414c07580bf20c61384a0540bf81aa0e5405f897f02e6254c034905b0186136c82e84410c7d030e0619057005a035482982c3004e01f407583c101c225fc82481c90116019c00a80fd27f24d841a6834307be0e240c285730b650d3604580bf209e25fc82481c901aa414c07583950c3a01a482d801501fa4ea482a834d0a6a09bc830816f1f21030e06a9053017e413c4bf90490696030a06ac0d520ce02fc827897f20920724045806920b6005407e82ed20be135482a940b0e76418c1a1834b134e415a1e0c0d520ce25fc82481c9011601a482d8067002a134427584f10cb64174831905f0ff20f121cac0d520ce25fc82481c9011601a482d8067002a414c07583c10cb61fe41ca84eb09e24174831905f078b102429d893f08950e5603e80d520ce414c161802d004e0e521e0d053058603548338027005a01f42688395a86e0382061c0eb018601a4580905a858703ac06a9067017e413c4bf9049039201a482d801501fa00d406f83090606415c828834b071a0f041ca80c281ab02fc827806920b60f1416180bf209e25fc82482fb20ae0d2c17680d485870bb4034905b017e413c16183c591ca414a161c97f209202fc82780d520aa0d2c82b82c3062f01f446840d580d2035482d42c380d2416c271897f20920724045801501fa0d0c176873a817f00cc05f82c301d6437c82942c382e602fc161803310ea030a161c06920b625fc013802d006601f426884e309c2419c831830704ce038419981130a1a16ca087c92904bd035627180c392fe412404581c901fa005439d40bf80d2416c580897f00d205cc05f830705da18b482481c90116416c033801501fa00d400f8027005a00cc03e8df51be2030c95f83c511da418c27885c30a1a573412f40bf92a615d431c86cd022501a62028f91021e187405f834312fe412400a8035004e00b406a904f0696415c82a8069016607440e49063209613b41fa93ad1d2e4144829820d04de094c9b1874b11a901a606a904f080a) (ReplayFast.packedGroup 6 0x10147c8932b0019001600280eb0ea61f043a587ef12fe41240e4904b0012000c827801720a6001c1b2836d004e416c008904d01aa005407189be802300549e980cb018e03140088df51be2084c014905901860a92013c01527a625fc82481d120c607248258df51be205ec2c280ba800f005400280eb0e961e944bf90490392412c0048003209e005c82980e3019610147c8801100fa009c8288007130d009ea0281f92759001e1058310800b0024001904f000e25fc824801501c610147c8806526660014020873b209a0d0c0134007811a022c828898d2095000e004905507ea10147c8807d000e4134104801501c6032c004804300061d2c9b1825106861e9400b905306224144129897f209201bc9d690330392412a003c043002a038c00b9053021e0f847a280038086005407184051f2201dc0758003000d043e00b9053008600244bf9049002a032c2028f9100fa01bc00381c903a2412c83193d301d61d2c9b1810f20b6226c8338c2106860f6c1a4830e821f00544bf904927a6074483181c92096010c06680c7018a0044087849520b1043e02f840f0072081c129861d1bb503ae00a897f20924f4c0e8906301c610147c890c500fe416449f848920b63ba48304007802e414c021897f2092005407180cd080a3e44032879f27264ccc71d874b276a001c03f825308ca112430e846120b501be4bf9049002a038c2028f91011a022c05a905120963e9c9a34043802a033406580c506e1002600a800908050036826827920c9002600484051f22003413a826f00864134109904e801b005407184051f2225fc8249057039e0034a42904e801b00242028f91001a0104826802784260054007c0cb04bd00364bf904920ae073c2028f9100ca005407193330012415c4bf9049002a032c0468003001e4144006904d042a010c013874b26c601bc49b904e80df0d2c1284043802a032c2028f9104de097c8274027802a038c20280771f210036004897f2092415c2028f9104ea0034827834b119100365148009a0ae009c827804300de416482f8011011a414410d808f20ba005406389b1209a00341a1897f2092073c07184051f2200248298139268a4842037c043001a000c1a1897f2092073c00a80e3080a3e4482f847f284201e2021c97f2092073c00a80e3080a3e44032879f0e96417c004804320a61e1482c404392fe41240e784051f22005407180c7018a00446fa8df10012414c82a835906c600a4826804104ea22a418a4029842625b2004c40500123e42013c97f2092415c0e7801501c610147c8897d2909005e07d801580de416c00a801709da198c831401780de416c2028f910052005c827826f002a010c82481cf20ae01f403993cd20a20b9407580270e961d4c9b187c126e60c4c3b1861d053e413499184628087417c037905b0052005c82782e5080a3e44137801100fa052c1a180270e964d8c12b861d021d009e82f806f20b610147c88029002e413c13780eb028201fc82c84651c35005682f801500de416c0148017209e0b942028f9104de03ac0139059008611fc18a82ab011e1cd2013c15b20a2025400a806f20b601cc0148017209e0b942028f9104de03ac032807d081e009c9c9808f20ba139c070830320ce04fc30e82ab02eb1194417413f802e413c0f18a0a804f01bc82d802708b6009c037905b09ce4174047845f0c3a04fa0add05f002a01bc82d8029002e413c17284051f2209bc0758065011a2414a0b93930c3a20c43a7814120b2103c0139379287241743449066804f10147c88029002e413c23280268283010c23f8946827f00540148017209e0b942028f9104de03ac0328a0c802b417c09f90630052005c82782e501d610147c8826f12fe005482b806f20b601cc26c84d320ce417404b8e6280df417c0148017209e0b942028f9104de03ac23984d50e7e1cc200bc017060e28ec0144017a0be01c4014830b080a3e4403e9065004a09ec24580e102b6061482d801720ce0a3427884eb04ce418c82e8343030625ac29d8141123200143fc875500dd056e83280290616056c3bc905a82b718742028f91091600a4075801720ce13ac82e81750ff21d549654029a0a600a483240d78cca1eba05fc2f728cd01ee87a93e505b901be2398946807709ac1048041128e08e43ca8752805310147c880290c3a02fc014802500fa1884311906720b60bf416c4029880a3e440148071209e09cc471802900761bd40398071186201bc1bc905b080a3e440ad905e80774154014803b01ae0c5a01dc4051f2201c4827827300de0bb482b82f1002900a601284051f22004403e8df51be200a41398279209e413482a8eef27ca084c1b184d106b20bb44b6905900763b4482d403ba0b2139c025402985aa419c01284051f2201f414a8029209e190410685b501c2414417682fb011a4dcc82b93b526c61d2c03f84051f221214246905920c23ba44c8900120c500a614a82d520ce009403e8eef0052416c2ba905f080a3e4423c8025002237d46f8888500f641349f282130dea25b482c82a500861fe43aa89468053134400884ed09ce116422b905f20c6417417f803b257a096c01442ff811e10147c882f900fa417c245888500ca37d46f8894709761d4c3aa874f20b22144406865909f617dc2e3843b20c2147c05d81552092))) (q (ReplayFast.packedGroup 6 0x187412e84e309aa23b43bd87f911ca1c1c228853524de03dc08748ed91aa18b41a1815d092e0144015821300da36ac12288ed2a5614d47c4811122a923b672b8111217d138e46a862d04ba18741a1815d092e124c23280510056084c0368f6524ae439407b8169048a10bc30889050222453c25c81c91b561dec3fc924d09a603fc92b806d09c614cc47644b9812e13ac25c876100e1138e07f925700da493427188eda4b213c448481db1dee23b407490ae9213396c25f90ae822310bc0498e9302225732482c42f1eca1bd409a809512d21d8474995cd249a0ddc08884d31cc6453c89092590a66138e2bb85c709c523d62758f1091db23948f0922f249a134c20348e589aa239246ac6f502ba125c249805128f6235431c87270d9a17cc294844291cb1144502853524c5238e10988d7a7ca097c183869a91ab235439bc0510e6d2356a3d8493212523460ed85d885670e0c37982b280af015c12248c98e2232923dbc6db024224c2124c7b704920dd2038c0710072098412f850d276d07ce27590e3274214340f948938116224a454c533027518262ee82310c11226e2d28cf0911b516c37d4885835e1972007c00f010921d64848ad110c708bc1188b5890c32fe42a48bec8f271a0c3c989ed1d2520ce2988533222120c636286cf0c751ff6a2c8ba90cee365a3fbc7292bce1fb6164869c8fc31cac394856b256d1f6e1138da68783191c1e046098c9218223e0c3330cc11eee1d78a9e8f634494a2a439182ee0e423d7c6d71cd51eb636a94d68f4f03dc1a347a58dca193437e47a1951a154c53a45838b062a523cace7f07b51e4e3c98612826700d401181328f273e3411e861a8f0b4b5c4b24365824253ec1b247798e220ecc44a476782262ffa3b2c3651a810e461d983908ec70484a1a47618d9e0ccc943475b9836297c0908c86867f449419f475782e64a9a3a9c1a10b211cfe3748c568e771bbc63a412f825204bc01c4735828a3faa398c67910c11c1e2708a628c7b11c431e42b58cee0ad22d7c0330b5d1ace0e5875a874715941d144538d72114a0fcc38303f11a2e07c893c8d130244795468781ca472a333c31d0ec9198e29889488b5b00c42d645858d02161232ec5971f0507560d981d48cb71b64359464b87522c42313c68116cd189636d95dc8c0f19e4aa245c38daa3cfa2d9c6d9221516be00f96008b5b00744914585875653ba198c331181d15f633f87b08af7194459944e39066582a26fc0f31dcd132607994a480b7016c984413b839204ea050c2a3014112be02c8411087d12b61f7872c85131b0ca5041d383a60a2224ac67f0d1a115c3d84459a8da4832229c6c10d9e1b1c1354305860a0992227c42b0aa64b92226cb130ca634ca152c88f23b620a4152857a88971594961444189fa1b346bd8516883f1ff461a441b8ace4bba202c6812879100e32a86ef08921774126862887eb0984a0e85f10c290f8e190936887bf1bc4a69945f200e0c1c49b43c58946376c25043c18bba499a1d1c12f086a14aa1ccc1770af90e5e2ee8626872b1b7c881439390621a1a1bdc6e127150dc6af5958686db193c12691c484cf099c3ff839a86d7048428e4365824206aa15cc09f25160ae21b1c3a911710d8646b869c86b73bd4a4c43398672106a1a7c7cd2279099e1828266830b17740c2434d8db250b21a4c6e9068b1b546d2432d84620c4218bc711065a21ba188c6db10e61c6442087cd06210c5633d8233107a1f14188d4890c0d0c3e2a6947c85ff344467f854d19e10bc6367833306623a4c92d41a1833606840f0858a85db026415188f885d72f5c16cc42b17a10b561bf83c706f50aae1d98cac854b12ec260888c852b03140678204851b21b4353860484f710acaf44279869e4ff41cd42578cf219d46cc40278756009a0eac10703aa0672128c25104ae159c6b4425784a2095c2b395a484d7106c22f425784ae09442cb859b0a8609ac2b384f72b6a35fa135c5671b21095e12885671b41094612885971afa166c6c785210a8615946878d6709ee2dac328864b1b323eac6ce425184a2165ca2e85970a8619d4255856519f2353437396131e7509462cd825104ae159467f42578b2e09442a1856519f2249c67842539612194c68342518b2e51742a182510cea166c36a9127166109462cb945d0a8613dc36a86751bc108e627593a082f708c40bd83408437107c25b420d8db64a8a0fcc56f0de61c1a0f1c68119a5061621589ba83071a9c949417b9fde18220adc231165105068ff91df071a452a09fc6810d39043e04b84e927d903ae394840081ab0bac48240c7865219cc119839305063d1c0d3833e818719f471e40c18cfa555205dc32f008101f6219852b0d9a496a03bc64116ea115422b84b280df4ae4967404187520102034c6531635010e2a4954680834a5c00b8b9a80530ebc013c68125b9005e7b995c8802b27dc6c3401187521c543708e9e801b1b3c360837480130c249ff40078426507412084c91f55001602c934a8007000c00a80fb20a60b9c82b82e320a20ba483382e5209e03044bf9049080a3e44002905b000e1d2c4c180690a7641841ca9062800f005407d9053000a416c00182e720ae0b948278961130d001600182e720ae0b8c82882e920ce0b9482789291845000e00a89790012000c82780051252) (q (ReplayFast.packedGroup 6 0x78414b837c940b07741be4a038dae510a4fec405041d24fe33c893e93ef19f45bb49e78c9a3402411c8230b01278e1418efe93bb032c95449dba15a487c263920a93a3069c43549cd8b3e4cc4294850922f926fe4df89c3938612fc25d90a49387481426390a6937f42a490b84c3240d26ee210850e9373169498049b196de15345b949a793ce306a25cc6e70689002e00584b8859b002c16641a38016068a09ec00b027904e6005813880cf002c03341578016055a02dc00b00b504be005812e8f27002c3c947e180161f8239ac00b0e690d86005836085e3002c178410f8016043a4d1c00b17fd001600580048013002c00449a1801633024cec00b2b9926460058f8c848f002c123498d801627424c3c00b19d5260e005899c92ff002c700464b8016192a4bec00b20d90f2600583c892f3002c98b4977801651a24b7c00b2b7925b600595c092d7002c7494969801642622dac00b0b6925960058e9692c7002c706496180163bda0fdc00b03f5257600592e69293002c95a40e18016038201cc00b0071251e005927c927f19d4681493d844e54a22fdcbfd015917e62fd85f90c02196a494d4290d46561a493c42b089e1a8435183bf13751cc639893e6924708c42ee83272abe5332484c67b0ce62dea482c6530c8a2c120cec4ab0339240e3868d0e815f02bc4d780550a5923d62a48cf091db339c2158d0491cb0ea496d48e3a616173a46bc00b12064a5c149813891ab1c3c94e434d89fe0d323fbc83f0e6d1fc633c87368f030484a55477b89f23bc23b3c4ff0cb51d86222939a8e8f165c96f473f8d0650f2142c3b316fa49da039c67919c901b61d782d680175434039806d050a002a39bc70f10d908461089114889f19e422746cb8a921d1c36545fb8bf650a238fc56127111c2e2cd85d88e0f19d4ae146cb8a92400a13ac2751fcd1a4e10891128d171a2c3498d930caa3422349c64f0c923412345cb07166e191c59e46338c6641049af92528c7b1b943748ade8aeb1b3c36286cb0da218fc8eb85748c67520c31e9034867b16cc19e86ab0d625342308d2ef0d82185a287c59f0a5d143607b816b037e14ba285c6c10d86158c94244e38cfe159c9a9446b8aca01f2160c5f104261852150cb7f171a15245c0419da1e64dd45af404f809e0212007c63508b613b4007816b1255003e22d80cd0c6a1a6c06f82a102d2116c06f80cd01ba13b40ce86350d360214027868b2c0a1a5439382c10d02003a175caa716a1003e007868b0686001c834889d02d63a242978cdf21a228dc38f419d8c6a1a6c042801f0d16581444e882f001e0bac0ce865d19be15c490490ab098e4872175c69b05431a540fa90e0838b1c8434a41a381265002088c2eb084a2f92081c7230bb101461509082801f014c2498085081e124c3c0400780a2084c003808501960334a0a800f1c360442062c46b020501c6923925708ce49a2015c36b02420cfa007c06d00a2084c0158007001e021406280cb282a01c43168801278a091408881a30dea184411f889d1d1e0cbc0e241a38862068a0e2c7f7038912e61b4813d0a1d01c60288007010a032ca0a821300e2003a24dc3a70735001e109800721c6014412290df047e1a0c34b44518dce1cfa203c08d0112023c84b42cda4fa14b2108c2110a7614cc9154211a45a14d491a41f39ace363c6d087391af9055e097852a827b1c4c36981398a1a142c01c4007800e084c088c051048a17b488f40678d9a1d9a003c213000e437c871869a800f238c39b806d000e009404180670dea01442498071085e51a40b48377092a0022038c21328f60912033c007004a084c028806d11ae09140a28e92800f019c003911d02ae487a003c051042609140f98307126e084c871862d0c66001c09e806700a200ac036842f0c22044404a93f50ec201c4287911b097e41ac16280f08223084c0f990e30c3a001c09e846509260574033813909aa0444049809102a242f488d9109220e43e48358a0501de011415181a704221fc2088c611085e07cc18389370426438c3168007027a124c033813900a200ac03687611d2604449aa810d01465732088c42f21c618b430e830709aa01ac2328e7d2236442488380710222023c50280ef05c643e49c79393038e1c2c89041f3800e1a6a09ec21303e604f412f80df2b5d04f6208821311aa04f20f9c41100a201b4109934b012e00ac1838937278a51a40f9400784260144036941d27ca0be4003824511aa0b34217840711ea12e2203c067000e0b2c0a8906b097e446a09cd11902ae484a033c15d092e124c2328213027243d49f2825f2656529c183806702d2484a033c61d00ce101c26a849b09c614d4228938f0d264324865870721a91a4ea39816923fd138e0b49222893713543bd937b0ff2239429a8450880f43b4934923324da14d424d413982ba125c249846500a200ac109806d068604e4876926924a63e0429a952b048a1dec21786110ff2246492f809726961d840f9947b027b1a4c13041398686125c24984650426014403684e321be508c130960321c6034406f8245085e3a4c25980fd027249748f691e1245e136407781cf080d04e6476813d027214d40e7923691db1354033877b26f61fe447285351232478c8f787072461239603391f123ca48dc383c0ef140d138e24b846500da) (ReplayFast.packedGroup 6 0x154caf74255aa5a29ba03fc6f50c3a0d0c1ba8e89115a1964425883b10a64d8c3df875504aa01fc7ed8f971fba0b8c1518312837b1be436a946107621a240de88612afe1f1c35588948d131b54344957f0d6e41e444a40678cfe424c21b84952bce009417883e303c6019c11f83cf028e0b04a30472388421adc5f686cb17f11ade31286751a7e291c54e46918cea306a344ccbb14ca55345e7436f8cfe496c1b786148a3f147c369400b801615ea330c5c12c321972322c939035d190e6e882da82af222c01286130d9a17c40ab462b8d9e18aa31cc0250c361854317c439132103ae1ba826121c60c6c075462d8cfe0b04871958f047d18ae36083768bf316946c5455190024da21bcc7a702e10dde1bc855106ed17ce2f8812e8af7587cac145518582580a005c6f9002a062433f8fab2bce017c2f686f5004a002c44594b712ee096c5738039128e04bc3f986608017017c2f686f50dbe0094af1843d255e15c466f840f28be001c3ef93b710fa002c1ac81708a33033406e820481e326bc07884a2896b109433e9428893f54d443c444d885a25e217dc1390b250b562ca872c852f0f1c1d294df004a0dfc0fa82d5080232a41b9831b064205540ee86b7094213b427790b90d2a1c9c2c5421b8e2214620ffc0dd0d21005600a8135826a2ce43268d9483cb153449f41358c8a194c59f41298af624142bd89e7160503ae0758696802b005409483cd079e07fc34683f70d3504a600a82030dea00541bf81e302520e943214129826a00540348b3303ca0dfc012812912ba051c37a8377064a07d4b1786d516fe24fc27f85f90e4507be5168b0c83cb00541bf868d16021bd422b86390aa205440aa84a0826b00540f780150dea07941e6813503ff00940ff80e083cb1bd4012801506fe04a44ae81358d1a1a5439381351601062ea7b8cfa826b00942b284570be618e2094cdf90801020e346895c80cf00944ae8d1301c101860648be0802b2c04012801500c2079c14b81e7026a0bea030c0151602079403080670c5a086a033cb0103ca0054030868f0d1a1594012844d093e12840c58c311346020c0a2812900ce0382226cb0103ca0054030862b0437076410d43a38f6a3cf210dcb0103ca0054030868d0d1e159437086f5004a03841ed80830e2a0cbc4be888509461b4c5e08435128e51741d886d5004a25946fc92c90526561444a8b3c80c3159410d8b8d0aca086c99386f5004a0f6c34d82fb00c212844c2888508990bee012869b14be259210dc6f5004a097417d863b142217ca00ac025002a086c3468b72843724b412e869b132e04d6012825d17fd005658081e50aca009410d868d002a051c1d19531093247a4216940304b618b457340159602079410d868d14c61a3c2b286e1004a038404184a10946115425a83a3086a500c39a8b33127e00542a6830f103604d224fc565010210d424f43a388aa12d4a3086d1074625da10dcb0103ca20c412e8b8d1062097499385650dea009434d80610c7212842f989850b2e086c5e8406184b6097422a84570c5e04bc4b18689130a2b9c120843500c120c637a80250c7620c4366837d074605144d14b7d804a258c09f4ae78dc2251c4ce42978d1a2eea0f2c297004a2df412e81e503ce2fa43468ae697ff1a6c57380cd17f907965be825b04ba0a5c2d18b010dea00945f4868d096a2b9c0f28bff00d22ccc37f8881226e00525ffc0c9004a1f842b581f711a2126425087271dce001c34e8627269d2fa65be825d052e00945f480cd01ba1a6c5fed0e112912fa65be8297004a09745738b8d8d36265e064899696fb0a5c580802514be2df40f38b8d17771a3c5734b8d852e2df40f38b0114be009434d82fb15cd2df65808a5f052e00944968b738d1e076c573c5c104020382496c6f50c7620c45be800c852f2c045998bbb0dfe220c3f5829707620f9c59e4723982a291c54a444d8d1a115c5e8821b0c710a5e5808b9b171a24b412e8b010dea0cbc5f4871516662eec37f8879102200940d7829717a2065c070808316e618b425a849d08421c8c27e8517089a2b9cad347238b161c8c3694b73804a3a8c5b9869a97d32c04496832f16662eec5cd86ff10f21f4c408829702e624fc5bf80151926010c6ba4bd18d1a115c2794b9b8ad62e6a5ddc54300d22e6e531868d125524b65808a5f14c624b45c6d62f00d22e0659982572b0d24b65808a5f14c601a449683b1127e2cf47bb947c96ff2c5c3298d36925b1bd4197892d16fb054c1be4b7596161534586406980d224fc2a68d2e80d34b4c2a4855300d1298e012856b040224ac0f88a6296e70e6c4b18c2a87a30f441e980e096cf1c8434e4b51896a518259ecaff0ca63352599c6e7127f357c3298b228beb24fc42745f38bea17ca588c5c103c216422f9c6cd0be604bc294405785ae015c16d4b0184a6195c5804b0580364d3a033c1df00cd2c063288b3895cf19d42264aa581f62a3615485d880b7016c2964a638d1e038252fc68d08ae1902524c5570ca22ac22a0c67d057104d637a84fd0d9a1b440c5837d088e04d42a04a3b866631ea166c12b059928a62a68b1c944f1c346cc45198e1a327219fc4ff02420cfc28c4a17822a247c60d4a118e4e1a5a506c8f519d1281e1188b088557281c6168a07055631da503cc81076630fa0f2c32f03ca)))) (q (q (ReplayFast.packedGroup 6 0x15ea1e6c6d5093e1bfa17fc64305ad094e090944e83c3108428f41438dc22692093c3cd02860784129802500161a0c4f685ed22be222c5cf8947024e089c37c8c3f05fe18e2316c0f305b5094e0a1825283c307840a186b72bce089c00586d50c5a240c38c87cd26762f72316c6f903121b5431646b78cfa19d45bd462d920630ec5ad8a510cee0e5615c830b26d10be608a81b083c3050c0f082f912061b5495c83950ca62ddc9678bd6872b240c5818aa91f1e2afa17cc00b028630dc32982f883c324244fb414383c21a0432b83cd004a2c042f695e713da222c5cf862d028657f400583a70df20e1c0128039128e089c097866126fe4ecc35b837882870784580862d13da0f342f68b9f004a1a044458039128e579c7d5942f0d1a002c1eb94030df20e1c1138681111627b432b8025025e1c8c1ca852106f2050c5be47238e5614a435bc5430b4d1946165869a8c5b078c0f0409d813a26dc811847d205d0ddeaa7901108f24832189d20f08f2404a0f0c3cd0626078433f888b00163eacaf386952966108437c81890cae1b541c3862d0a9e121c23a8f2306ed18b611386570c59078610181e086ef2ab47ac8a2a83c30c4c0f085572bb6153c37c8fab084206240058b6f18661e8c53c8bf10e1a1ada0f0c00b06260f3422895e7044e0784a2e8377062651747d586f90842062432b800b0daa1942330c1931299194656d8aa319ea28921bbc3772b0d07867d585050b2e078434686510b1613b42be4651aa8215f20f0d5af0a0a165c2c5859103c21982189c3130ca207dc52446518ca20c4c24384810cae1b545598b35145e1c347ac43138ca2195c1898ab3166a2b24386867724750c4e32883128d6f1b547ac84872475147e28f89288d13027c0908002879b2c04af382270d121adc674865707991ade005858e8d131a242aa88f48d132c04af38227001618b432b95b68c7352045ee462d8016169e572948115a1163e5f694811899147e354851687eb50a486084ff02422ee21edc4510dfe21e4408900318ae1a24a4084ff17f10f362a78b0a86ef5204af5436f83be2f021b4c70d27b10d9633b858e8627002c56e8657186d0be60058ad50ca22b72178c6df0c1e147a171c7110e1a2db212ec3af072900aea11802a83e71b9c5ef41878bda517c20794b6802b10c400a41498bb6538207ec70d1b39016e3868b428057098417c82d6802b17b421c8ae68017052400a800b0056009402d87930cfe1a5401a895b0d3a4fdc1fa80fd05e2233c1a1856b03ee05142508159030e05740b4837712a605cc43080670d6e079e2a483650cea359a0c3c56b094213ac27881692362483c8869219210248820a4c0150cfe002c015805b004a1e4c34a82f121261bd4af3849505c62df40a48b9b0ad6079c5a884a080cf28d43268a9880b7005433f93f70d3a4bc4101800a8057002c00a867f004a00ac2cd888b00b6019c4f68947024f04bc771405b803e10e402d863880cf005401580670af5016e44586df004a184c36686c70d82016a033c67f11161bd47d595e70bda286a015c6f9002a0624005802b0af6005433f92af1f5617b43c2836f20e64da400a8fab081e51ec34695e70dea517c00380250592259437a945f01464edc1ca835906d2175c0b8402b802a585c2bd400b8056002c00a8067022710cca924067830e089c0158067002a002c01282f10cfe09743c983af006a16bc0a2812702260634671869c8227530c12a86ff10f220443e2945d0df232acac38441022605cc33a81f284bb0954a61820f01d5061e00a800b00ce00ac33f831304ba18542f886c10d9a00941788145024e044c0c3818d1a8e037c13083db06f90c4e33f861b0c2a10dc1bf831286eb098487185a684bb19fc012861b189e25aa0abc4330aca055a12ac37504aa153412e43758aa615246a8864d163500ae015851906e90a8633a8d20852f530c075425d9a52193458642559a2e193458541598cfe351a075d62f2afe561a015c067001600541bf80eb08660054033800b06fe03ac21b867f0626474c3168297044e078c01582a126d20c2cb1782a302b22dd412e864d12be2f9a0acc6d50aa60ae412a402b802a002c033837f01d610dc33f831323a618b414b81e31dea051c0cd822708420094a6183e302b21b0c1ba8695129213ac2c9962f005657bcac3402b8d12140427f802b17dd051e1bf83cf028e0dca1bac0150cfe019c6a3402b8d62140427f802b14ed0566033800b002a0dfc07584370cfe0c4c8e9862d03c608fc210802505e2530c1f186df06ee0dd41e68e7926d21a54275872304321ed457c81591ee11c8e27e86890d6f34ec3268b168d13453428b4313804a18ac0a2899081d7078c1f1802505e219fc36f86132bea1b3436386c10be218ac97680eb079a39e434a84ef0939019e00580150bda01fc24a802512fa019a12ecc830a9a321203fc6f50d1e097431d4067802a002c8c3867f21261bd4af38227086e17b401282f10dbe019c03f89ed027a51740dec1bd04b10b8e249800728bd0966697854d1a3906f62a9854904aa2fc46a980e38cea1eda03fc015001619fc84991872bce089c3914067802a002c03391872bce089c33f9093086e12542f686f5004a0bc423285f7135e08fc9fd820705820964a2f868f092606f40a380e101c6054c03f42a3abb6) (q (ReplayFast.packedGroup 6 0x15940de8525023e04ba0dec565128e14ac216896f0cc200e20c9c1270012020621a85650102128a034c021086a0a746d491f323b2469c301866504da2cd201dc2711bd9007e1728dec8013002400c829f024e002c37c802503c60e1c03481bd0dbe1e4c4f6801f006a098c2d784b70326037c06e83dd0c96028c22283cd0076089c71881fb046e193412a85a68077002c06f80dd07ba17dcafa82550842002cae986ff10f2204401d8237117a1934ab5403b88ca47ec8fc91a722ee125c01d900883f747e48fb81e9897e428a0dec0690269064e0de806980320024093802500d212541e681e912c501a6004802502c61a34347819303f601a20f3d0f504be084c16b4163a85e006206bc69b004a00644b183190c3a078c14f800b21ea097c10e8037040e058c259811907ae47e48fb920123b2136406b4057a66e015a0c9c6391701031e2a48c5080cf09642a995748013006400480c9019a2df2004c00b0012037406f80190d02049c0f183dd0df2009403d8265072a1e4c4f6801f26860e1c1ed8255027e1a5418584ef0fc2019c3138227018e21840c98e2d26fa335a033c1270012006434081e3001601ec01283950f260f6c12a869501ba25242a185d90b2a1f84342813f0616007c01a80df07ba1b544b6817306b6019c43083ed03ce1f94a9a8d3e86b7002c1fa835b19690fd636a854916a632fc2de8cbc87b7049c00c8025072a1e4c00f93430016002434081e30df20e1c1ed869509d615ac93d43db801200640f18518879b04fc00c4395801600640938009026a01ee06f86810d1a297c34d8ea304be1aec03d436f8cea360a0cbc19705f50dae4b182bb02c5002600481bd80321a046a34009824e0064012836f0011064e45b8549117900261b595e7024e00640128793006a007c9a1800b0d0206f41d395fd072a0b6c148869b01c2064c0049444872b0e9c4b1819319c506f6af382271f561084b1781bd07b6163a1b5c1350032049c012836b06df04fc53181db12c50dae31c800b08a201a437f88790b062dfc49f8a47249e1b2c3008c1486cb1af42ba435b979632bc65b8c2f1962178c42f42f98e221c3457940fda5a653f2063c00b18e2193457240198032031c1ad93690cfe1a54101960e818f031c093835b05f2150c07e435b803204d217cd2a1086601f42f888672be90ae63868b550aa6363a063c0c701f907966318553188d03f600c957f0016574caa483cd2a3e03f2075c6751461031e12a8019803207dc09380c701d600648c382b9041e002c1eb86f9048204641c3917703ca0baa15cc1f50031074e33f86df25c5047e22a8498818f00640fb800b03a6579c00c820f044e58bc075886104b2031c08f40eb80160064107845101d508a634d93e50c81074eac28019041e58bc034836e823f154c633411d89ca074a08cc00b03da194c59e811907662b9208ccaf70ca6327a063d33b0f9a1b54a4082a30e31030e3868a9c803318740938019230e12547d595e72c32108421b89af044e0d6c11f93fb040e101c00580c316d22d6436a80c72bde332c5c240c794820c9c51f812104a615242d986751721030e33f85f70186031c08c95eb20f2293c36a869d06160ae208cc6d5259e52043e692e902321524344822914f90466af78b550e31031e00580c7176e290c5dc95eb20f215241fa40c78daa031c5298a5914aa1c341b240c78d1257bc624870d0729030e09384650016196442680c70daa047460d8a23118641e4560809f0186000c2548119023e1cca08ec6d526761f34974811d0d1228c4114c70d0cee21b208ed5ef16261c3438c40c7944a2af43448ad68033561400c80c70ca62eaa063c0c70dd228845598aa1156e514c193870d079a23ac97e8543022a2aac9988b4d155d031e0058b630ca62a8a00cc6f90016031c1c38241024e1b541b5854301e2127c00c8653182a4b3c11687cd1d621c6200cc00b018e1be41c3812706d6150c078849f0482187423282f9145e2b2446f88dd166a1964193809f0e1a214497e88eb2106045408b811d161e08a400c8643266212a45cd8cb3214d0be600580c70df20e1c093836b0a8603c424f82410daa15ec60d8a231a3e027c3c688072106180c26684ab158a421456082f9266115ee7c782331d61127e120800b0af6194c5a3849f14ad15ee5128abd15ba08cc24fc09f21050dae12085c30f9a0dac37495870e1a3ac460d82332bbd0dae093836b093d0dbe00595870dd21c8c57240c786de031c36a857b0ca618e443692e9259e080c2d48c048af7080c2bd86390c873e3c5148b2a8af72b1c2a68ac286df031c31c93d8818f049c24f836b0e1a1b5438c87d90f7221b441f92e90016150c321857b018e194c5a38bbf14ae030419d83411b4e0a043588325022a309499883a518b24b240b985bc818f1c345128abd15ba08cc2ef80c701820cec305834115a60a041928421022a0e94964839b0a5645941b746438e1a002c3218653168e2efc3db8a568c872af45fa8adc86d71c3436a886d102620fc120800b06d615ec2b280f10e46190c51247238016194c5a38625177d190e55e8add0466027c844436b80160dac51b8f3314ad0dae005836b0ca6291c5df436b957a2b74215836a8c731c34a798a268af7002c9488c44893f002c635865315c10da655a8b3b15be19f41b44127824e) (ReplayFast.packedGroup 6 0x28c41c3826312aa2a5a040c6e900121bf443c87c51836247c41e887b010228fc1664081801202045488a710a2a19e40de414982921ba425480090dfa21e43e282e51836247c08a9523064e008437c86e10ac2166c4eb8ee30a5e13f4210814b0dd2002437e88790faa20f443d86d50656086c38b886f1e1a17f464e83911ae1086e004821b00750cae54887f1150505260a484a90dd20024341944726510b3e2b28433053b1864366852a845753dca8d8902843706f4afb414980420b9460d86e90952002437e88790f8a04dc33c8149152228fc699414985ca008425481370dd2002437e8881107219e46c18d5b0a9a543c6f28c9d2b5a35c209bc6e900121bf443c87c51836247ca91804710ee1f3c1938e2311061fac4408839107a21ec0a4821b065628fc4d48d2b1a6604dc68c421b8f4202020a4c6e900121bf443d86d50e6e21e43e28c1b123e04544408839107a0d24353814904361d1c99884210a8615943028d072a36360a10dc6e900121bf443c87c506560d2443d86d50e6e247ca91804710ee1f3c1938e2311061fac4408839107a35246b68d7113b204de2a6813707ce172c0de822b0b9e0ee42d584230ef505265488a8306b606f2021c6ad0a3500860fb80430d060a7437484a900121bf443c82e50daa086c38b80211aa615240a48c1a80431a0c37480090dfa21e43e28a1711061fac440883910221f541d785531836548c1139457093e0b3c6468d4913920082167c4ff08aa400a10dc29d00861a0c37484a900121bf443b87cf10f22044172821b1aa6152480184212126306c6c48b2d2a4648ec93f82271ada325c30c8599032227fa10dc6830dd2002437e887910220b942a98c1b2a46377428f40438dd2002437e887910220a74172804304ae086a021cd530086360a10dc6e900121bf4440883910f220442a9844f13f2356c9c681150efe086c01095f6853b0b941678d3f075e1be446d829c859f0b942728d2b1a320b3c60d854d13561ba400486fd110220e443c87c5123e1dfc08a87112bae008464344e585ca306c1d788db025a1ba400486fd10f61b5412b873709ca150c9988d7c89cb002437e888110722a24b17945d0042363a254c2e519b5127e2a9850127e611566e58421085b176c30c4407812a024416e43f58cee570a1e1c4ab07850f6e3c98188879b34dc2a48d5e87874cbc5af8eff05de1ea21ddc6f902950ece5c492cf162d0e662e587570355052e465838702950d564c891d2802300445ef854d17c504de1dd813706a90e56a7f813e86b710843a34171895613320a4c3270291052e2cd850d0ac252340b8850903e2052a179c2f30df909ee386827a85e721e4176c6d52a690b9600482e48293204427f9003029221ba172c67502610a1628295ff118d04c6374870d0689029699d8009050a04c496780a4850b2adc1428af2859f19e469942cd9a662c4c134c231267504c6374933b0e8a09a467e412b826204ac4c8429d8b3e062400f8793086627b411e82cc852712ac8ab8814851b546c5d040c7a67a031a040c081152109ee33b884e844b0a4c11242778cfa2db212cc6db2a69095638a89fc84531b6c39e421d8aa6249a094c1290d150826373873a8143039405041638d3e058a0fdc54d16d507a601a85ae83cf1b6c78041c18e220e620dec6d70519064e0329332830719e413d4167839a20b20b1c717030504d618582ec824f03cc0e0411fab7e266208cc71112bd035e6ae89a081ab56fc4c340c7850a3272052c3b316d90206004873114e101ee340837a80ef00241a24069941a153c2aa8d1c80af07c4070403b8daa21b41a2883f0d421b9c374860518a500862cc88e5014a172c2d188d6803300640638c428033154c2a68c408023154c5da40098032049c004868102ae004409a401f886657d2008c01903c600243408127230a1874370800b0df20e1c00f83af0b3e058c347801102320f5c78d80208023002400c86810022007a010cead0075007e00c81e30df2002c1c380090d02049c8c2861d023e04641eb91f9003e0084346868f00760b2471892dd21464e7c034403ba3f21a0414f8df923ce079c02b80ef234e081c172803a804347e40f18465004a1a6c114920106320c7c71893e508ae136407090a3234e071c07481672012131c25f84932a82489a00fc00b0032078c08f83d700121a04093918502321be41c39177003e37e416790a323f203a415e91d900421a345be81c70c3a01dc8d3826d01aa12fc26a91f72a8247d203bc00b0032078c08f83d700121a04093918502321be41c3801f1bf20b3c85191f900421a3c346825f006e12cc034c4bf23ed007e010868f0d1a002c00c81e3023e0f5c0048681024e461408c86f9070e45dc8fc861d003e0c7c96e939f23ee02049a181e8803f0a7c8f381e700ae03bc13b91a7040e007a010c00b0032078c08f83d700121a04093918502321be41c391770d360084005801903c6047c1eb86f9070e00243408127230a04648fc920109b21a6c18f861d004a01ec06b934312c6469c85181c705e609b4104808901d20f0a010c319240245dc3409185004201a46d4807723ed047e00480190d02049c8c2800b004a0f3408f93e514be0dac19a80810489047e00c83cd063e0e9c38a80090dc21a04093802502c61a34756896303264d0c16e8293004a))) (q (ReplayFast.packedGroup 6 0x7842a982031779078660d86750e6903ae0f080eb0d210fee00495c281d7579c62782630042078400486e90dfa21e43e28327262a048407592cf05720c742c28dc507f50ae633a8a3c83c3009c35d82b900121ba437d887910220784afa42b9857200241a445eb82421eb214ec1210bd628fa137c24d045a027c83f4027803e189434180210b0a009c2a184df110e0a72013c0210c4a199c87a8585113a009c18e8ffb02da09ba013c0092bce18f437e8879004e09645a140278d7618940108009158e2afc27b8027158a07ec56143f98a420fe2312c6bb00121934af387310c4a19842a187230d121a7c372868a8d131bf443c87c5299e1aac1a246618d76189439880212bce19fc32680090dbe1a2437286d50f4a0d1443c887b1206155c39946258e620024330862516b21cdc0048701110220e497d85a300121cc431295c30e1a1c445b688852bf51cde004870110f21aec12c8ba08c4b1cc432686250e6d1cd600486d50e691cde36a873100121cd6380956310f11cce8638737178e4efc5fd47318d761cc433e89b10d76155caed47318d6e002438088811072546c35d95da8e471c8c2ab890306922d6a391cb610dd252441a481150e1e4cc45cb4625845a1892326c0092bce18f4326867f0e460d1438786ab0e1a4c5408a873126622c92398c70f0e1a045439989030e22002431e86fd10fe1fec35d80210dbe1cc2399c74716491cc6210852122722bac5788c3515dd1c8e00495e70c7a1bf443c86d50e4619d455b47238e2e5662326c64d0d9741e41a246bb84060082347cbef02ee2912345c34918c6155c61c468997b2155c60346658cca155c5e9466597e2153c5ea46619206570a32cc22d2a45193633e8aa08c872814a2245fbac1e1a52056c0ad286e17ea31cc67d2bde40c433a8b988c6b145caf742778cea09da319c09f170d189e0ae84a08c3f037425946059466027c55c460399b212ac66341e5ab8607941a243018d02032c18c830105fd18062808b188bfb539469545cb9aca36342a28d3c86db11241b645c3951629cc2a28a7e8b6703740cd45afaa42146a2d5cbaf0789143628688ec8b531b5c6dc45a78dce1b946ac458f8d4212a20f2c6e50dd207922c4c4251a0d160e1cd83dd03bf0e6c0ef92c88af74fac34a457581be545a297c71328c9031643990c12852210484a407180e21624297924508de48fa038c071018a4904238923c8a5f11ec234925288e740849198473245d147e4e582d68a1b109c2128d3489cb16342c987272aa50b5638982d489531b5ca93449f936a15244ea4481a9b6163222ccd911afe16946b444559b9e2192227c713213d10b604f958a84eb219470980bd885a09d42468481090e4092025c04b017a4362216c275085a120c23d9040885b40ac244924484eb09d4216847d08fe4112216d03d090a49a21ddcab90caa2ea21dcd3b10f050e4633f85f10c310b36166922286970d2c7ef43778b364b121b4c3690c42188c90a4369a356187c8db435b898e42b21a5d1ab08e646ba13ad2472482122c813426f84ea27147eb826f22e509d68d0827522b90cae31a93ea862f20bc3da42e5a3fa443c1a591b285c70aec6a142cf99f2226c67f409d813a18ca166d47f20290a363ee879d08ce1eaa115c3770455086e22c821b28f24042115d015243e11cc909421ba386119c805414b8b3614bc4a08b9311a21d2209bc505050a10442c840c78dce153479d403b8aae546c41b9280804300ec0108c72810311441a2403b8cea002436a870d10da21ec22886fc80430b9460d80092a46008411686e9064e4c54063803b14620484589403b85ca306c19380090dd24c5408a8081077600ea010c2e518360c9c00486e900424c5408a80c7010200ec37c8a3d0242052c5c240c783ee0202052c42d062d020604082e50042306c37480090dfa21e43e288830fd621dc3e787d5014a2dc49678afa81030b94010803b18361ba400486fd064e4c5408a88790f8a4cec113820f110220e4040867d0ce22e8451e8a7b170a0b3c35b85570519020617280210076306c37480090dfa0c9c98a811510f21f14107888110720d2404092cf018e04dc17280210076306c37480090dfa21e43e28327262a04541a48881107202040ded2cf146104de51f8b12818f1ba417280090dfa21e43e28c1b004200ec1939315022a220441c820f06920204967870f164a0b9460d832700121ba40109315022a00ec37e88790f8a220441c820f06920204967859726621d1c22585430842240c172802118361ba400486fd10f21f1499d822710fe1fec01d95e706d22cb461a8b1e81032e8451e95fb14f62e142cb844b045500ee37480090dfa21e43e2887b00420b9436a8c1b064e548c98a8115010207dc01d8a91147e34cc4eb80c71ae100ee19380090dd24c5408a86fd10f21f1436a941b147a28fc5c285610b36275c771852f2bf613f4210886f0bfa00ea063d5850e6d0206172802118360204ac280c7041e04da063d5850012548c37486fd11061fac43c87d50f8a031c00482e306910206172808119a1052637e887910f620f40de408185ca00845b880092836306a010c6e900121bf443c87c500420b9437c8c1b2a46089c0a48081043628fc62795e7070e2c4c13189551a71086e1728021029202040048c1b2a46089c37c8c4f2bce) (q (ReplayFast.packedGroup 6 0xada179c241018d04ae2ae812a85af1c3c59442d58d0a0bca15bc0090cf2045c11382d684af169c1a2423582da382a08bc355022e002c11a84b904ad045e08b8019144d095e08b80191abd08d600c8256845f10ac28d41f3845e0ada08bc35503e6002c1a482d506aa002c33c83890daa506c20e82f5029208d408a842108461d1ca2e834511121b9c42a8a81139e359c6a6811707850b5633c8a4f029210842138bdd05aa1c3c34f8c030dfa165c28291650e8e21e44408e870a8604543c48839073230321a4c35500160d24005867919ca0dea0f9c355069e0d540058c1b179207cc33c800b0daa1ebc1a295c308421a8c373854322ca2f145f7868f0b7907ce33c87af068a10ac0f9434f8cf23394005814905ea108408a83910e8e58a41a743918cf2002c1bdc14908562c5a1a4c679069205221aac0c70041052636a81490d421a7ca2142f58f5a1a7c355931485e719241cb41378b2e04da142c59705090bb62858702832f1b6ca71411d85ea04720c1c0cf032d052e36d8922818f002406341438a8626ea063c14305e600640a5805b1662095c063414b8032052c12b8ce48297289c6c3825706a9050e0fe837b0296060c0a1962f05da19e41a7cd7706890bb60a582ed0305050e2cd814283070dec1798073146a2c5c5a181211156060c1a7884486f7052c1798019167207f400c8257152a0dec176c6e10b362694176437b944e17ac69b40c7818e2c8a1aac0c71abd0d262158bec85e7006460a867915a2194c83c82d485db0eac340831d0cce16141bd91671b8a0ee43cd42d5a9820d1215ccf730b81052e00c814b05720b54ac2800b2836339455d42d782c6163c1a242d58032052c15c800b15a2218c0b195850daa4aeca438c1a857300640a58bab182a2ce4116800b06fe460a151d2752285052e00482a30032052a151c2b910c6006416a8163220a21e415142d590c6058cac2834916d10ae600c8c1518da19645d542a38dfa506c85a4229885618320a5cabb1672506c56841478aae4bea095d165029501a61d6852e80571c4ca26850513390066af3800d80d2051c09588990f26313c8e98683001a006415186c10d9e1b341d7802b028a23141be93e304510a8e8e986cf0d9a22645ca8792828f051c0344229a78e0b5a0f2c70f0e1a54746b641e18cea062ea88818a80d30784034801f0012530c37e887905da2e9a0f0c069003e19fc00494c30df6220441c81e503c2108430c83910bde08a415183448453517448e8228854719d426285cf1b1d0786a6186fb110220e40f0887f0ff60bcc6ce8d0f186a363a0f2c069003e00240f282a32c5e570c99284210b8a530c37d887f0ff621e43e285110d2219d46b38d9d1a1e328c247844927aa12f408a8eb70e16275c930924a83cb01a40f282a38cfe1864366871e83cb01a42cd86df1e1a55fc00494c303ca51741a241e580d210e42cd944d03ca0d52114c12f0e8d07960cc813683c3355ca8d8cf081d719d468c406980d2019c0754069a98604ac34180090dbe03ac37e887910ee1f540f081e500d20a8c1e782a105721a4468e8d3f0cbe08a20f2c3a705aa56c415141e181d61524a6180090dfa21e43e2812b0d06078403482a303ca1a4483b8a8083cb19d464640698dbe0b5424f87e100d1078607585492bea04ac34183a703ca0c2c627802b0dbe0b5400c832f2986003400486fd0546220c3f583ef07ca0ec40f0864287df19d465f40eb81d657d21e5c6750eb503ae00483cb29860024ad880ea879f19d464343cba986108437d88791022400c1e542298a0608a21e5ca81148e2fe20f2c1e505bd0ae66458bed1a4a542c53a412b801a04aa151d45d068a1b9454c8c170bd634ea095c67f0bf64da2075cf3b0e1a41e45aa8625153902b635b8344804f1b3409593b8801b07d400c8203004e02b48348433200e19c400683c72c5e019c1fd40ad804e007c00c800d004e4da41f983ef04060f1c1e7867f23a657d46278375015a03ac36686c10bde10dc51d8ec90b424af42e084e4801b579c00c837f0cfe474c627837500190a5e79b80aa804f009c10180a5aab6029467f426fabb6155c35b4027804e051e37c8188804f579c9b4831d0032009c33f837f028e0a5a130c67d0571051e1d283c72286537c96e8c2b03ba0dca013d369063a57d4137802725ae578c9b4961d07c200641a18321063606fc130814703360fdc1b98155236254248a391dd081647ea137d3690032450c9f495e30721079634c8ee683c31b048e940eb8dbe4d6c30a40ad8c561852052c54f1aad009e1bf80198df20064056802103c6029436f801900420eb433f852f18b6579c01380092be60792052c0a503c60082052c019014a1be405640a5abce19fc07581e1004e006410796290dd2002436a86fd03ca524443c95ef04ee0a8c40886390842144c05240eb804e006410786e9001257ac07541e180321664010871303a503ae5e48344804f006401383ad004102b600f8188804f19fc36f93bd0795006601380092bce0064aea80ad05e63122056c02101d6009c33f95e7189e098c00c81e1015a2c5c53a8b8904de34ea0f0c02103c203ae075858483c3009c00c95e72baa00245a5867d0d9503ae1f18ee72be900660f0802701d60084101801883c30784075800914ba189609090f1227e1bea0f0c0eb0042) (ReplayFast.packedGroup 6 0x1c2c0ce8227020617642ca859d042204140c78d4102421094535418f833a089c08185d90b3a1c2c13681031a221094082c19d0bb216542ce870b020a348c5428121043220642d741058e1e1c2ca03819d020617642ce8685031e080c0828d410242140420586750956213c44488730b7a1f9442a880507da0f9c33686b30999063e113859d043220640c7826d94e6339c1a087cb0f1a06c4319824b847a1e9c13a4219844e523a108c50d152635cc69a850102424dda0cec1030bb216542ce872b0e4e1c2c3428219042214340ce8a93182635cc69a8501024227d428d913b013220545d482dd10b20a0494a8d96833b1c2c2ec859d02060864108824b0a1a1654342826d159e300432a819d183509b638585d90b3a040c10c8211049614342ca872b0e4e1a14136865504621132136cb1514662c9c090850113ea08bc04c8605102a0b7442c866b1681092e5ed8d05160e240c5358ce70cf208c43db421182061c2c21d85d90b2a167439587270d0a253c9fb8aa50d3a4bbc95586c50de60ffc0a9940f02d215ec05e8cf103e2057c1ee835104220aac2c182bf17ba092c534804a849733c46858c3f1a1e33e42ee885e848b0aac108c2110d2508662ec872726a61c2c08185d90b2a167439395e70d0a1a74afa861508420c8c6e785db10ca352c5ed8a6b19ce33dc68681210a3619d414941038bb21c9c34e8219049617642ce824509be08040f882030206045c39587271ce2101c1448963088e1a34250891702d24e645a29225236609b48c042198bb2167412284df040207c41018103022e1cac3938219088e1a7473884a1080e258c0b4868d2732245c5a2922322fe09b48d842198bb21c9c10082030431092e2ec8595048a08e42ce82010406040c08b87270496086610c82898bb2167412284df03e2040c08b872b0e4e101c16f896309de1a34250891702d24e645a29213235609b48bd424b88ca171422385310ab6207c3f784e1123212840b48e8c848b07c42ec859d02061cac3938499040213bc122840712c603841818584848b080410182199ce21a72081c5d90b2a113c11c81f1089e2a3407d85d90b3a4ebc17e870b0b8a040c3848169281e0c74250410383e2080c2278a8d01f617642ce85950e561c74393870b020617149d782fd06164bc405f831d0942001c0b4815d02a23db40048b7d0d1a08641b982890762151c4c987c102e609143018105219d09161f587e50f12092a10cc05f07ba1bdc10c8245085e03549a891a3219a2a7a18ec29f08ca13bc24981a301c22df401694990746000c85990b721763e84269831c874713741d190ed22a2274482043a3897e498c932903b074624ba26ec03d008a3eba227ca8d0bb216749d782fd0932128c2778169040607c49788b7d13b50e8e26b84dd24bd0c7601f892e862f14f40c0406d8d0201b2146c5730b71092e54f8765183907ae1208ecb033f4c6c0cf931914722d5a0cfcb3726322ea201ac023089e067c1d18713004600d401b92d12a760a320cfc023089e15e432c8023089e1c5401b83170f06067c574824b0ca5067e011844f006e196418b87830e261b1c35f87150cbe1f8c0f587b515f21df43cb92d115da0aac1c6863f0c460c740cf828316f1197e32c8023089e1e6c1388b08862f1c6c6d493ef04bd092e36386bf049609c431f83170f351966011844f0eed194e60f8ae9049a31f2227c715010a0334996844e8c9b089c00c43998e3255e41a243818de60e041cc930c860f17b437894b7126e037c183845b29a509f6967830d04f918f618682b48c731bd436f8715002a0cbc747462f8012548a15ac22d056a1dc4ab7462d8ace253a2e1c23d01ad13ae7d48644883b08f411d803887871e842e14273a012469c13991fe866319fc34a916b09d656bc92d425b80d6023c26d939282932e0cab48be48053002409681f7029200a41e142258e2a0cc412d8224878704b4a2e8679028505262fb9585041e05242a193312c52050a0a4c5f72b0a10741e1870d028705240a195c28787306c67283c2883b10744d34299841e0a62315c34900411866a1c8694883315347ba4177874e30a41d583870f760ebc3958619105e1184992841908be033406e8c5d00464d440bb93431386451230ccc5518de30f42248ae30c9e0eac1c392128bfb089c08c45f38db624c229dc6490bba18a2270d36f0fde14ec27088f10edd08669b38218842320cc1084471891611c480c45eba99651122e7d1bd203e09cc91c45cda84a0d02240c599090106e627881b88b4f46ac27091b28a8f43dc9f082da896b151c5838b1516422ae427f84b4804f10cc01386128b37508cb01839a8b1f1b345cf89468b0b18b417f455d8e1e26e2289c67f052f1b7c1fe8713052d106672c90b908be10642c5433f845a0cfa285c67f254211ac44585f289cb1bd47d595e7030e017c50444cb8dce2fca229c453264a184a24fc62f004d123e25590b0889b143421d9188886f12ac8c64423968a19246cf441f8dae53d2205ca9b024234f21fdc60929d652f21f7c2312a510f96a1486ad1405031636b80c48787306c1198ab68783250c25b43bf8b9a08ba1dcc427083e0f021ccc32f078e132a062c0c50d4e1aa41df860a872f302c8438bea83ff036c0ff4391889a26321bdcb4f0bf90d5635f94c4869f00dca63434983ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4232002c4110092016402680050aca110a002c0f31d6627b400295af00b203cc9a184e91ad633b2026c05901e64d0c75984111db210f439f84ae809300f4022908d01ca013402e80492352124c050404982a6069402e841709ce053489680b32366073401e90c3020246c4024876b014e0c5a0a9c045211a039402680f326850176022908d01ca01340799343016646cc8d891ab0a62169c01e90c3029a44b408081a500ba46a48d785c702ce15cc8da823906d219040fb8d5081cb02cc07291b2816702cc01189388167410c8d484e9007a430c0a6912d0202011484691b101e64d0c0d280490ed6029c9cf8573030202cc0e4876d21fa053e0a88fde829b05348d9858719650536022908d036a01148468dc501c903a6079890c81cb46c401e90c31fbe00fc1ec91ae814310447d192d0808b46bc12291af031e03a420780e5236246bc01e90c3008a02848d985c709ae24bc7ef92d100a6124c7d140a181d205d420780f3029a025c34392d105860282074c0e5235e03a401e90c3008a12fc8d68411127246bc8d584d5236211bc8d985c7125e13ec7ef880909c2054487e40e5a35e091407280f3092e06fa072d1af01d23f7c26391a901ca1a1c3a58755097e20348d68097029e46ac26a84fb0b8a054c8d985bf24c2028689685730141054e2708274829f124441740e5a35e0d2c0ba818e814300f486181a702021d2c3a680a7272e060401e90c3034e03cc0e681cb2366469c274896912ca028202ec6631812012202ad3691002474a027c109235d00f602a803d2352013c8d7403da35e0174072814f007a05742508f0a829f0154079814e81cb015407980e5029f10448d68ee70421039628891ab02ba3f7c01e91b108de0394162908c80bb46bc072908d097e0172072c0f300aa39ba01ec03d235e03948d4852301ca46a402a80f31dce3c2c125908c807b15ac01e40e5809e015676c8ed7007a039484680f300aa1d820a6c90d1fbd02868ca80a1233d03960ae82192352069401e81b3225a06747ef85c5235e03948da413b83924dbc053879f1b564f3c17083bd06860e241ea91a681cb0724072848b0d0e12fc3a58755235a029c406929b0ae64e8426884fa80bb55048d6401180220e5a01ec16100ba189c01e405d80ba46cc276874080bb46bc26b81612362171c01e814d21fa053c02e84650275053e29981d126de20ac45485b1225a15cc0ea413b81da135c2e3880a80bb05747ef404f81e6054a01ec161007a46a402791af097646b42748740809f46cc8d8803d235205740a68fdf21fa120c2998cf0807b05848d8803d235646bc23782c6807b00f402e8e12807b045428891af05a646c401e82dd2356053c87e81dd009e3f7c07682d1081e0b9c0968bd514ce0b7c2ac881f10424dbc3a8813b0d0e4ab497581a885bf14cc16f42e785ba46ac168840f235e0b4c8d8803d0b8e0b7e72291b2809f00f4079804e83bb03cc23d848923523f7c02e8084829f0b4c8d891af03ba12240a78fde83bb0b4c8d891af007a0b748d582df2366171c096882f03b90b7e7259165258d07768d691b30cba33cc0ee898885bb0b4c8d891af08de00f4163c2c719e10b1616282c78a6a0672162c6870ea220843a5936f058a15648d685c72366053416182c721f900f61698627025a0b4c01e84a322ca371496889be807b04b416991af01e63b9c249908d007a42e40c7403d9fbe00f48d884570e820f648d942d38a460b468d491af01e604b40a9ce6f02a50b1623b82c4858f04ec89642c59d4e1a1a149c3e11fbe03b40458ed71db20a4c1f883fd234e467c17388ad0b6d0a4e02c80f305a6456c75982d1058e467c7fd91c123290a264b2869a84eb055487e426d89b2135c8db897f2365092e25f84112359091626391a88433131c8d74211897e4232079d1af01e642340c791af019a131cad791a8833b053487e4197858a3c520c7c4bf2359054e263908c821312ec8d64105858227ba081c71529ce4c7a05fc5010242065a036c6db0e221c643ec8119044e0834720830b050201b2054c6d90679015e1d582fe80970a4416d4027804e0622021c817008500b635b8c78800717642ca8cc50e1617642ce8595017e1c9c08b80a902a6041400193f7154a1a74395804b2932057c0a681d5040607c4016810900ae338c010868d0f2a50741b9400382a604142ec859d017e045c05481030f4e165438585c50f0a017c11c843d0006103c0c7800921ca43b47d784dd09aa24ba0c7c00321d612fc87441538bb2040c2ce80bf022e1e9c385815300be09d20a9c1030bb2167405f81170f4e02f2082c70b0bb2040c5ee8ce90b3a048453640bf8206067408287a702a6176439380bf0d3a0ffc9554153929e115405e40bf929e1764395872727ee2a9434e92ef2556054c36286f30af633c405f81f10b060f741224105831e1c2c08181050bee1434a03819d044e17642ca859d04320844303840a842319e469187f7042108be52d81211895086633c90fb043208bc356954b0c150866aac82119b7634f20c7c105033a089c2ec85950e1630045f5818f0a020efc60d4105833a040c2ec85950b3a1c2c0828c13149a30045f58bdb0a0210940c7913b04962d5a0c7c70b17d6040c5ed84250bb2165460085010e1e16745269407183619d425585bd111e069c40384cc820b) (q (ReplayFast.packedGroup 6 0x319ca91822700320772052c00901ca045409680a502e2306c0c581610285062e08a800905ea272433c850b1ab505c6072812d0012059c0b8870d01ca04540048675068a0bd426541718e1a039408a80090032089c0a1867503022fe20a1c54d0dce173460640e58a864cc40f2800902e207540eb822701ca062c0e886730286045a0ebc1d502e230342a1933103ca00240ee818083ab05c46068543266207940048019044e060403e81e082e3155c2a68cf108d615342ab8cf10a864cc40f2800901ca089c0ea40e581ca150c99881e50dc2002408b820f0a1e036421a839103e208940a1825681cb150c99881e5001203940b885570a9a33c408b822708d607560ea81d70301075660d952917e505c60728009181a326c08b82271b4e1f3444186fd0dce355a072c5432662079407281712b0a002402e814303aa2fcc58e8201845a2e3a0b8c0e50a86143c210933103ca002436a83af139a02640f8887300ba050c4028d5b02e235120f8c1d70a9a077633c836e83af19d433c8d5a81cb150c7b4859f2662079400480190226089c332818104de0ebcadd85090a0e03920eac18109960d120e8cab11a0d073ea2e800929aa0fd467041cd9b4e326a0bdc3271122247a021c12104620d040bd80430f95072e41e82310d5d072698985670cfe054c2b78b0908a6072433f86130d821c140b7809c839307248e986c1050d07262108543044e2b9458b8ad1269a400a05fc70f017d071e3d8891e82071c4c08141c38dce10620dac647077106ce19988c483531b841bb4003800624aa015c6e10055067633e84ce83270ab415790a0806b0f5c38980351bd1063e33a81818daa0e620bfc49b02ef0aec34e41758d061a72013c67f004d059e49e811680970e9c18c804a82c3089c08b415d884e19e432a8231293609a20aac94f02a719fc7d583df0922103c183900682a31f14134414f8bbe16a20a6c505255d04ee1e483d1004102a609080a8824f1094678411d8cfe1b04ae240abac2a1852051c32f0c850006000867f0dbe02ac2eb869d27ee047497882c91e1a1cb47ea80a2823b19fc055869d0bae0a5a051c331014502ae000867f0dbe04742e983610d3a1a5404b80ab07fa3ab41649620823b19fc0018694800319fc000856d26a5000633f8695024e080c0f88201023a000c2b5816b02da05542b095e727d619fc36f8019189e367c09d8f0d21c61e545a2857900020dcca3b824d02ed04ee00c92b31ce2313c00c95e721c63fec25a4127abce19fcac8879906c104762eb85d30005043e1138da70d21043610a955c821321d459c8bab045a3052080c19f1d5d03fea7c843a81e7037406680d3129103b606e80cd01be034c5fe40e988e611c491484792039039620e8018816705cc1d89450814f093400240a180be10fc2b1896680f31b34307852c80df0dec2e5406ba126401c1ef805f1c25019636d806e80bb002425c405992c64da2027d391108a1f3419d86ab06210136938830e808b2cbc6668d8d1746326431e8c0a807f367c8d1937d23fd00f606582fd2a5d001602691a9008a01748d78005235a12fc84684df1db2103c02c804f1fbe119401e90c3007e03b403c874d26820694264912d0202049428880a680bb46bc00291ad048600f4861804f1fbe00fc022840f08b646bc26884ed236601740bf91b080bb0114207845b29664c940aa804509da46cc0278fdf235e03b48db84d10c3a00f4861803f000a46b404790fd03a2019402e919f05d222b40c94065809e3f7c07691b7000a46b4047919512b20bbc1c9935680bb46dc02284ed2366013c7ef80ed0c3a019400291ad011e03cc02e811d234d017606e80df07ee3a2487082bd057e151ca808574809f0114074804e808b01140008151069501168d78001008a03b40a74045800a46b402291ab12321fe43aa8001007a430caca814e808b01148d78005235a12ec8d484bf09be4232022c00102aa01ac022908d235e016402e91a880d746ac8d88531236602847ef81f7235646c423b800103ae02cc000810d007a430c01f8005235a46ac204806b011e01148468091036a44b48d7810101da017403c91a90e96104c3978207007102ce2dc8045090206d484640a7824e110a050c151000343f48d7803d218603fc00291ad23561024035808f01e612fc25d908d2352016426f8eb3099206940e1912d0392028407680ef1fbe467c0b582bf059646c48ca915b0a6a00041058e268143072401e90c301fe46ac00291ad01421dcc9bd936104b6060417085772366076c4b084f1236e0ba4177919f057e4652050c1c9007a430c07f8005235a46ac26d806b011e582c3b78535236646c40ed816b1fbe0d2c01f8079052604ec3a5405d800a0422027d1a9009b00140274049962216e2002c0052352012404b80f3235e01347ef806501da51ac3a580a700ba02848d584e7082e46d40aa90fd0166038408781a3038e07648d9912d283e469c26b8893077a18da059c097009246bc02680a12356139c85c815521fa00148d48fdf28d61d3c06d91af1fbe03b403280f30166469c0e7899504da16d44c0919481670c2414440a1809209d426a804900ba00148d4804d1fbe51ac3a5936f0e9e03b403280f30ede46cc2ea85bf021e44b4170808b03924e4a02ec03d218603fc13a404d82d60122002c005008a) (ReplayFast.packedGroup 6 0x2e66018009017235d400c822728ba063c6be40b982b6522a046cb29017235fc32b808d1aea52d4601408d965202e46bf8657011a1c0444088390002546c6b740b9817202ec2b38d252c0a22cc0a983851aea01cc66440bb929e02e66bc80b91aea02ec62f889f1ade06d46a640bb965202e46ba8d791806054442384031a9902e66bc8b2908ca19fc989875f18be3534229836c811b02346bf854f1a9902365948543011a317c05c8d751a9a253c6bc8403108e054460140b99a9a152c0008d6e811b227c6b7854b1a9901ce6018b29011a300c0398d7e811b2ca40468cf9085202e462f96051af20fec6a640b982ba2ca2046c08d150e353427f81f703f24c142b78d6f18be1bc42a28d790c923e1c0a5408d9a9a048405c8d6f011a4e3411989df0d022e7205ccd4d09fe209462f842b053902de2b78cf8816323e409a82a722d9029e07b921f037e482c44e835a814b4c8c77a80a4811f0484046c6e30681022e62a80a7164102266d3914911fd021e36c871880ff293404f8b5680d311648e78d9e80cf01fc04380b710f2200c03381d71351019e03f8679011e022440193830fa601a438f806680d3021c045808f09fa14142c089d880cf01fc043806700d20f84010800913d2087404689a90e0221e43c487d50fa63c244e388b10a0a02ec05c408780fe019c0048087265d023602e806680ff2854033800900fe021e42b887b016901fe0588a0b1402019c03483e100421bd4004808f0112023436f85ed2bce01fc0ee8715065e021c1e091e3032e42ca0eec0670012023c046935d0662478a043c7130cfe17b40558fab2bce1b7c033806907c2008437a8009010e023c046832f082a04f4322821523c502c6047808d0bc619d4337406980d2019c00480b100d207744a5406980d228020eec23111dd01a6000806900ce022c4f089f30e72274a058c0b1142901a64c580670692031c5008009011e022436f83e30cfe01a46e883312165075e04792e0837700042d04127878e450c1d282e3297102e660d87b312e102de0338009016b017438040b1a90e4dd499740678162049c46680b1024e24840f2895100ce23ec044808d259e08b43e48769114d02c603381bb11e6019c0dd88bf03e2019c0dd80b1120e3c243c58813143a02d447b82b311fa52fc48040b580ce06ec0f88f090f164ba450e933b147e09a411388fd09c6242a058c1bb00ce287405880b9016a02dc000890b113e15b447b894f064e22fc50582690462192412686ed0bba1f243e188410e8621243e794c90c1209fc31483570e2e11b47678539029506ee47781f1011602240d6878d0fd2284a033c067117606ec045808f01122784411850313a506ee4a581bb12f60e9c0f881d713e63c240f9878b1366204c090938d13a5075e0dd897b074e287403381d70afe07720f9c57f25b907c603388ba8377019c0dd88ba83cb4c4c50e41bb9e121e1c9d181ba83bb16546fe406780ce2872081c1e907b5019e0fb8067041e040a0d4c18d0365040e033891b12f6022c046894b25fe23ba033c08f03520224081806703ca07c485841a983520224081808d03ca426c03381f08353077403381a903ca019c081808b011241ec0f8c9d313e616944f041e580ce16e20eec71503b9040e081892503bb0ebc3408405117252c4045808f13c226cc36c8efd25e6077444441bb8f66252a081c1bb02064d920d4d4e72a0e1f42081c08f0112023438a8713124a06a470381031c2d06a699c8924824f049c0d481e18ada24ea081d5070205075e3f989248353049c0f2857f141e049c997885d10b61f640f8891503ae07844ba89ad0e2a06a20f8d32f10ba1ee433988e9011202340f941e183c222d404580890f1a3d844a241e5800227ea0f0c1fd024d075e3d98944824f075c4f98a1d13c224ec2b3856f0a86022c04781e1133e049c97a41e18b4a140c1c2893b0ade159c0f08827103a150c4598a0b0a7e266a0f0c08b011e3bf4939899e83af022c0448a1d0dba24ec0eb8c0d0ade159c4de898f1a5e15fc03488af1ec24bdc49a41d783ae1b740f0857f00d222ea0f0c3a50afe4b744a589b31276150c045808902423d843c588130a3a4e342b7812683af075c4bd893b011602244a588bb0f661f5c3c685671ec226ca0eec6751429075e36e83ad0afe14ba033c5990e264d92014c2b7005219ec033927900ce30345fc8bed071e0c3a0ead263217612fc93441cd839a30320e8c67513d505060128097012a024c0a088c12435062e1048d6882e308b41188aa716921fd45c141678ffe3a14182849a82c3117c992943a828708c4100413190ca4c9405e407780ee029a052c4b30ea5020654c81211a7501de18294ad0801017603b805d001200040fb8d6702ce357a02ec0810a860294373800900ba1aaca2e90792b424c52052c67500ee19e40008d98810302942a48b55010219e402e4081814a15245aa80811a6619d402e40a59ace02040048861079a347433987af0a2a0bd2040c00100ef019c052862b010215340988d830e1a1b9c07280768263006411380a501021534633862f1819020607280a50012020462881311aa5020607280a50012155c678814323260794040414381ca0294315800918a604c46ad40e5814a18ac07285570a9a33c40a186751392142a0a1c6751ab503960528009181a))) (q (ReplayFast.packedGroup 6 0x14e00083a70022014c03486831a8e034c03040699862190427882b880c3004400080610d06351c06e894880a70e9c000868309da170415c80cf0d8a1b3c19b87932202061c2294011874e078c34180530c2a4404008804b00d2061c36286f10dea01bc207845b2966037c34d82bb0b0501be1c38021074e564c320868d06d62d143d388ac80d3014c008804b0d0618541d381e30002114c034802100de022c44580a302ee0e6c362835281470e1c2b88cdf0a6e367a037c1e300d215d49fe959080d3004402991010d06185438a80010dbe0cbc034806f1116104c20a958906ce0d7c0c4857102660de2037c3d3065e03643418615074e078c000841d00de0e840c68205063e50dc32882da80df1a0c0bb861480d30cbc341805302fe1852025c3a713da012c131832f0b35012e34180ab22020e9c4f6804b279643d41cd80d5081e0d92025c683015644044f680d90c7100460299101085e1a0c0558615035e0e9c4f681e30022125402580690b86060c180805906ba0f72034c04b00a60004950813c8097014c0088683074e440421780ab03c616b44b78793031a4b24148849512f900460299101085e1a0c0558615074e078c00885ad0f2625bc0c68177259100460299101085e4a8434180ab035e0e9c4f681e30002028c00885751716118c773804b07ba033c0c1896f037601a2008c05325421a0c05581af13da03643c9806f03760042037c19905f5004602980a30d06014c30a8227254200040f181c328ba00442d086d901b20cbc1d89101015606bc1d387150dbe01bc066830b06d6270475680c909e6002424881d4819b583417f406f865e0aec34d943700dd028e880842f01171a0c0558615074e035415d817480a71a0c36780cd093605dc36085ef019a03fc38a86df0bda1b34367849b0522014c10f808b288a0e9cac987930332028c083810b03c6000400f81bb08b20e1c60e82e5045e434a029c6cf0bda033407f86c10bde1c5436f86cd09360a4410f808b06a6014a045c1e30042028c2e1801880a7078c22f89ed00021a0c045823d0c36014c21c857110ca3442045cd9f08be0e9c08f80d706fa11641c3808b1e9a344207fc6cf019a51141d395930bde1c544f686830c96063411e8793093e186c0c481b701fd04ee00082ed0b4103360f181970aea4c4c06683a70d9e564c366818903521e4a066c19701ba078c066800104090326a2e8cdd02b24a8a034c2792b2603241e9813b04ce01a20cbc5ed0d06351a0acc6751b41038e36a962f2a66306a037c3a713ba14640d182050bd60f4c1ce401180020f0c00880e300dd04f636f85a11e1903de004805d2b8503b696793a5142503ae005815a81cf03b40ac405f8392108433f80eb01d2000402f957d04aa0ea41b1858305ae0c9436292ef0a8604f40cb86010dda196c2f18b4280bf072402f8e310cfe03ac074875f0002069407b82ab07520d8c2c194130d8a08fc977829f187e039c12682cf212221ac7f440f78cfe03ac07b822b02da21920e4c67f01d603a407b86130d8e1b3c0e4872b0736027415540e981ee075c0748b0883af03dc33f875f0002075c2cc85b90b9e03a416741d78efa072633f825d0bf5070e0e18879016a4c4c6a041c396aa34fc33a884f0db62fb20ddc3a70e2a06ec68a40b9846602e20dfc64d1b4d06d643c80b50c55022e1c3808a832f072456c4167868e06fc30b413d83922c2a075c8010646186a031c371111a09dcae1402b947a18945c24015907a0c54062867902121832003c02b09ca001c05a88790f8a17b400c82271b4e018c36f86f50476163c00a871d2a2a1b4a031c00b11a625cc02e8706802b006411d868300c6089c00380b510f21f14005858f002a1fcc02e8fab11163e2429187c10839018e37c802b031100562f686df0dea005436986d1064a2284296402b8bda00ac8808421000e006411d816700c602d443c87c5044e0cec19286b10d56369c36f86f51022002c36a884f00ba145c07583cf01b2000409e8d2f054207ec25e81c2805700ac00380b510f21f1400c822706761a9435886ab102201747d584210c6a2a22015c0b510f21f1400c8227000e0d0408a91850e4e112a003c5ed032e4a842f6819700321bd400580010cfe3eac6068665111602ac0c3802b000e571c2dc877724de48941ac82f0832f02d443d86d5032e19c483c886c832f02d443c881117f221845f690030842424a05dc0b510f21b54427870f017506062ab8d2e82cf08f400c40b5801602d20aec241022d056e0c0869f0d564e72033c06713e1054603393f882971ca430a95e70be20dd2045c08b1b3d04d61d28217073503de23093eb0af6037c066957a818b109c16c40b98cf60c4205bc233018902364f6867f04464cdc18c869680e702e46bf80b7011a33e403982ed1aea300c05d8c5f129e35e407b8b9d267a1f2442094af165103de05c8d7f011a33e403982ed1aea19e405b894f1af21774955893b1992300c05d8c5f0db61de464a8167165208c4324824d1dd612a2039c0b91afe02dc49d8cc91a4a01cc6ba80011a4a35bc6a68545026a03dc594413598061b6c974945d1afa19d443640f78176317c37780b91afe02dc49d8cc900e635d4601832726764b3c1138b9d0c22457c210945d0bb61d9a05bc0b91afe023405b40bb817235fc04681f919f1) (q (ReplayFast.packedGroup 6 0x2c8a030c5030dd60182047c427005902362588d62801f003c1354069801e14ba031c00f088901660078f7c80af003c89c403b801e1d72015cc1d06523292006d3e5058243d412f823f0196015a002c03b0df200b4000800d00d2062400480050056306c83c95c30cee018a015c00900d21c0443c87c500b2002406195c3011a29640de802a811b19dc5204085983609ec5ac4059948e0162031c6f9000a2d6202cc8790daa018c02c8bec80c7312413d8b5c80b321e43e283b2801b00ec046867f001a17b4af38fab00420024a258ef5048e084c02a81870d2a18c40078777005a1a7402c83f910c9003601d867f111600b400680210c32023c03183470c1e0272031c03b0cfe02340068021021a222c30c8009044e574c000802d0c2601543bb869d0616021409a962f00c6155c64d8c0d16622e9415a8d8e810b003c1f984ad010a1484911408f86421a62046c03b0df20012042c03b005a150c0468084807700840478349005a2ce401d8d86811f07f40478349144e002408b82272a46063c635408f86923052046c55100310216166831308ea12348064075843600b2026c67b0b7500f6214802c8047003c786401b9146121c98040158cf202ea007cb67001e005401e802d0dbe1b7400d80090775003e01e800f00460cac026402380ea00f435c86b5010a52dc6f5802325490216007803d27d601360268f62801f01d401e802d0dbe1b7400781291bd603e419180851eae008c22f8f6308d2243c7c2400f80ea00f436f86b90d6a1b7431d8fc1001e37ac004801b0482067c6de400f81f20214011800e80eb006c370803d0dba00b403a86df087602f42b88241011a02640b2819f03ee045a00ac6df053e090400a829f011b00f4016808f1efe389444e87e71bd6225c046408f807a00b436f86dd0012067c6ff8ec1113a244200ac6df053e005405382f7281d013601686df0dc23dfc2338932802b00f436f86e10876013401e86df0dba1b84286805d053e561400482f3015a02d443c8015144e570a026ceb9054e3be201ec03d0e4a1af4ac98091003a025401790712c42026c1bf801d012a00bc04890712c421b7ca1f80c7016100f607d804d011e013401e86dd160a028c00d8f071ce23bbc7e087911b3d028e00d80a4809b01340058f3502da0322026c03d009a15ac4c1404d809a108424e849902de002479a404d8dc21b7c3158d370dc21b7c31580fd08a21bfc43c8811014601346af40a38dc21b7c69790031a9d00f601e805d00123cd40b68f84807b00f4047c2030146033436f801b0dba067c36e86e11ad230746a0808f1b21033636e8a9e81471b7c36e801b033e0904101831b041e0a64ab28ea8807b00f407a95410dbe1b7400d8241033e3b0475e84bf1bfd00f60518b050d721ad4070803d0e42351a064c05d00123e12058c6df0dba090408040ad8dba0e1c36f8241014f042475740a58dbe1b740f540a389de0712046c47f1ead01062828040805b00b40468383011a4e1c016408d805a00d46838d0f0ce62f7461f83271206281cab640778c3a01da016cd11011a1b5448180a3005a02d2051cd110012240c61f86e901590236688808d1a0e1b544818005016a21e43e2884f0cea004460d81bf18fd0236688862b016a21e42fb86d5120617d2045c42b015101be11895d9065901ae05a88790daa213c38b870d01d6306a034c555030101862ee90d680a323e405880512139017e931926f0aee455202cc0a70455014e2cb850526463bd405285b3050900d60298a4b006a4b641c2811d0e09014e989867f02aa4da42fd8035806a1b041a940358d0618543f69313006a000402c80530022078c341910100be4c1437885191a8d017e0a6907325ae01acac8936901ce164c0ff819a806b016402980010b421a0c0f180532626017c00880351bf9017e982813b06a90166341805906aa106a02cd10105da015434192dd002227b40f180010a4214944a792ef02c20dd42dc86f307ae219458482ab059e173a029c01122024c4c02c894f2556014c217959112b605a42504053929e014a02cd3130ade054c029c05503c60f5c3418615011a1a7418c805f046e03a2003c01103c61b5401080b5003221ec113800710da03ac5e440078df200fc0008019044e004400280090daa016400380e52986014c446950280a702d40718878807f056400888c9000a27b4341803f00a6163c60e86db0e321f6465294ed02320454113915f0c361b3c360843913221f040a281730bd23c9c1d8828106fa052c28f40538022014a02cd62f016a006443c82270f8a213c3488da707960d02029cc1d2c5e32940ac8a9f0ec6350201fc1e300020a52002c9ed0d0600140828da90d350016034823d03c600441c38021009627b400086830dbe0f5c8d191fd23fe11640128103027200fc7d58053083a001424a83310b26065402c40058bda078c1c391ff000234440028167201209cc246848b165e238c57e4005870e47fc002831f00c2479a029c88b29d210bc09985930ae23b241bc403f87ae468c78d803f0dee0ce4029406983c600441c3802113da579c8af82630bde014e0028d9f07ae468c01f91ff12b6014a030c2711689014e31092008097076c000868301e61702008c001002221c402980610d9e0cdc3c9804a80c30e9c4f68001057213b4278857d0b35) (ReplayFast.packedGroup 6 0x1407b940700d603e4059886d1026040c0ae938d01c1040e07c810300d502ce002940700d603e40598103819a53b2059c0f701f2057464d886d00024ba4082834104620172053cda702ba0d02010c021023101ceab7822d0ee901960838010808f0684099404182e612940994013a6824e54a768119008e159419485110e2206947b48113024a13f4082801302fa4a24026828b194d00a636d822d0a820194014401b8bf2358a008c133127201ca002c01b004600140084023822e008a008c0a700820044082801d0ce603a40b3806a814f032402080530022041400e867301d21b5c059401b803605cc0088105003a03a4020806b014e033433986d70e321f3489e85bc814f0e9c38a807b0009006e00e801b002204141d380a7073d03ae08180eb2531059e066816681670334059416790d202ea066c0cd0169053e00e80e9029d059608287af0039056638780f7023a015a083c1070342187c9c240fd81fa0562019c033066a4b5410a81df24a9058e12482210535012e0188c110095058627e80090b4a23520aec05f024202120add29f0039025e04b813281a707dc031c20f00831c540318041023e04a400881050752006c1cf839d05021b4400e8133094a4b32020c01d0022041402086d7016a14040a5929e819b01ac09080528043034c066822d004102c608e80b082b3012c018875901ad055601a8b3882a7002408e8528829b053400c814115b9053656f813f18d1052e05e85a5018500b6237802c828f11fc0164145891600b20a0c64f005904fe32a802c827b11f4016413b890a00b209cc449005904de2a5802c826b15cc25b40738b1a01ca099c59100e504c60cc807282530644039411f8b3201ca08ec59700e5045e2ca8072821f1c4c039410b8dda4be2013c035004d03e633a801c816754dc059889481232c5c572809115a103ce08285dd01fe12a2038c49900e200b206acc0d19360bac08c40d1826200b204ac329064e0252053c28111c101a6346869a803701a400d81e307620044082912901aa00740748673112901a609f801b06160ec4008810503c600740748673041a032200dc1d903c61a043ca4005803a00fc082867322521c34436806d000a037460680690a0a165c6b0823101a1001601f9129003a1c34082867310e6210403685df000a00b400d854b2bc901b62d1888501f1001600e803f2252041433980410e1a21cc42087190f1e1594036801d2662459408a8421026e36ec0b981ab0009006e06e801b24cd01b607c80c300d301cc00e870d111e20a49eb404183c6007401f81050ce6010412a80c903c603cc035806d018d0106035801d007e041433980410e1a00acab68231019d010601f9129003a030c197804100e603e40bc403f807e0ebc0344005800a029a082c0051b3500ae002802a807f001401f407f800a01fa081c005031501160028044820300146cf40ff800a067a07ec0052bf103ee002842281f3001422c40f7800a232207ac0050ff903ce00291a281d700141f440e9800a4aca073c0052aa103960028a1e81c7001450c40e1800a323a06ec0051aa903660028bf681af001451940d5800a2f32069c00517d503460028b2e819f00145a240cd800a2e1a065c005176503260028cdc818f001465240c3800a35a205ec0051b2102ee0028c74816b00146a04095800a30a2042c005191101ae0028c1c80bf0014530405d800a2bd2029c005153d012e0028ab880630014567402f800a29fa014c00514b500860028b14803b00146d040198c8e00b2005c005000210ac6cd40098a0a01ca003c149024228da002c00503c6002c003802118ca006402e82270012306c446815b003a09da010c70d2afe03da00ec029041e001400580090cfe0064a9e810d026a13ac9b483f31ed9001e003800b000a078c05a88790f8a1b5400c8227024e369cb178277109d001e00281e3016a21e436a8084800b002c029801d000a008405a88790f8a001c0174005803a014c014800b00220014af595db2246048413040058042002c0088053016a00a448995ef0a1600b413780052bb6220441c81cf028d0076014800b003a0044107401d80161be40298021016a21e43e2801d00620ebc0348019021e0f3a018c913004e57ba00ec00b00a6008405a88790f8a0074017c01904ee1f6caf5401d801600a4029801d0df2062401080b510f21f4c40887c502061e4c00c8073044e07342a984410a2206cc0b98c932b96359a00ec511004202d443c88110012024c0178095003a00c404b80cf01a2074473389130882012c7ae8073028205b402f406991b6009a029c02100160064113806a805300040054005801600640028007289a14140f495ab08621072002c00b289a1be4013800b000200a4005801900a60014ace93fb22864c8c28285970c8a221402484f127a100a68c9800b80163054004805d0016357c37386fb10f209646cc40159b322eac64f8cd50c7a3052005c62b001602d443c8015044e02ea00ac0150052045c1d780688177058c20f40b18b1601ca014c2b7005202c43398bb0816306d436a80b12c5e213a014c1f7005102c646c85f702b902b633c8228814f536452640a5846a387a051c09b03ce428204ec4f70059026e15881b10f161e3497487e90682064c1f640998a020a92034c68100d1024651a829d09fe)))) (q (q (ReplayFast.packedGroup 6 0x1e046c04007800200640f0801f045a0bac0a18149000e52ac0b8838116c5001e00c801f000d00b601681e3048100b6000801904624b64016801f087645e2016c00125b2023a015c1e30482460a014c20303ea006400f81ee804f400ca5f803d145d009622e80748033000496c8001006a006400f8bed004a007c21d8c1500020e1478f893b0a8604fc33c83e480330004012801f070a24ec2a18ac315822b248018815108222cc56580190309009600f80c5022100864598000803f292c000401d803a051409e9028803b40fc09d9242802f117c03a400b80024aac0b4800100164bbc37887270d2a128427783c48017000497786f10e4e15ec00587270cd201c2009d18b232200b48c74011929e0002006d2ab0001002e00092ef0de20342002c03500030004002803f0015000600680c9000a00040058013023a002400e80af002201ac07380cb018602f402986db026e027404f80a51bc10046005811d0012005c00292a1003e17c42f780792b360044022401d8026002c08e8009002e009c00240178126025a009c0e70026032c3878005001600040a58063002e036406e802f0db6028c45181152602150c03e809c802f140c0028001029601ac36d815a8027001400580c700020394061806b0296009c28186db0382014a002c02b017a004c029800d020a19e400580c300521b5c00b80cb000a03dc063888925e63efc08e8009003a1594293401d8016003400b80cb000a031c0098053005602f406181050dae19e407b888925e63efc447878d005200740d581150aca054a00ec025020a19e40098053005602f400686d7002e032c00280f7111e1e3440380c70016030c44492f31f7e04740048421003a22540d3838b25fa01aa00ec1ad0082133200bc01300a6002c14f809f003a1c3c00b89af046a382c0af8152803b0a7c07f8013005602f402981050cf2038c01286d7111e22543c68807003a50340ce84f5004100ae0098053020a19e401480250dae002c095802b01ee031c44788950f1a00c406580ff013e03041c681ac806300a40058025020a1b5c33c812b005603dc42787e5072900ae006800501fe041433c8421029d004e069800b0052004c05e802b00d6031c07b81050cf24bf408c811501fe1ef41d786c900f5004e0698031018e00941da83b701ee041436b867911124bcc00580c301c600a42b2812d0bfe054c0b0806b0026157425384f902a100c606980f7004a041436b86791129009600680c880431b5c43988411eb203042a085a91b7603bc2f0828e803b014c065809f01fe003406481050dae108400b8541061a033a00bc00b0e1e047400480af046a149a006c2030016078c012800d006603fc120803100721c541d2801d00da005c0258021051a04740048049008e1b14367803b0371012e21b8064808f0e9415c868d14be01a4615839b07e62d9200bd541081a0d9400b4039806200348948057015203dc03580951a5a033a018c00d03c603fc018802500ae02a437a803906160a8c00e80f722521504946828300bd00e6012800d0016078c1208031006602a437a856506fe03c40288f4302c500c600581e3001a03fc082859f003a018c02b80a9006201ac063956f06520a0c3e4895700e6216426189e2806303dc005803100960174044800880670034014c105019e04fc0478164801b009433f800b03c6579c8c384e503123eac4d785ed00aa222c0ac80ab00ae02a4067800d1dea08fc0c3869500661b0c34695af008e052c14680770072401403f830b0051015e0f180e6808f0474023402583c6009201cc48f0039009601c800b0cfe056401280830d3900ce1d2805700660472041c00b0cfe222c0008077023a144a03bc01d026a052c14684ab24c900960008101001600940138077010657d492d86cd00f20944295408380161084219814101f901de0058025004e19fc4458001025e055c2f881411af603f2032c009016100e60f18101020a03d407480fb03c603ca008c03902620042022c11d00120192010c0db260d002e00580f903c6021c03b806300d601140108084808b01ac043807700c6002c02281e306fe0254041810f023e074c00e810501fe4d62041c06b010e01dc031804500160dfc04a80f7280e078c07c886d25d20cec11380ff23a6176c0754077819a002c0f180f900ee030c05a938d0a8a20641a687cd0d5601ac06594cf019d01de04380bc808b002c0f180a7048202cc03580a7044e501c07c80450016078c053944b0cfe0e9402b80cf024e02ec03b8101021a085c154869503be020a059c1f50015029e03580cf014e08b400580a983c6032a053c0a71d6203e406685f2814f021c07c80630232031a043c2030015011607b87190f9a029a005c06b008a021c00580b501f2501c388888f102e030c80185450179021e04380d3018d021e00580f9016a02a40294045816a01ac00580f901661f340228711010d02ce0008105016651bc06740b3801603e4022c0c70152034c029400b819202d4035800b01a603e40228681084210ac082861b0bfa031a022c00b01a603e4059804503ee03e406a404581a6000402240b38b8a018c07b8421016600acab640b3844e57d407f400b81f202cc05a800b017a01ac06580cd01c217cc051822d01ad038635580c3019e014c2a2833e8017002c05a40b3816a) (q (ReplayFast.packedGroup 5 0x42d5403b80161a0401c8c0d003e00ac3af8bed17862fe460b824d0a8a19248e64039807201040058037827e306c06287ae802f043c00b402d801600a200ec00b1ac60204a55400f803a49249358147208d002e007800a804b00ec127400b804a002c0168528800305a4000402f82de0002012c15f0001008601e85888003007c0004015802a357a00bc11f0091003633d80b680030084006802b001200bc0028025069e00340028001002d0096017800511ce099413180df006e380c012402f82d6003200ac5a5005d001e0038014800302840004049a6ca0002023c8250001011600381ec80834c14000403f8ad2000201cc6f1000100d60038cd480671744000402b8ade0002009c08d0001003e2b38000801300ac019800f146a002410782f8801300040078a3500722c5c00980091b69004e000800f146a00e458b8db50d86000401c8b170e06000401c8b170ace2c8c0158b310b4a0a340198abb15a204dc910838315ca0c9c0268154801f00040198039162e2c8c0158b310ace002c01f811502a614a414685a50d861b243688035129e4c140848241001e004a01fc00715fe2b440198abb01362292019c00700022d0c01a8b390ce61a0402d8039162e2c8c56886db00562cc457f8033112a0164159957c807705cc649812880732c8c0158b3109fe1514002805b2b1a2ce2015c005167219e456881f7005500c62b68000805700040158039162e10ac2b6930f012100ae51a802b00622c5a015c0010a860acc572802b129e2cfa015cb230056054c08a805b10d100e600082b315ca157c5918039022a054c015862d167d00e6000855f10d23cbc0af8e528067047400585432ac100c633c808a805f000401a8d87005e04fc598402f800200d46c3808f000200bc6ab8c0d006a361c2b382b3129e2cc46338d8b0396279409c824d108e14ea017c001181a00d46c38d2f007a2cc411880ad1086211440b87cd26760cec63386b10de60e0ca5d8516805b3e9400040298002007c6268bed00522c5c01a8d37027e33bc69f402980022fb400f8c4d0ade2c5c0038001197603b45c480290fca211c1f6830b006a253c3408d371a760b5434b402980520002015c70f00c100a63e28269006a34da013cacd0001007e9898000803319e4027400780020e140038b23000e007c58b80010052001c96c81f5003200d40134019805a001c0fa801910321f3451f8a34805300040168007003e078400c893b0a8600a4015402d800e2b9488b8000804f000400c893b0a86009a015d4dd1a5d001e00080350002078496c802103ea006400f802d222e078c003802b028205346b18a8f1a62) (ReplayFast.packedGroup 4 0x1404001958c804b00840018001001204fc05c83ef1761000e38780032c5d008e000802300120094118813f0ce6521c42287cd00dd00d600c80290002006400f8d9518e200241348231027e1f2442080ac80430084016400b801610ea014c00b1a7500960058d3e8047002c69b40218042000401180088043002c014801f152a31b4010801900020c9c14e825309fe150c0088d62804700f409f804307de2a7200cc005004a008c00c81f7152900960118019152a00646c3800b003234dc01285451abd009600580191a6e007c0008009004a1b6c00b8c6d0e1e071c1938123023600dc01a9571013100de12686ed0a021c3c28b865b101e20442f285e70f9e20d46f28066806b131426085c91abd008e00580290002048400480250032001400f8c6d0dda09340bd8045006a361c01180bf0bc6366201ac00b0052001409094ab1abd00960048019000a2eac00c8025000a000400f803518da0c341168005259e1f2454a8769085900d600c80050069009600f8009003200040028bab006a0424636933b049a09f43e1814125e61f3c02081f70216357c3628d870762009402240198002002411886490031000e00b88d88003002400080051829000600580370bee0004120803902122d6460b867b0bba192476684a8800300e401d803f0006))) (q (ReplayFast.packedGroup 2 0x1e0018033003200b436c8001000e0072004c02d0a86151400880191ac5001e0148007175a10ac00640078b8a00a400b870f003619e404c4003800a0084001800b001e083c0038008801f009c01a400b806a00440188021002e00d40018011001600bc1468015001d000e01180350022150c0108025002e) (q (ReplayFast.packedGroup 1 0x640028007000600a46ca8d8b0002011c0098c7109fe10ac14e81f71531001e00480070006001400c80331b29001e0018019000e007c015801118e1) (ReplayFast.packedGroup 0 0x30066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39100 : (runProg 6 (evenMask 217) (s39100,get4 s39100 0) p39100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h63 h64 h76 h80 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,Z6833,(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z802 76) 80),(R (R Z4691 u63 63) u127 127),(R Z7740 u28 28),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1654 u128 128),(R Z5395 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2572,Z6048,Z2572,Z2572⟩⟩,⟨⟨(R u76 Z182 76),Z3863,Z6947,(R u76 Z182 76)⟩,⟨Z1023,(R (R (R Z5028 u63 63) u107 107) u127 127),Z1023,Z1023⟩,⟨Z1832,(R (R Z5531 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6238,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4219 u107 107),Z7223,(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R Z5128 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5693,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6476 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z621,(R Z4436 u107 107),(R Z7528 u28 28),Z621⟩,⟨Z1427,Z5270,Z1427,Z1427⟩,⟨(R Z2320 u46 46),Z5838,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3445,(R (R Z6684 u104 104) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3729,(R Z6854 u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4904 u84 84),(R Z7763 u28 28),(R u65 Z854 65)⟩,⟨Z1712,(R Z5422 u107 107),Z1712,Z1712⟩,⟨Z2620,Z6090,Z2620,Z2620⟩⟩,⟨⟨Z268,(R Z4060 u90 90),Z6986,Z268⟩,⟨Z1077,(R (R Z5057 u84 84) u90 90),Z1077,Z1077⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5580 u63 63) u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2939 57),Z6284,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,(R Z4263 u90 90),(R Z7290 u116 116),Z459⟩,⟨(R u120 Z1228 120),(R (R Z5163 u84 84) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2173,(R Z5764 u117 117),Z2173,Z2173⟩,⟨(R u126 Z3204 126),(R Z6542 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z650,(R Z4556 u107 107),Z7584,Z650⟩,⟨Z1498,(R Z5294 u117 117),Z1498,Z1498⟩,⟨(R Z2396 u102 102),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3506,(R Z6729 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R (R Z6876 u104 104) u116 116),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4936 u63 63) u127 127),(R Z7808 u104 104),(R (R Z912 u84 84) u90 90)⟩,⟨Z1762,(R Z5464 u107 107),Z1762,Z1762⟩,⟨(R Z2664 u116 116),(R Z6132 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4124 u84 84),Z7091,(R u7 Z316 7)⟩,⟨Z1106,(R (R Z5078 u84 84) u90 90),Z1106,Z1106⟩,⟨(R u38 Z1930 38),(R Z5623 u107 107),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z2955 121),(R Z6382 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,(R (R Z4299 u90 90) u117 117),(R Z7338 u104 104),Z519⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5188 u84 84) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2213,(R (R Z5788 u63 63) u127 127),Z2213,Z2213⟩,⟨Z3328,Z6586,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z692 80),(R Z4598 u107 107),Z7614,(R u80 Z692 80)⟩,⟨Z1574,(R (R Z5323 u90 90) u117 117),Z1574,Z1574⟩,⟨(R (R Z2452 u107 107) u127 127),Z5977,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3550,Z6767,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,Z3820,Z6897,Z87⟩,⟨(R Z966 u84 84),Z4977,Z7837,(R Z966 u84 84)⟩,⟨(R Z1816 u107 107),Z5488,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2731,Z6182,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z333 71),(R Z4168 u84 84),(R Z7153 u104 104),(R u71 Z333 71)⟩,⟨Z1129,(R (R Z5098 u84 84) u117 117),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z5665,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6428,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4364,Z7501,(R u80 (R u76 Z585 76) 80)⟩,⟨Z1375,Z5215,Z1375,Z1375⟩,⟨(R u76 Z2281 76),(R (R Z5807 u107 107) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3384,Z6644,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4647 u63 63) u127 127),(R Z7671 u116 116),(R u71 Z746 71)⟩,⟨Z1606,(R Z5374 u90 90),Z1606,Z1606⟩,⟨(R u57 Z2516 57),(R Z6012 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3613,Z6809,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R Z6839 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z4706 u63 63) u127 127),(R Z7744 u28 28),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R (R Z5399 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2584,(R Z6062 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,Z6955,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5036,Z1044,Z1044⟩,⟨Z1836,Z5549,Z1836,Z1836⟩,⟨(R (R Z2849 u56 56) u63 63),Z6252,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R Z7246 u116 116),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z5700,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6488 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z628,(R (R Z4466 u63 63) u127 127),(R Z7544 u116 116),Z628⟩,⟨Z1447,(R (R Z5276 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2339,(R Z5843 u117 117),Z2339,Z2339⟩,⟨Z3452,(R Z6696 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z6860,(R u65 Z26 65)⟩,⟨Z869,(R Z4909 u84 84),(R Z7777 u104 104),Z869⟩,⟨Z1726,Z5429,Z1726,Z1726⟩,⟨Z2637,Z6098,Z2637,Z2637⟩⟩,⟨⟨(R Z295 u102 102),(R Z4086 u107 107),(R (R Z6996 u28 28) u104 104),(R Z295 u102 102)⟩,⟨Z1083,(R Z5061 u84 84),Z1083,Z1083⟩,⟨(R u38 Z1877 38),Z5591,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u57 Z2943 57),Z6354,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4276 u90 90),Z7316,(R u76 Z470 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2185,Z5769,Z2185,Z2185⟩,⟨(R u126 Z3208 126),(R (R Z6550 u28 28) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4575 u117 117),(R Z7589 u28 28),(R (R Z673 u16 16) u30 30)⟩,⟨(R u126 Z1536 126),Z5301,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2405,Z5918,Z2405,Z2405⟩,⟨Z3521,(R Z6743 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,Z6884,(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4946 u90 90),(R Z7815 u116 116),(R (R Z916 u84 84) u90 90)⟩,⟨Z1773,(R Z5469 u117 117),Z1773,Z1773⟩,⟨Z2670,Z6142,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z320 71),(R Z4131 u84 84),(R Z7116 u116 116),(R u71 Z320 71)⟩,⟨Z1113,(R (R Z5082 u84 84) u90 90),Z1113,Z1113⟩,⟨(R (R u38 Z1945 38) u46 46),(R (R Z5631 u63 63) u127 127),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u121 Z2959 121),Z6392,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z531,(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7359 u28 28),Z531⟩,⟨Z1355,(R Z5194 u90 90),Z1355,Z1355⟩,⟨Z2245,(R (R Z5792 u107 107) u117 117),Z2245,Z2245⟩,⟨Z3341,Z6600,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4608 u107 107) u117 117),Z7622,(R u7 Z716 7)⟩,⟨Z1581,(R (R Z5336 u90 90) u117 117),Z1581,Z1581⟩,⟨(R (R Z2475 u46 46) u64 64),Z5984,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3568,Z6773,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,Z6905,(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z4996,(R (R Z7844 u104 104) u116 116),Z971⟩,⟨Z1820,Z5494,Z1820,Z1820⟩,⟨Z2740,(R Z6194 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z338 7),(R Z4183 u84 84),Z7159,(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5103 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R (R Z5671 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6440,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4384,Z7508,(R u80 (R u76 Z589 76) 80)⟩,⟨Z1381,(R (R Z5221 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2285,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2285,Z2285⟩,⟨Z3390,Z6652,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4659 u117 117),(R Z7693 u28 28),(R u80 (R u76 Z785 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5378 u90 90) u117 117),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6020,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3618,Z6815,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R (R Z6843 u28 28) u104 104),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R Z4716 u117 117),(R Z7751 u28 28),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),(R (R Z5404 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6074,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,Z6968,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z5043 u117 117),Z1051,Z1051⟩,⟨Z1846,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1846,Z1846⟩,⟨(R (R Z2877 u117 117) u127 127),Z6262,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4239 u117 117),Z7258,(R u65 Z431 65)⟩,⟨Z1203,(R Z5152 u84 84),Z1203,Z1203⟩,⟨Z2136,(R (R Z5707 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6512,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z635,Z4492,Z7561,Z635⟩,⟨(R Z1470 u30 30),(R (R Z5281 u107 107) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2346,(R (R Z5852 u63 63) u127 127),Z2346,Z2346⟩,⟨Z3489,Z6713,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z6865,(R u65 Z30 65)⟩,⟨Z879,(R (R Z4917 u84 84) u117 117),(R Z7785 u116 116),Z879⟩,⟨Z1746,(R (R Z5442 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2656,Z6108,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z302 7),(R Z4107 u117 117),Z7024,(R u7 Z302 7)⟩,⟨Z1092,(R Z5066 u84 84),Z1092,Z1092⟩,⟨Z1908,Z5609,Z1908,Z1908⟩,⟨(R u57 Z2947 57),(R Z6363 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,(R Z4283 u90 90),Z7325,Z484⟩,⟨(R u121 Z1276 121),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z5774,Z2194,Z2194⟩,⟨Z3318,(R Z6558 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4586 u63 63) u127 127),(R Z7593 u28 28),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1553,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1553,Z1553⟩,⟨Z2423,Z5956,Z2423,Z2423⟩,⟨Z3527,Z6752,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,Z6889,(R u65 Z64 65)⟩,⟨Z938,Z4954,(R Z7823 u104 104),Z938⟩,⟨Z1790,(R Z5474 u107 107),Z1790,Z1790⟩,⟨Z2680,Z6154,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z325 71),(R Z4150 u84 84),(R Z7133 u28 28),(R u71 Z325 71)⟩,⟨Z1118,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1118,Z1118⟩,⟨Z1977,(R Z5639 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4319,(R (R Z7390 u104 104) u116 116),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1361,(R Z5201 u90 90),Z1361,Z1361⟩,⟨Z2253,(R Z5797 u107 107),Z2253,Z2253⟩,⟨Z3355,(R Z6610 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4618 u63 63) u107 107) u127 127),Z7631,(R u7 Z723 7)⟩,⟨Z1590,(R Z5353 u90 90),Z1590,Z1590⟩,⟨Z2481,Z5996,Z2481,Z2481⟩,⟨Z3574,(R Z6796 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,Z6920,(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,(R Z5017 u117 117),(R Z7852 u116 116),Z977⟩,⟨Z1824,(R (R Z5502 u63 63) u127 127),Z1824,Z1824⟩,⟨Z2772,Z6212,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7176,(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5110 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z6452,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4407 u117 117),Z7516,(R u76 Z596 76)⟩,⟨Z1387,(R Z5243 u117 117),Z1387,Z1387⟩,⟨(R Z2289 u107 107),(R Z5824 u117 117),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3422,Z6660,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z4670 u63 63) u127 127),(R Z7728 u116 116),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u80 Z1635 80),(R (R Z5383 u90 90) u107 107),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2542 121),Z6030,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z6820,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,Z6849,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R Z4729 u63 63) u127 127),(R Z7755 u28 28),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z6082 u104 104),Z2611,Z2611⟩⟩,⟨⟨Z247,Z3966,Z6978,Z247⟩,⟨(R Z1073 u117 117),(R (R Z5050 u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5570,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6274 u104 104),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨Z447,(R (R Z4250 u63 63) u127 127),(R Z7276 u116 116),Z447⟩,⟨(R u120 Z1212 120),(R (R Z5157 u84 84) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2159 u46 46),(R (R Z5757 u107 107) u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6534 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z644,(R (R Z4510 u63 63) u127 127),Z7572,Z644⟩,⟨Z1487,(R Z5288 u117 117),Z1487,Z1487⟩,⟨(R u126 Z2384 126),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,Z6719,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z6871,(R u65 Z34 65)⟩,⟨Z887,(R Z4928 u107 107),(R Z7794 u116 116),Z887⟩,⟨Z1758,Z5449,Z1758,Z1758⟩,⟨(R Z2660 u116 116),Z6122,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4118 u63 63) u127 127),Z7031,(R u7 Z310 7)⟩,⟨(R Z1102 u30 30),(R Z5071 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1923 u117 117),Z5615,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2951 121),Z6370,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4288 u90 90),(R Z7333 u28 28),(R Z514 u12 12)⟩,⟨(R Z1282 u90 90),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,(R Z5779 u117 117),Z2204,Z2204⟩,⟨Z3323,(R Z6566 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z683,(R Z4592 u107 107),Z7598,Z683⟩,⟨Z1558,(R (R Z5318 u90 90) u107 107),Z1558,Z1558⟩,⟨(R (R Z2448 u107 107) u127 127),Z5964,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3534,Z6758,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,Z6893,(R u65 Z68 65)⟩,⟨Z943,(R Z4962 u117 117),(R Z7830 u116 116),Z943⟩,⟨Z1803,Z5482,Z1803,Z1803⟩,⟨(R Z2689 u56 56),Z6168,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4160 u84 84),Z7146,(R u71 Z329 71)⟩,⟨Z1125,(R (R Z5093 u84 84) u107 107),Z1125,Z1125⟩,⟨(R u7 Z1987 7),(R Z5648 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4336 u107 107),Z7490,(R u76 Z581 76)⟩,⟨Z1369,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1369,Z1369⟩,⟨(R Z2264 u12 12),(R Z5802 u107 107),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3375,Z6632,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4635 u117 117),(R Z7643 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1602 u127 127),(R Z5358 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6002,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3596,(R Z6804 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3859,Z6926,(R Z163 u12 12)⟩,⟨Z986,(R Z5022 u107 107),Z986,Z986⟩,⟨Z1828,(R Z5517 u117 117),Z1828,Z1828⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6224,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4196,(R Z7186 u116 116),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z5119 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u38 Z2045 38),(R (R Z5686 u63 63) u127 127),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3071,Z6462,Z3071,Z3071⟩⟩,⟨⟨Z612,(R (R Z4418 u63 63) u127 127),(R Z7523 u28 28),Z612⟩,⟨Z1391,Z5253,Z1391,Z1391⟩,⟨Z2313,(R (R Z5831 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3428,(R Z6674 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z798 80),(R Z4680 u117 117),(R (R Z7736 u28 28) u104 104),(R u80 Z798 80)⟩,⟨Z1643,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1643,Z1643⟩,⟨Z2561,Z6036,Z2561,Z2561⟩,⟨Z3651,Z6826,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,Z6835,(R u1 Z4 1)⟩,⟨(R u80 (R u76 Z803 76) 80),(R (R Z4692 u63 63) u127 127),(R Z7741 u28 28),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1659,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1659,Z1659⟩,⟨Z2576,Z6052,Z2576,Z2576⟩⟩,⟨⟨(R u76 Z185 76),Z3864,(R Z6949 u28 28),(R u76 Z185 76)⟩,⟨Z1032,(R Z5032 u117 117),Z1032,Z1032⟩,⟨Z1833,(R Z5542 u107 107),Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z6240,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4223,Z7224,(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5132 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z5694 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6478,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z623,Z4440,(R (R Z7529 u28 28) u116 116),Z623⟩,⟨(R u76 Z1430 76),Z5271,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2330,(R Z5839 u117 117),Z2330,Z2330⟩,⟨Z3446,(R Z6688 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3733,Z6856,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z4905 u84 84) u90 90),(R (R Z7764 u28 28) u116 116),(R u65 Z856 65)⟩,⟨(R u38 Z1718 38),Z5423,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2623,Z6092,Z2623,Z2623⟩⟩,⟨⟨Z287,Z4064,(R Z6992 u28 28),Z287⟩,⟨Z1079,(R Z5058 u84 84),Z1079,Z1079⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2940 57),(R Z6288 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z460,(R Z4266 u90 90),Z7308,Z460⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2177,Z5766,Z2177,Z2177⟩,⟨(R u126 Z3205 126),(R Z6543 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z651,Z4560,Z7585,Z651⟩,⟨Z1499,Z5296,Z1499,Z1499⟩,⟨Z2401,Z5883,Z2401,Z2401⟩,⟨Z3512,(R Z6738 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,Z6878,(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R Z4937 u90 90),(R Z7809 u104 104),(R Z913 u84 84)⟩,⟨(R Z1763 u102 102),Z5466,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2665,Z6134,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4125 u84 84) u90 90),(R Z7097 u28 28),(R u7 Z317 7)⟩,⟨Z1107,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1107,Z1107⟩,⟨(R u38 Z1931 38),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2956 121),(R Z6384 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4300 u90 90) u117 117),(R Z7353 u28 28),(R u76 Z520 76)⟩,⟨Z1341,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1341,Z1341⟩,⟨Z2242,(R Z5789 u107 107),Z2242,Z2242⟩,⟨Z3331,Z6592,Z3331,Z3331⟩⟩,⟨⟨(R u80 Z693 80),(R Z4600 u107 107),Z7615,(R u80 Z693 80)⟩,⟨(R Z1578 u63 63),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2453 u107 107) u127 127),Z5978,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3563,Z6770,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3821,Z6898,Z88⟩,⟨(R Z967 u84 84),Z4989,(R Z7838 u116 116),(R Z967 u84 84)⟩,⟨(R Z1817 u107 107),Z5489,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2732,Z6184,Z2732,Z2732⟩⟩,⟨⟨Z334,(R Z4170 u84 84),Z7154,Z334⟩,⟨(R u7 Z1132 7),(R Z5100 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5666,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z6432 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4366 u63 63) u127 127),(R Z7502 u28 28),(R u76 Z586 76)⟩,⟨Z1376,Z5216,Z1376,Z1376⟩,⟨Z2282,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2282,Z2282⟩,⟨Z3385,(R Z6646 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4648 u63 63) u127 127),(R Z7676 u116 116),(R u71 Z748 71)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5375 u90 90),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u57 Z2518 57),Z6014,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z6811,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R Z6840 u28 28),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),(R (R Z4707 u63 63) u127 127),(R (R Z7746 u28 28) u116 116),(R u1 Z817 1)⟩,⟨(R u1 Z1677 1),(R Z5401 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2585,(R Z6063 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,Z6959,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5040,Z1046,Z1046⟩,⟨Z1837,(R (R Z5550 u63 63) u127 127),Z1837,Z1837⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6254 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4231,(R Z7251 u28 28),(R u65 Z424 65)⟩,⟨Z1182,(R (R Z5148 u84 84) u107 107),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R Z5701 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3124,Z6492,Z3124,Z3124⟩⟩,⟨⟨Z629,(R (R Z4467 u63 63) u127 127),Z7549,Z629⟩,⟨Z1459,(R Z5277 u107 107),Z1459,Z1459⟩,⟨Z2342,(R (R Z5846 u63 63) u127 127),Z2342,Z2342⟩,⟨Z3454,(R Z6702 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R Z6861 u116 116),(R u65 Z27 65)⟩,⟨Z873,(R (R Z4912 u84 84) u107 107),Z7778,Z873⟩,⟨(R u38 Z1729 38),(R (R Z5430 u63 63) u127 127),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2651,Z6102,Z2651,Z2651⟩⟩,⟨⟨(R Z296 u102 102),(R Z4088 u107 107),(R Z6997 u28 28),(R Z296 u102 102)⟩,⟨Z1086,(R Z5063 u84 84),Z1086,Z1086⟩,⟨(R u38 Z1879 38),Z5596,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z2944 57),Z6356,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z473,(R (R Z4278 u90 90) u107 107),Z7320,Z473⟩,⟨(R u57 Z1245 57),(R Z5172 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2186,(R Z5770 u117 117),Z2186,Z2186⟩,⟨(R u126 Z3209 126),(R (R Z6552 u28 28) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4576 u117 117),(R Z7590 u28 28),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R (R Z5302 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2406,Z5930,Z2406,Z2406⟩,⟨Z3522,Z6744,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,Z6885,(R u1 Z45 1)⟩,⟨Z917,(R (R Z4948 u90 90) u117 117),Z7819,Z917⟩,⟨Z1787,Z5471,Z1787,Z1787⟩,⟨Z2674,Z6144,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),(R Z4132 u84 84),(R Z7126 u116 116),(R u71 Z321 71)⟩,⟨Z1114,(R (R Z5083 u84 84) u90 90),Z1114,Z1114⟩,⟨(R (R u38 Z1948 38) u46 46),Z5632,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u121 Z2960 121),(R Z6394 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R Z7360 u28 28) u116 116),(R Z545 u107 107)⟩,⟨Z1358,(R Z5198 u90 90),Z1358,Z1358⟩,⟨Z2247,(R Z5794 u107 107),Z2247,Z2247⟩,⟨Z3351,Z6602,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R Z4614 u107 107),Z7627,(R u7 Z719 7)⟩,⟨Z1582,(R Z5342 u90 90),Z1582,Z1582⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5988,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3569,Z6776,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R Z6915 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z5000,(R (R Z7846 u104 104) u116 116),Z973⟩,⟨Z1821,(R Z5495 u117 117),Z1821,Z1821⟩,⟨Z2741,(R Z6196 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z340 7),(R Z4184 u84 84),(R Z7163 u104 104),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R (R Z5106 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z5673 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R Z6443 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4388 u107 107),(R Z7510 u116 116),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1384,Z5229,Z1384,Z1384⟩,⟨(R u76 Z2286 76),Z5817,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3412,(R Z6654 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u80 Z787 80),(R Z4660 u117 117),(R (R Z7695 u28 28) u116 116),(R u80 Z787 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5380 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2525 57),(R Z6022 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3619,(R Z6816 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R Z6844 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R Z7752 u28 28) u116 116),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5406 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),Z6076,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,(R Z6972 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,Z5045,Z1054,Z1054⟩,⟨Z1848,Z5560,Z1848,Z1848⟩,⟨(R u120 Z2908 120),Z6264,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z436,(R Z4240 u117 117),Z7261,Z436⟩,⟨(R Z1205 u56 56),(R (R Z5153 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2145,(R Z5754 u107 107),Z2145,Z2145⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6516 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z637,(R Z4499 u117 117),(R Z7562 u116 116),Z637⟩,⟨(R Z1472 u30 30),(R Z5283 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2347,Z5855,Z2347,Z2347⟩,⟨Z3491,Z6714,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,Z6866,(R u65 Z31 65)⟩,⟨Z882,(R Z4919 u84 84),(R (R Z7789 u104 104) u116 116),Z882⟩,⟨Z1752,(R Z5445 u107 107),Z1752,Z1752⟩,⟨Z2657,Z6114,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),(R Z4108 u117 117),(R Z7025 u116 116),(R u7 Z304 7)⟩,⟨Z1095,(R Z5067 u84 84),Z1095,Z1095⟩,⟨(R (R Z1920 u102 102) u117 117),Z5610,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2948 57),(R Z6364 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4284 u90 90),Z7326,(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),(R Z5178 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,(R Z5775 u117 117),Z2196,Z2196⟩,⟨Z3319,(R Z6560 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4587 u63 63) u127 127),(R Z7594 u28 28),(R u80 Z679 80)⟩,⟨Z1554,(R (R Z5312 u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2425 u63 63),Z5958,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3530,Z6755,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,Z6890,(R u65 Z65 65)⟩,⟨Z940,Z4956,(R (R Z7825 u104 104) u116 116),Z940⟩,⟨Z1791,(R Z5475 u107 107),Z1791,Z1791⟩,⟨Z2681,Z6155,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z326 71),(R Z4152 u84 84),(R Z7134 u28 28),(R u71 Z326 71)⟩,⟨Z1121,(R Z5088 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z5641,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),Z6404,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4322,Z7392,(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1363 u28 28),(R Z5202 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,(R (R Z5798 u107 107) u117 117),Z2254,Z2254⟩,⟨Z3357,Z6614,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7633 u28 28),(R u7 Z725 7)⟩,⟨Z1591,(R (R Z5354 u90 90) u107 107),Z1591,Z1591⟩,⟨(R u80 Z2484 80),Z5998,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3589,Z6799,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,Z6921,(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z5019,Z980,Z980⟩,⟨Z1825,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1825,Z1825⟩,⟨(R u62 Z2777 62),(R Z6214 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4191 u90 90),(R Z7178 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1148 7),(R (R Z5111 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2024 u104 104),Z5680,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3048 121),(R Z6454 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,(R Z4408 u117 117),Z7518,Z599⟩,⟨Z1388,(R Z5249 u107 107),Z1388,Z1388⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨Z3424,Z6664,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z4671 u63 63) u127 127),(R Z7733 u28 28),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1637,(R (R Z5384 u90 90) u107 107),Z1637,Z1637⟩,⟨(R u121 Z2547 121),Z6031,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z6821,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z6850,(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z4730 u63 63) u127 127),(R (R Z7757 u28 28) u116 116),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u116 116),(R Z6084 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z261,(R Z4050 u84 84),Z6979,Z261⟩,⟨(R Z1074 u117 117),(R Z5052 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1866 u104 104),(R (R Z5571 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6276 u104 104),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z450,(R (R Z4251 u63 63) u127 127),(R Z7281 u116 116),Z450⟩,⟨(R u120 Z1217 120),(R (R Z5158 u84 84) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2161 u46 46),(R Z5759 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3197 126),(R Z6536 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z646,(R (R Z4511 u63 63) u127 127),Z7575,Z646⟩,⟨Z1495,Z5290,Z1495,Z1495⟩,⟨(R u126 Z2386 126),(R (R Z5862 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,Z6722,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z6872 u116 116),Z35⟩,⟨Z897,Z4931,(R Z7798 u104 104),Z897⟩,⟨(R Z1759 u102 102),(R Z5450 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2661 u116 116),Z6124,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4119 u63 63) u127 127),(R Z7032 u116 116),(R u7 Z312 7)⟩,⟨Z1103,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1103,Z1103⟩,⟨(R u38 Z1925 38),(R (R Z5616 u63 63) u127 127),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2952 121),Z6374,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4291 u90 90),Z7334,(R Z515 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5183 u84 84) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2207,(R (R Z5782 u63 63) u127 127),Z2207,Z2207⟩,⟨Z3324,Z6576,Z3324,Z3324⟩⟩,⟨⟨Z687,(R Z4594 u107 107),Z7599,Z687⟩,⟨Z1559,(R Z5319 u90 90),Z1559,Z1559⟩,⟨(R Z2449 u107 107),Z5968,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3545,(R Z6759 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3808,Z6894,(R u65 Z69 65)⟩,⟨Z958,Z4964,Z7831,Z958⟩,⟨(R Z1813 u107 107),(R Z5484 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2722,Z6172,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z330 71),(R Z4164 u84 84),(R Z7147 u104 104),(R u71 Z330 71)⟩,⟨Z1126,(R Z5095 u84 84),Z1126,Z1126⟩,⟨(R u7 Z1990 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6416,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z582 76),Z4340,(R Z7491 u28 28),(R u76 Z582 76)⟩,⟨Z1372,Z5210,Z1372,Z1372⟩,⟨(R Z2267 u12 12),(R (R Z5803 u107 107) u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3376,(R Z6634 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4636 u117 117),(R Z7646 u28 28),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1603 u127 127),(R Z5361 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2507,Z6004,Z2507,Z2507⟩,⟨Z3609,Z6806,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z164,Z3860,Z6929,Z164⟩,⟨Z989,(R Z5023 u107 107),Z989,Z989⟩,⟨Z1829,(R (R Z5520 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u62 Z2790 62),(R Z6226 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4203,Z7203,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1163 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2055 u56 56),(R Z5689 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3092 u64 64),Z6464,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4419 u63 63) u127 127),(R Z7524 u28 28),Z615⟩,⟨Z1392,(R Z5254 u117 117),Z1392,Z1392⟩,⟨(R Z2316 u46 46),(R Z5833 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3430,(R Z6678 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z799 80),Z4687,(R Z7737 u28 28),(R u80 Z799 80)⟩,⟨(R u80 Z1644 80),(R Z5390 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2563,Z6038,Z2563,Z2563⟩,⟨Z3656,(R Z6829 u28 28),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,Z6836,(R u1 Z5 1)⟩,⟨(R u80 Z808 80),(R Z4696 u117 117),(R Z7742 u28 28),(R u80 Z808 80)⟩,⟨(R u1 Z1663 1),(R Z5397 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6054,Z2581,Z2581⟩⟩,⟨⟨(R Z190 u84 84),Z3866,Z6950,(R Z190 u84 84)⟩,⟨Z1038,Z5034,Z1038,Z1038⟩,⟨Z1834,Z5544,Z1834,Z1834⟩,⟨Z2825,Z6244,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R Z7228 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R Z5133 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z5696,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6480,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z625,Z4448,(R Z7530 u28 28),Z625⟩,⟨(R u76 Z1439 76),(R Z5273 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2334,Z5841,Z2334,Z2334⟩,⟨Z3447,(R Z6694 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3735,(R Z6858 u104 104),(R u65 Z24 65)⟩,⟨Z859,(R Z4906 u84 84),(R (R Z7766 u28 28) u116 116),Z859⟩,⟨(R u38 Z1723 38),Z5425,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2632,(R Z6094 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z290,Z4072,(R Z6993 u28 28),Z290⟩,⟨Z1080,(R Z5059 u84 84),Z1080,Z1080⟩,⟨Z1871,(R (R Z5586 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6292,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4267 u90 90),Z7309,(R Z462 u12 12)⟩,⟨Z1235,(R (R Z5168 u84 84) u117 117),Z1235,Z1235⟩,⟨Z2180,(R (R Z5767 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u126 Z3206 126),(R Z6546 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z652,Z4562,(R Z7586 u116 116),Z652⟩,⟨(R u126 Z1530 126),(R (R Z5297 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2402,Z5890,Z2402,Z2402⟩,⟨Z3517,Z6740,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R Z6879 u116 116),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4943 u90 90) u107 107),(R (R Z7810 u104 104) u116 116),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1764 u102 102),Z5467,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2668,Z6136,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4126 u84 84) u90 90),Z7109,(R u71 Z318 71)⟩,⟨Z1108,(R (R Z5080 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u38 Z1936 38),(R Z5628 u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z2957 121),Z6386,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4307 u90 90),(R (R Z7357 u28 28) u104 104),(R u76 Z522 76)⟩,⟨Z1352,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1352,Z1352⟩,⟨Z2243,(R Z5790 u107 107),Z2243,Z2243⟩,⟨Z3333,(R Z6594 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z703,(R Z4602 u107 107),(R Z7616 u116 116),Z703⟩,⟨(R Z1579 u63 63),(R (R Z5331 u90 90) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2454,Z5980,Z2454,Z2454⟩,⟨Z3564,Z6771,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R Z6899 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z4990 u63 63) u127 127),(R Z7840 u116 116),(R Z968 u84 84)⟩,⟨Z1818,(R Z5490 u117 117),Z1818,Z1818⟩,⟨Z2735,Z6188,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),(R Z4172 u84 84),(R Z7156 u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5667,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z6434,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4368 u63 63) u127 127),Z7503,(R u76 Z587 76)⟩,⟨Z1378,(R Z5218 u117 117),Z1378,Z1378⟩,⟨(R u76 Z2283 76),(R (R Z5812 u107 107) u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3386,(R Z6648 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),Z4649,(R Z7683 u116 116),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5376 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6016,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3615,Z6812,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R Z6841 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z4708 u63 63) u127 127),(R (R Z7749 u28 28) u104 104),(R u1 Z823 1)⟩,⟨(R u1 Z1678 1),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2586,Z6068,Z2586,Z2586⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R Z6961 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R (R Z5041 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1838,(R (R Z5555 u107 107) u117 117),Z1838,Z1838⟩,⟨(R u120 Z2857 120),(R Z6256 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4232,(R Z7253 u28 28),(R u65 Z428 65)⟩,⟨Z1193,(R Z5150 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2128 121),(R Z5703 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6496 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z631,(R (R Z4468 u63 63) u127 127),Z7554,Z631⟩,⟨Z1461,(R Z5278 u107 107),Z1461,Z1461⟩,⟨Z2344,(R Z5848 u117 117),Z2344,Z2344⟩,⟨Z3456,(R Z6704 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,Z6863,(R u65 Z28 65)⟩,⟨Z875,(R Z4914 u84 84),Z7779,Z875⟩,⟨Z1740,Z5431,Z1740,Z1740⟩,⟨Z2652,Z6104,Z2652,Z2652⟩⟩,⟨⟨(R Z297 u102 102),Z4092,(R (R Z6999 u28 28) u116 116),(R Z297 u102 102)⟩,⟨Z1088,(R (R Z5064 u84 84) u107 107),Z1088,Z1088⟩,⟨Z1888,(R (R Z5597 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2945 57),Z6360,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4279 u90 90) u107 107),(R Z7322 u28 28),(R u76 Z479 76)⟩,⟨(R u57 Z1248 57),(R (R Z5174 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z5772,Z2187,Z2187⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6554 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4583,(R Z7591 u28 28),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1542 126),(R (R Z5306 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2408,Z5942,Z2408,Z2408⟩,⟨Z3524,Z6745,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,Z6887,(R u65 Z62 65)⟩,⟨Z926,(R Z4950 u90 90),(R Z7821 u116 116),Z926⟩,⟨Z1788,(R (R Z5472 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2675,Z6146,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z322 71),(R Z4139 u84 84),(R Z7128 u28 28),(R u71 Z322 71)⟩,⟨Z1115,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1115,Z1115⟩,⟨(R (R u38 Z1949 38) u46 46),Z5636,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u121 Z2961 121),(R Z6395 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z4312 u63 63) u90 90) u127 127),Z7367,(R u80 (R u76 Z573 76) 80)⟩,⟨Z1359,(R (R Z5199 u90 90) u107 107),Z1359,Z1359⟩,⟨Z2248,(R (R (R Z5795 u63 63) u107 107) u127 127),Z2248,Z2248⟩,⟨Z3352,Z6604,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R Z4616 u107 107),(R Z7628 u116 116),(R u7 Z720 7)⟩,⟨Z1584,(R Z5350 u90 90),Z1584,Z1584⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5990 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3570,Z6793,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,Z6918,(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R (R Z5001 u63 63) u127 127),(R (R Z7848 u104 104) u116 116),Z974⟩,⟨Z1822,(R (R Z5498 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2743,Z6200,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7165 u104 104) u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5107 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R (R Z5676 u107 107) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z6446,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4392,(R Z7512 u28 28),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1385,(R Z5231 u117 117),Z1385,Z1385⟩,⟨(R u76 Z2287 76),(R Z5819 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3413,(R Z6656 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z788 80),Z4666,(R Z7716 u116 116),(R u80 Z788 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6024 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z6817,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R (R Z6846 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7753 u28 28),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u116 116),Z6078,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,Z6973,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R (R Z5046 u63 63) u127 127),Z1070,Z1070⟩,⟨Z1853,(R (R Z5565 u63 63) u127 127),Z1853,Z1853⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6268,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z440,Z4247,Z7262,Z440⟩,⟨(R Z1206 u56 56),(R Z5155 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2151,(R Z5755 u107 107),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6524,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z638,Z4506,(R Z7568 u28 28),Z638⟩,⟨Z1475,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1475,Z1475⟩,⟨(R u126 Z2377 126),(R (R Z5856 u63 63) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3495,Z6715,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z6867 u116 116),(R u65 Z32 65)⟩,⟨Z884,(R (R (R Z4920 u63 63) u84 84) u127 127),Z7791,Z884⟩,⟨Z1753,Z5447,Z1753,Z1753⟩,⟨Z2658,Z6118,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z308 7),Z4115,Z7026,(R u7 Z308 7)⟩,⟨(R Z1098 u30 30),(R Z5068 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5612,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2949 121),Z6366,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,(R Z4286 u90 90),Z7329,Z493⟩,⟨(R u121 Z1279 121),(R (R Z5179 u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z5777,Z2198,Z2198⟩,⟨Z3321,(R (R Z6562 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4588 u63 63) u127 127),(R (R Z7595 u28 28) u116 116),(R u80 Z680 80)⟩,⟨Z1555,(R Z5315 u90 90),Z1555,Z1555⟩,⟨(R Z2427 u63 63),Z5960,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3531,Z6756,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R Z6891 u28 28),(R u65 Z66 65)⟩,⟨Z941,(R Z4957 u107 107),Z7827,Z941⟩,⟨Z1794,(R Z5479 u107 107),Z1794,Z1794⟩,⟨Z2682,(R Z6162 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4154 u84 84) u107 107),(R Z7143 u116 116),(R u71 Z327 71)⟩,⟨Z1123,(R Z5090 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1984 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6408,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4332,(R Z7393 u116 116),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1364 u28 28),(R (R Z5204 u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2256,(R Z5800 u107 107),Z2256,Z2256⟩,⟨Z3359,Z6620,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4620 u63 63) u107 107) u127 127),Z7634,(R u80 (R u71 Z733 71) 80)⟩,⟨Z1600,(R Z5356 u90 90),Z1600,Z1600⟩,⟨(R u80 Z2487 80),Z6000,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3591,Z6800,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z6922 u28 28),Z141⟩,⟨Z982,(R (R Z5020 u63 63) u127 127),Z982,Z982⟩,⟨Z1826,(R (R Z5508 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6216 u104 104),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4192 u90 90),Z7179,(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z5113 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u38 Z2032 38),(R Z5683 u117 117),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u121 Z3059 121),(R Z6456 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z603,Z4415,(R Z7520 u116 116),Z603⟩,⟨Z1389,Z5251,Z1389,Z1389⟩,⟨Z2308,(R (R Z5827 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3425,(R Z6668 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z4672 u63 63) u127 127),(R Z7734 u28 28),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u80 Z1638 80),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2548 121),Z6032,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z6822,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R Z6851 u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R Z4731 u63 63) u127 127),(R (R Z7759 u28 28) u104 104),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6086,Z2613,Z2613⟩⟩,⟨⟨(R u38 Z265 38),(R Z4052 u84 84),(R Z6982 u28 28),(R u38 Z265 38)⟩,⟨(R Z1075 u117 117),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5573 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6278,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z457,(R (R Z4252 u63 63) u127 127),(R (R Z7285 u104 104) u116 116),Z457⟩,⟨(R u120 Z1223 120),(R (R Z5159 u84 84) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2162 u46 46),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3198 126),(R Z6538 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z647,(R Z4554 u107 107),(R Z7576 u116 116),Z647⟩,⟨Z1496,(R (R Z5291 u63 63) u127 127),Z1496,Z1496⟩,⟨(R u126 Z2390 126),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z6724,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R Z6874 u104 104),(R u1 Z36 1)⟩,⟨Z909,(R Z4933 u117 117),Z7799,Z909⟩,⟨(R Z1760 u102 102),Z5452,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2662 u116 116),Z6128,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4120 u63 63) u127 127),(R Z7051 u116 116),(R u7 Z314 7)⟩,⟨Z1104,(R (R Z5073 u84 84) u90 90),Z1104,Z1104⟩,⟨(R u38 Z1927 38),(R Z5617 u107 107),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u121 Z2953 121),Z6378,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4292 u90 90),Z7335,(R Z517 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5185 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2208,(R Z5784 u117 117),Z2208,Z2208⟩,⟨Z3325,Z6580,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z689 80),(R Z4595 u107 107),Z7602,(R u80 Z689 80)⟩,⟨Z1564,(R Z5320 u90 90),Z1564,Z1564⟩,⟨(R (R Z2450 u107 107) u127 127),Z5974,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3546,Z6761,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3809,Z6895,(R u65 Z70 65)⟩,⟨Z961,(R (R Z4965 u63 63) u127 127),(R Z7832 u116 116),Z961⟩,⟨Z1814,Z5486,Z1814,Z1814⟩,⟨Z2723,Z6178,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z331 71),(R Z4165 u84 84),Z7148,(R u71 Z331 71)⟩,⟨Z1127,(R Z5096 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1992 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6422,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4352,Z7497,(R u80 (R u76 Z583 76) 80)⟩,⟨Z1373,Z5212,Z1373,Z1373⟩,⟨Z2279,(R Z5805 u107 107),Z2279,Z2279⟩,⟨Z3378,(R Z6636 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),Z4644,(R Z7648 u28 28),(R u71 Z742 71)⟩,⟨(R Z1604 u127 127),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2509 57),Z6008,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z6807,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3861,Z6931,(R Z165 u12 12)⟩,⟨(R Z992 u28 28),(R (R Z5025 u107 107) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1830,Z5527,Z1830,Z1830⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6228 u116 116),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z387,Z4215,(R Z7217 u28 28),Z387⟩,⟨(R u71 Z1165 71),(R Z5125 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5691,Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),Z6468,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4420 u63 63) u127 127),(R Z7525 u28 28),Z618⟩,⟨Z1393,(R (R Z5257 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2318 u46 46),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3441,(R Z6680 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z800 80),Z4688,(R Z7738 u28 28),(R u80 Z800 80)⟩,⟨(R u80 Z1646 80),(R Z5391 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2567,Z6040,Z2567,Z2567⟩,⟨Z3658,Z6830,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R Z6837 u116 116),(R u1 Z6 1)⟩,⟨Z811,Z4704,(R (R Z7743 u28 28) u104 104),Z811⟩,⟨(R u1 Z1666 1),(R Z5398 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,Z6056,Z2582,Z2582⟩⟩,⟨⟨Z194,Z3868,Z6953,Z194⟩,⟨Z1041,(R (R Z5035 u63 63) u127 127),Z1041,Z1041⟩,⟨Z1835,(R Z5547 u117 117),Z1835,Z1835⟩,⟨(R Z2848 u56 56),Z6248,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R Z7236 u116 116),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z5136 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R (R Z5697 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u128 128),Z6484,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z626,Z4464,Z7535,Z626⟩,⟨(R (R Z1442 u84 84) u90 90),Z5275,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,(R (R Z5842 u63 63) u127 127),Z2336,Z2336⟩,⟨Z3451,(R Z6695 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,Z6859,(R u65 Z25 65)⟩,⟨Z864,(R Z4907 u84 84),Z7770,Z864⟩,⟨(R u38 Z1724 38),(R Z5427 u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2635,(R Z6096 u116 116),Z2635,Z2635⟩⟩,⟨⟨Z294,Z4084,(R Z6995 u28 28),Z294⟩,⟨Z1082,(R Z5060 u84 84),Z1082,Z1082⟩,⟨(R u38 Z1873 38),Z5588,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z2942 57),Z6352,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4275 u90 90),Z7314,(R u76 Z467 76)⟩,⟨(R u57 Z1239 57),(R Z5170 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,Z5768,Z2183,Z2183⟩,⟨(R u126 Z3207 126),(R Z6548 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,Z4564,(R Z7588 u28 28),Z657⟩,⟨(R u126 Z1535 126),(R Z5299 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2403,Z5906,Z2403,Z2403⟩,⟨Z3519,Z6741,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R Z6881 u116 116),(R u1 Z43 1)⟩,⟨(R Z915 u90 90),(R Z4945 u90 90),(R Z7813 u116 116),(R Z915 u90 90)⟩,⟨Z1765,Z5468,Z1765,Z1765⟩,⟨Z2669,Z6138,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),(R Z4130 u84 84),Z7114,(R u71 Z319 71)⟩,⟨Z1112,(R (R Z5081 u84 84) u90 90),Z1112,Z1112⟩,⟨(R u38 Z1937 38),Z5630,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2958 121),Z6390,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4308 u90 90),(R Z7358 u28 28),(R u76 Z525 76)⟩,⟨Z1353,(R Z5193 u90 90),Z1353,Z1353⟩,⟨Z2244,(R Z5791 u107 107),Z2244,Z2244⟩,⟨Z3337,(R Z6596 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z705,(R (R Z4607 u107 107) u117 117),(R Z7621 u116 116),Z705⟩,⟨Z1580,(R Z5333 u90 90),Z1580,Z1580⟩,⟨Z2459,Z5982,Z2459,Z2459⟩,⟨Z3566,Z6772,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,Z6900,(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z4995,(R Z7842 u116 116),Z969⟩,⟨Z1819,(R (R Z5493 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2738,Z6192,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4176 u84 84) u117 117),(R Z7158 u104 104),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5102 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z5670,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z6436,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4376,Z7506,(R u76 Z588 76)⟩,⟨Z1379,Z5220,Z1379,Z1379⟩,⟨(R u76 Z2284 76),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3388,Z6650,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),Z4651,(R Z7688 u28 28),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5377 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6018,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3616,Z6814,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R Z6842 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R Z4715 u117 117),(R Z7750 u28 28),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),(R Z5403 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z6070,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,Z6965,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z5042,Z1049,Z1049⟩,⟨Z1839,(R Z5557 u107 107),Z1839,Z1839⟩,⟨(R u120 Z2858 120),Z6260,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4236,(R Z7254 u28 28),(R u65 Z430 65)⟩,⟨Z1194,(R Z5151 u84 84),Z1194,Z1194⟩,⟨(R Z2131 u107 107),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6500,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z632,Z4487,(R Z7558 u104 104),Z632⟩,⟨(R Z1469 u30 30),(R Z5279 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2345,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2345,Z2345⟩,⟨Z3458,Z6708,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R Z6864 u104 104),(R u65 Z29 65)⟩,⟨Z877,(R Z4915 u84 84),(R Z7780 u116 116),Z877⟩,⟨Z1741,Z5433,Z1741,Z1741⟩,⟨Z2655,Z6106,Z2655,Z2655⟩⟩,⟨⟨(R Z298 u102 102),Z4095,(R Z7020 u116 116),(R Z298 u102 102)⟩,⟨Z1089,(R Z5065 u84 84),Z1089,Z1089⟩,⟨Z1897,(R Z5608 u107 107),Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R Z6362 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4280 u90 90) u107 107),Z7323,(R u76 Z481 76)⟩,⟨(R u121 Z1274 121),(R Z5176 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2188,(R (R Z5773 u63 63) u127 127),Z2188,Z2188⟩,⟨Z3317,(R Z6555 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4584,(R (R Z7592 u28 28) u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5308 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2412,Z5954,Z2412,Z2412⟩,⟨Z3525,(R Z6746 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,Z6888,(R u65 Z63 65)⟩,⟨Z935,(R (R (R Z4951 u63 63) u90 90) u127 127),Z7822,Z935⟩,⟨Z1789,(R Z5473 u107 107),Z1789,Z1789⟩,⟨Z2676,(R Z6150 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z324 71),(R Z4144 u84 84),(R Z7131 u28 28),(R u71 Z324 71)⟩,⟨Z1116,(R (R Z5086 u84 84) u90 90),Z1116,Z1116⟩,⟨(R (R u38 Z1950 38) u46 46),(R (R Z5637 u63 63) u127 127),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u121 Z2962 121),(R Z6396 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4316,(R Z7381 u116 116),(R u76 Z574 76)⟩,⟨Z1360,(R Z5200 u90 90),Z1360,Z1360⟩,⟨Z2250,(R Z5796 u107 107),Z2250,Z2250⟩,⟨Z3353,Z6606,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4617 u63 63) u107 107) u127 127),(R Z7630 u116 116),(R u7 Z722 7)⟩,⟨Z1585,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1585,Z1585⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5992 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3572,Z6795,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,Z6919,(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z5014,(R Z7849 u116 116),Z976⟩,⟨Z1823,Z5501,Z1823,Z1823⟩,⟨Z2744,Z6208,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4187 u63 63) u84 84) u127 127),Z7175,(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),(R Z5108 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z5678 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),Z6448,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4404,Z7513,(R u76 Z592 76)⟩,⟨Z1386,Z5241,Z1386,Z1386⟩,⟨(R u76 Z2288 76),(R (R Z5822 u63 63) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3415,Z6658,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z4669 u63 63) u127 127),(R Z7721 u116 116),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1634,(R (R Z5382 u90 90) u107 107),Z1634,Z1634⟩,⟨(R u121 Z2541 121),Z6029,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z6818,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,Z6848,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z7754 u28 28) u104 104),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u116 116),Z6080,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,Z6976,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5047 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1859,(R Z5568 u117 117),Z1859,Z1859⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6272,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z446,Z4248,Z7275,Z446⟩,⟨(R Z1207 u56 56),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2157 u46 46),(R Z5756 u107 107),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 Z3181 62),(R Z6526 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z641,Z4508,Z7569,Z641⟩,⟨Z1484,Z5285,Z1484,Z1484⟩,⟨(R u126 Z2380 126),(R Z5858 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,Z6718,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,Z6868,(R u65 Z33 65)⟩,⟨Z885,(R Z4921 u90 90),(R Z7792 u116 116),Z885⟩,⟨Z1754,Z5448,Z1754,Z1754⟩,⟨Z2659,Z6120,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),Z4116,(R (R Z7029 u104 104) u116 116),(R u7 Z309 7)⟩,⟨(R Z1101 u30 30),(R (R Z5069 u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5613 u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2950 121),Z6368,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z512,(R Z4287 u90 90),Z7332,Z512⟩,⟨(R u121 Z1280 121),(R Z5181 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,(R (R Z5778 u63 63) u127 127),Z2202,Z2202⟩,⟨Z3322,(R (R Z6564 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z682 80),(R Z4590 u107 107),(R Z7596 u28 28),(R u80 Z682 80)⟩,⟨Z1556,(R Z5317 u90 90),Z1556,Z1556⟩,⟨Z2429,Z5962,Z2429,Z2429⟩,⟨Z3533,Z6757,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,Z6892,(R u65 Z67 65)⟩,⟨Z942,Z4960,(R Z7828 u116 116),Z942⟩,⟨Z1797,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1797,Z1797⟩,⟨Z2686,(R Z6164 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4156 u84 84) u107 107),Z7145,(R u71 Z328 71)⟩,⟨Z1124,(R Z5092 u84 84),Z1124,Z1124⟩,⟨(R u7 Z1986 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4334 u107 107),Z7489,(R u76 Z580 76)⟩,⟨(R Z1365 u28 28),(R Z5206 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2259,Z2259⟩,⟨Z3373,(R Z6622 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4624,Z7637,(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1601 u127 127),(R Z5357 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u80 Z2493 80),Z6001,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3595,Z6802,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3858,Z6925,(R Z162 u12 12)⟩,⟨Z983,(R Z5021 u107 107),Z983,Z983⟩,⟨Z1827,Z5509,Z1827,Z1827⟩,⟨(R u62 Z2781 62),Z6218,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4195,Z7185,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1158 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u38 Z2041 38),Z5685,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6460,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z609,Z4416,(R Z7522 u28 28),Z609⟩,⟨Z1390,Z5252,Z1390,Z1390⟩,⟨Z2310,(R Z5828 u117 117),Z2310,Z2310⟩,⟨Z3427,Z6672,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4679 u117 117),(R Z7735 u28 28),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5388 u90 90) u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2560,Z6034,Z2560,Z2560⟩,⟨Z3649,Z6823,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,Z6853,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R Z4732 u63 63) u127 127),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z5419,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6087,Z2619,Z2619⟩⟩,⟨⟨(R u38 Z267 38),Z4056,Z6983,(R u38 Z267 38)⟩,⟨Z1076,(R (R Z5056 u63 63) u127 127),Z1076,Z1076⟩,⟨(R Z1868 u116 116),(R (R Z5576 u63 63) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2938 57),Z6280,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z458,(R Z4256 u90 90),Z7287,Z458⟩,⟨(R u120 Z1224 120),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2164,Z5761,Z2164,Z2164⟩,⟨(R u126 Z3199 126),(R Z6539 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z649,(R Z4555 u107 107),(R Z7578 u28 28),Z649⟩,⟨Z1497,Z5292,Z1497,Z1497⟩,⟨(R u126 Z2393 126),(R (R Z5868 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,Z6728,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R Z6875 u104 104),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4935,(R Z7801 u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1761 u102 102),(R (R Z5453 u63 63) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2663 u116 116),(R Z6130 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4123 u84 84),(R Z7066 u116 116),(R u7 Z315 7)⟩,⟨Z1105,(R (R Z5076 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u38 Z1928 38),(R (R Z5621 u107 107) u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2954 121),Z6380,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4296 u90 90),Z7336,(R Z518 u12 12)⟩,⟨(R Z1312 u28 28),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2210,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2210,Z2210⟩,⟨Z3326,(R Z6584 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z691 80),(R Z4596 u107 107),Z7612,(R u80 Z691 80)⟩,⟨Z1565,(R Z5321 u90 90),Z1565,Z1565⟩,⟨(R Z2451 u127 127),Z5976,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3547,(R Z6762 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R Z6896 u104 104),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R Z4975 u117 117),(R (R Z7835 u104 104) u116 116),(R Z964 u84 84)⟩,⟨(R Z1815 u107 107),(R (R Z5487 u63 63) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2726,Z6180,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z332 71),(R Z4167 u84 84),(R Z7150 u116 116),(R u71 Z332 71)⟩,⟨Z1128,(R Z5097 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1993 7),(R Z5663 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6424,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4356 u117 117),(R Z7499 u116 116),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1374,(R Z5213 u107 107),Z1374,Z1374⟩,⟨Z2280,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2280,Z2280⟩,⟨Z3382,Z6638,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4646 u63 63) u127 127),(R (R Z7650 u28 28) u116 116),(R u71 Z745 71)⟩,⟨(R Z1605 u127 127),(R (R Z5373 u90 90) u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2512 57),(R Z6010 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,(R Z6808 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3862,Z6946,(R Z166 u12 12)⟩,⟨(R Z994 u28 28),(R Z5027 u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1831,(R Z5528 u117 117),Z1831,Z1831⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6232,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4216,Z7218,(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R (R Z5692 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6472,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z620,Z4432,(R Z7527 u28 28),Z620⟩,⟨(R u76 Z1426 76),(R Z5268 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2319 u46 46),(R (R Z5837 u63 63) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3443,(R (R Z6682 u104 104) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z4690 u63 63) u127 127),(R (R Z7739 u28 28) u116 116),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5393 u90 90) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2570,Z6046,Z2570,Z2570⟩,⟨Z3663,Z6832,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39100 ok39100)
