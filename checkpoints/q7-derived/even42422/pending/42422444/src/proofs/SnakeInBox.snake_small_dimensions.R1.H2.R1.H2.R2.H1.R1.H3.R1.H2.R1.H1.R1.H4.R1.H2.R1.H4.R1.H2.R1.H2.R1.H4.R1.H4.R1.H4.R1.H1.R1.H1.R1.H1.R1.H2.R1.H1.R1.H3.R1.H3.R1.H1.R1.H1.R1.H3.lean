import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22319 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85769021194268) (lf 155653) (lf 155653)) (node (lf 10846928735012546469922) (lf 1103458883646619656) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 16040845519) (lf 7674638250666331865110) (lf 16040845519) (lf 16040845519)) (lf 3162391)) (node (node (lf 95118293082253) (lf 125352379449384) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 7231754255613330292744) (lf 4228243495) (lf 4228243495)) (node (lf 6241755165) (lf 7305658340891777351716) (lf 6241755165) (lf 6241755165)) (lf 3162439)) (node (node (lf 46732801187861) (lf 688180) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575607) (lf 7674701293364533772296) (lf 12953575607) (lf 12953575607)) (node (lf 1044962122311188646) (lf 7674737351848366751806) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 85771235426332)) (node (node (lf 8117414155484147122316) (lf 12885590080) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453641) (lf 7674728317161321299980) (lf 44535120453641) (lf 44535120453641)) (lf 7986798647) (lf 85765396955164))) (node (node (node (lf 1204363) (lf 819749693805658152) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 134702523580428) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933443) (lf 6125039693076896153626) (lf 5704933443) (lf 5704933443)) (lf 3195173)) (node (node (lf 1302673) (lf 11543199788) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 7231799291609604079624) (lf 1466419) (lf 1466419)) (node (lf 1826975) (lf 8560181053094384680996) (lf 1826975) (lf 1826975)) (lf 3359067)) (node (node (lf 1499287) (lf 8412580088802280210486) (lf 1499287) (lf 1499287)) (node (lf 141300197630113) (lf 5903624713299868942348) (lf 141300197630113) (lf 141300197630113)) (lf 59930564976683) (lf 126453166161960)) (node (node (lf 1297071879269613584) (lf 786504) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 981897982089117834) (lf 7674539170375017906196) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007261) (lf 8043555121041219354652))) (node (node (node (lf 4630683653) (lf 12214255656) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1103509463061299236) (lf 1417261) (lf 1417261)) (node (lf 1827015) (lf 7453376403172240179226) (lf 1827015) (lf 1827015)) (lf 3178801)) (node (node (lf 3288604689) (lf 1026915280154820652) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 7231844327605877866504) (lf 65424633159703) (lf 65424633159703)) (node (lf 59930430971941) (lf 8191246172719034187814) (lf 59930430971941) (lf 59930430971941)) (lf 3457381)) (node (node (lf 1319049) (lf 12214599734) (lf 1319049) (lf 1319049)) (node (lf 15235342531) (lf 8559964867118130970636) (lf 15235342531) (lf 15235342531)) (lf 130307430383788) (lf 100064886947894)) (node (node (lf 11208532131) (lf 125358016593996) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301381) (lf 7305703368091958116372) (lf 121510062301381) (lf 121510062301381)) (lf 3187075) (lf 8043600157037493141532))) (node (node (node (lf 40134926016521) (lf 981896874993221672) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 1103509464806129726) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410684874907) (lf 891813892027105312) (lf 120410684874907) (lf 120410684874907)) (lf 3440955)) (node (node (lf 1812111379) (lf 981890277923356724) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 8560036922513145774088) (lf 12953526455) (lf 12953526455)) (node (lf 61029942616103) (lf 891820490707484740) (lf 61029942616103) (lf 61029942616103)) (lf 3408249)) (node (node (lf 18143888236565) (lf 688186) (lf 18143888236565) (lf 18143888236565)) (node (lf 125357547602052) (lf 8560027917512914272268) (lf 125357547602052) (lf 125357547602052)) (lf 679987) (lf 119855827910746)) (node (node (lf 55528894308389) (lf 14630518874) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449747535) (lf 8781587009179482718228) (lf 7449747535) (lf 7449747535)) (lf 3293449) (lf 8486367050803601473564)))) (node (node (node (node (lf 548883) (lf 119857237147676) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 101164197519368) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750363153) (lf 936849887629803542) (lf 53331750363153) (lf 53331750363153)) (lf 3293463)) (node (node (lf 112710479093893) (lf 819749693805723692) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 5903624711100845686792) (lf 1450033) (lf 1450033)) (node (lf 121510666272924) (lf 8560054952304818077732) (lf 121510666272924) (lf 121510666272924)) (lf 3293511)) (node (node (lf 10182981059645553156114) (lf 125351037239348) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1581121) (lf 7674737322161552801800) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 8781541999571487998020) (lf 57731273498665) (lf 57731273498665)) (lf 864776899690758172)) (node (node (lf 12819112095) (lf 125357211287616) (lf 12819112095) (lf 12819112095)) (node (lf 57729259970569) (lf 8781541968785162420236) (lf 57729259970569) (lf 57729259970569)) (lf 206716307144808) (lf 85767544438812))) (node (node (node (lf 1597587) (lf 11543085096) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929636) (lf 134702523662358) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1728707) (lf 7305631313796454940698) (lf 1728707) (lf 1728707)) (lf 3211559)) (node (node (lf 1302663) (lf 105564659515436) (lf 1302663) (lf 1302663)) (node (lf 3557187603) (lf 8559964864919107715080) (lf 3557187603) (lf 3557187603)) (node (lf 1585320401323032608) (lf 828755801064947750) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3162463)) (node (node (lf 10805764245) (lf 8043699250522946633782) (lf 10805764245) (lf 10805764245)) (node (lf 9445602263833815416992) (lf 6493920523659648335884) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 109412288167125515646877738) (lf 94567328546860)) (node (node (lf 10805829789) (lf 983112) (lf 10805829789) (lf 10805829789)) (node (lf 59928551710789) (lf 7305631310497920057364) (lf 59928551710789) (lf 59928551710789)) (lf 1810621) (lf 774704905868115996))) (node (node (node (lf 11074084997) (lf 125351036928040) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1103509463463952426) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967005335) (lf 7674584212968361459744) (lf 14967005335) (lf 14967005335)) (lf 3375413)) (node (node (lf 10805715085) (lf 11543707692) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 8560009900915381501960) (lf 101717107957927) (lf 101717107957927)) (node (lf 107598678076771388835266596) (lf 8560081977201117233194) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3441003)) (node (node (lf 1269787) (lf 12214681654) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 7010456379322219577356) (lf 1613893) (lf 1613893)) (lf 1648378493358686254) (lf 9329000506)) (node (node (lf 11476983971) (lf 1026940568519524436) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 882806691967041556) (lf 121509793800333) (lf 121509793800333)) (lf 3260675) (lf 100066027552796))) (node (node (node (lf 1188989886728839172) (lf 13690830888) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 8707709976289488486564) (lf 1103509465343000646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990912328639266970) (lf 7305793446681575456800) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162431)) (node (node (lf 10403094675) (lf 119852807815220) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 828759097586614280) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108203214755541699262988326) (lf 909835988728627270) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506553)) (node (node (lf 10478164982626875818004) (lf 786490) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1468216364308684866) (lf 8560054939110678544396) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 2007219) (lf 1106016)) (node (node (lf 125905692565637) (lf 14630715482) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 7674539171474529533974) (lf 6375989319) (lf 6375989319)) (lf 3244301) (lf 1026906483658915868)))) (node (node (node (node (lf 1138821) (lf 85769021292572) (lf 1138821) (lf 1138821)) (node (lf 126456052375686) (lf 1103490769484300296) (lf 126456052375686) (lf 126456052375686)) (node (lf 14027440332) (lf 7674728322658879438870) (lf 14027440332) (lf 14027440332)) (lf 3440925)) (node (node (lf 7526974222789667537028) (lf 94565113954348) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91880723694654925561987088) (lf 7010429355525432049672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1576312652513886286) (lf 8560081973902582349860) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3178833)) (node (node (lf 1237015) (lf 125352379449396) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 7674755336560062316552) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500738601) (lf 8560289158177139441734) (lf 66527500738601) (lf 66527500738601)) (lf 85770967449628)) (node (node (lf 14966579355) (lf 981896874993221704) (lf 14966579355) (lf 14966579355)) (node (lf 58829979639883) (lf 5682272796012252938260) (lf 58829979639883) (lf 58829979639883)) (lf 1007725) (lf 85769020833820))) (node (node (node (lf 872488965) (lf 5637570600) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 1103472078994309146) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995625029) (lf 6494019610548032061466) (lf 51132995625029) (lf 51132995625029)) (lf 3457321)) (node (node (lf 1187857) (lf 918828889097732140) (lf 1187857) (lf 1187857)) (node (lf 100067571941522) (lf 7305604282303086018568) (lf 100067571941522) (lf 100067571941522)) (node (lf 7181492323) (lf 891813892429758502) (lf 7181492323) (lf 7181492323)) (lf 3342687)) (node (node (lf 1319063) (lf 981884780365381686) (lf 1319063) (lf 1319063)) (node (lf 5570617411) (lf 7305577262904345001996) (lf 5570617411) (lf 5570617411)) (lf 7315742765) (lf 112159514787892)) (node (node (lf 106113677893777) (lf 112157300260940) (lf 106113677893777) (lf 106113677893777)) (node (lf 100344827939109294114897932) (lf 7305649324896429572116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040845503) (lf 918820090991247388))) (node (node (node (lf 11074183301) (lf 105559559241768) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786292772) (lf 1103496269726875696) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133398278171) (lf 6494019613846566944800) (lf 51133398278171) (lf 51133398278171)) (lf 3506485)) (node (node (lf 11879456905) (lf 105557411708980) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 7674584199774221926408) (lf 105015642841255) (lf 105015642841255)) (node (lf 130307497435301) (lf 1044936280431722544) (lf 130307497435301) (lf 130307497435301)) (lf 3285391)) (node (node (lf 120407194837147) (lf 589882) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505183301) (lf 828750301761896460) (lf 55530505183301) (lf 55530505183301)) (lf 974947) (lf 1105992)) (node (node (lf 15235113123) (lf 7114326100) (lf 15235113123) (lf 15235113123)) (node (lf 8707800064226900869260) (lf 7305766418486741418004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3449251) (lf 85768349892636))) (node (node (node (lf 1155211) (lf 7114227752) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 1103512766159634536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241869909) (lf 8560181050895361425440) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 14161207443) (lf 8053653556) (lf 14161207443) (lf 14161207443)) (node (lf 12953559197) (lf 855785093397463048) (lf 12953559197) (lf 12953559197)) (node (lf 131407277777063) (lf 936859785516154954) (lf 131407277777063) (lf 131407277777063)) (lf 3375485)) (node (node (lf 103914386186389) (lf 868410) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468229558850871362) (lf 8781442889593360089100) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 134155586912434) (lf 15301959780)) (node (node (lf 125355399856260) (lf 8053932128) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448519) (lf 6272631657866327261206) (lf 14027448519) (lf 14027448519)) (lf 3244303) (lf 918820091528314908)))) (node (node (node (node (lf 1138823) (lf 125354795368476) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 1103463281961631756) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027440272) (lf 8560181045397803286550) (lf 14027440272) (lf 14027440272)) (lf 3211553)) (node (node (lf 647215) (lf 819749697295401004) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 8559955857719852957704) (lf 105564995944592) (lf 105564995944592)) (node (lf 1827035) (lf 7305766427282834440228) (lf 1827035) (lf 1827035)) (lf 3424597)) (node (node (lf 152835740327954) (lf 100061195747382) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115557171377) (lf 8781587002582412951560) (lf 106115557171377) (lf 106115557171377)) (lf 15638249700) (lf 85770967646236)) (node (node (lf 8191210140627843104918) (lf 125351037141064) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8043708269824413548682) (lf 6272586620770541846548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2105581) (lf 6715389547731715719196))) (node (node (node (lf 1409392645) (lf 8053489704) (lf 1409392645) (lf 1409392645)) (node (lf 94569476931722) (lf 1103490771094913056) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544308438262509764628) (lf 936849887898239002) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3309867)) (node (node (lf 5435957261) (lf 94565114216492) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461588500) (lf 6125039683181291503624) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15504007363) (lf 1071957877524906022) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 12416360585) (lf 981884780768084022) (lf 12416360585) (lf 12416360585)) (node (lf 14161584323) (lf 8559955859918876213260) (lf 14161584323) (lf 14161584323)) (lf 13429720636300764741676) (lf 9329000500)) (node (node (lf 2617548835) (lf 1026932871938179148) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849541) (lf 7674593213570546450452) (lf 121509793849541) (lf 121509793849541)) (lf 140753462083774) (lf 1026906483658752028))) (node (node (node (lf 1237127) (lf 5637734440) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 134704134553680) (lf 130304007577771) (lf 130304007577771)) (node (lf 104576584825608357357895706) (lf 7305703374689027883040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424567)) (node (node (lf 14027202705) (lf 6442926132) (lf 14027202705) (lf 14027202705)) (node (lf 855785096552530070) (lf 7010510420318724866056) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9003074083391570215076) (lf 8560181059691454447664) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391859)) (node (node (lf 981871590655615114) (lf 13690830906) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125907840311491) (lf 7674566187574735667212) (lf 125907840311491) (lf 125907840311491)) (lf 1007699) (lf 112159515033676)) (node (node (lf 55528894275619) (lf 15435874388) (lf 55528894275619) (lf 55528894275619)) (node (lf 1695823) (lf 7674737328758622568468) (lf 1695823) (lf 1695823)) (lf 3178761) (lf 864776895999770652))) (node (node (node (lf 1155085) (lf 786472) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 6124949611188743929864) (lf 7449485359) (lf 7449485359)) (node (lf 6510321741) (lf 8781587015776552484896) (lf 6510321741) (lf 6510321741)) (lf 3506497)) (node (node (lf 1220629) (lf 112157300195380) (lf 1220629) (lf 1220629)) (node (lf 35738356244527) (lf 936849886690279432) (lf 35738356244527) (lf 35738356244527)) (node (lf 127008828350631) (lf 1044957171689521246) (lf 127008828350631) (lf 127008828350631)) (lf 3473789)) (node (node (lf 6936696433977169445004) (lf 918839883542921280) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535120453701) (lf 909828289194442764) (lf 44535120453701) (lf 44535120453701)) (lf 958517) (lf 9329115242)) (node (node (lf 30239724216359) (lf 15301804132) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972619) (lf 7305658333195195957270) (lf 14966972619) (lf 14966972619)) (lf 3178773) (lf 112160655638556))))) (node (node (node (node (node (lf 286725) (lf 10469670940) (lf 286725) (lf 286725)) (node (lf 10847144907794660253730) (lf 1103472077786349576) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1712209) (lf 8781442895090918227990) (lf 1712209) (lf 1712209)) (lf 3211543)) (node (node (lf 112710479126669) (lf 15435874344) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 7305541231908302716936) (lf 7449468967) (lf 7449468967)) (node (lf 14832853197) (lf 7674593222366639472676) (lf 14832853197) (lf 14832853197)) (lf 3211591)) (node (node (lf 46732801122309) (lf 8053751860) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575583) (lf 7305793433487435923464) (lf 12953575583) (lf 12953575583)) (node (lf 1071983720075411622) (lf 8560181067388035842110) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 774704907143184412)) (node (node (lf 8117414157133615890572) (lf 981890278326222912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259986953) (lf 8560172032700990390284) (lf 57729259986953) (lf 57729259986953)) (lf 1693419988264583272) (lf 85765799608348))) (node (node (node (lf 1335435) (lf 94561892663336) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 1103509461450686476) (lf 57727649128485) (lf 57727649128485)) (node (lf 5704933395) (lf 6272613645666841002010) (lf 5704933395) (lf 5704933395)) (lf 3227941)) (node (node (lf 1695889) (lf 864785692092792876) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 7305586267904576503816) (lf 3691421747) (lf 3691421747)) (node (lf 53332689952801) (lf 8560199067492894195748) (lf 53332689952801) (lf 53332689952801)) (lf 3391835)) (node (node (lf 100615985488019) (lf 105565330604086) (lf 100615985488019) (lf 100615985488019)) (node (lf 9445602264933595545776) (lf 6051198665889813790732) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 61030076604459) (lf 9329000488)) (node (node (lf 1297089471455658000) (lf 15301640264) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1679437) (lf 6272613642368306118676) (lf 1679437) (lf 1679437)) (lf 2007229) (lf 8412490002516081475612))) (node (node (node (lf 4630814725) (lf 105557411708968) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 1103478676869480486) (lf 26941055131685) (lf 26941055131685)) (node (lf 1826967) (lf 7674737332057157451802) (lf 1826967) (lf 1826967)) (lf 3211569)) (node (node (lf 5436088337) (lf 125355869110316) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 7305631303900850290696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 59930162274341) (lf 8560181054193896308774) (lf 59930162274341) (lf 59930162274341)) (lf 3506533)) (node (node (lf 1515681) (lf 8486529194683838267446) (lf 1515681) (lf 1515681)) (node (lf 14161633475) (lf 6125012663782550487052) (lf 14161633475) (lf 14161633475)) (lf 1957999) (lf 981884783653765174)) (node (node (lf 11476967587) (lf 13691076684) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 7674638249566820237332) (lf 114912724033677) (lf 114912724033677)) (lf 3195139) (lf 819740900531290140))) (node (node (node (lf 1188972292932182020) (lf 112156629106728) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 103915460010125) (lf 1103490773510832196) (lf 103915460010125) (lf 103915460010125)) (node (lf 999920078253867210) (lf 936849888300892192) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473723)) (node (node (lf 5570207763) (lf 105559559241780) (lf 5570207763) (lf 5570207763)) (node (lf 12886417590) (lf 6494019600652427411464) (lf 12886417590) (lf 12886417590)) (node (lf 57731273252903) (lf 909834889216999492) (lf 57731273252903) (lf 57731273252903)) (lf 3424633)) (node (node (lf 18143888236557) (lf 8053751866) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878448541828) (lf 7674593209172499939340) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 111830139851395718072385586) (lf 119856096428122)) (node (node (lf 55528894341157) (lf 119854821277786) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 8560289130689348747284) (lf 5302214727) (lf 5302214727)) (lf 3326217) (lf 864776897476165660)))) (node (node (node (node (lf 548899) (lf 981870488727535644) (lf 548899) (lf 548899)) (node (lf 100066766635142) (lf 134702523547656) (lf 100066766635142) (lf 100066766635142)) (node (lf 12396576851988690042896) (lf 1044936278686892054) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326231)) (node (node (lf 112711552835717) (lf 918828887084269612) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622121) (lf 6124985639985762959368) (lf 35737416622121) (lf 35737416622121)) (node (lf 1826911) (lf 828759099465662500) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 10537312403) (lf 786484) (lf 10537312403) (lf 10537312403)) (node (lf 35738356162593) (lf 8191246156226359771144) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755017) (lf 7674755369545411149892) (lf 66527500755017) (lf 66527500755017)) (lf 85770967253020)) (node (node (lf 14966595743) (lf 12885770304) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874249) (lf 8560226075896518934540) (lf 57729796874249) (lf 57729796874249)) (lf 1007723) (lf 981870486713860124))) (node (node (node (lf 1597603) (lf 94566053412904) (lf 1597603) (lf 1597603)) (node (lf 10920940888539839889416) (lf 1103489670912180246) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1728659) (lf 7674566195271317061658) (lf 1728659) (lf 1728659)) (lf 3227943)) (node (node (lf 1695879) (lf 11543314476) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 5903651732698609958920) (lf 3959873587) (lf 3959873587)) (node (lf 1859683) (lf 828759099599880230) (lf 1859683) (lf 1859683)) (lf 3211615)) (node (node (lf 12416376981) (lf 918834385984782390) (lf 12416376981) (lf 12416376981)) (node (lf 4765294659) (lf 828743704692031500) (lf 4765294659) (lf 4765294659)) (lf 1941613) (lf 819749699509993516)) (node (node (lf 12953329823) (lf 981896874993287244) (lf 12953329823) (lf 12953329823)) (node (lf 42336231399437) (lf 7453205263087864905748) (lf 42336231399437) (lf 42336231399437)) (lf 1153055660864929980) (lf 819740897712701468))) (node (node (node (lf 13221568645) (lf 7114014760) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 134702523875376) (lf 59926403964965) (lf 59926403964965)) (node (lf 122059885166742) (lf 8560027928508030550048) (lf 122059885166742) (lf 122059885166742)) (lf 3391797)) (node (node (lf 11879456909) (lf 100062001020980) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 6272631650169745866760) (lf 105015777091751) (lf 105015777091751)) (node (lf 128108474425541) (lf 1044936280029069354) (lf 128108474425541) (lf 128108474425541)) (lf 3457387)) (node (node (lf 50031738724379) (lf 12214796342) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336097181763) (lf 7305604284502109274124) (lf 42336097181763) (lf 42336097181763)) (lf 16040911055) (lf 1138746)) (node (node (lf 12013854883) (lf 14630469716) (lf 12013854883) (lf 12013854883)) (node (lf 130305886822541) (lf 891813891221798932) (lf 130305886822541) (lf 130305886822541)) (lf 3293443) (lf 918820090991296540))) (node (node (node (lf 1188989886728896521) (lf 119852807913512) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8707655931444491223180) (lf 1103509465611436106) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 999919527894007962) (lf 7674728328156437577760) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244351)) (node (node (lf 12013707411) (lf 6443040820) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 7231916385199915925512) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 128108608643271) (lf 936857586492899398) (lf 128108608643271) (lf 128108608643271)) (lf 3539321)) (node (node (lf 10478164982626875817996) (lf 8053850170) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027736546106405347394) (lf 8781415867995595816972) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1859795) (lf 1138784)) (node (node (lf 94569074278532) (lf 125351439925344) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 7305631311597431685142) (lf 7449731143) (lf 7449731143)) (lf 3260685) (lf 1035913683047874588)))) (node (node (node (node (lf 1204357) (lf 10469769244) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 1103496267042521096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912791199888) (lf 8560172038198548529174) (lf 114912791199888) (lf 114912791199888)) (lf 3490077)) (node (node (lf 7527046280383705464964) (lf 11543150636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 7231790284410349322248) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 192420978090062) (lf 891813892295540772) (lf 192420978090062) (lf 192420978090062)) (lf 3342673)) (node (node (lf 152835740327954) (lf 868404) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115691389105) (lf 8560199052099731406856) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139051561) (lf 8781695128555888640080) (lf 57731139051561) (lf 57731139051561)) (lf 1035913685531148316)) (node (node (lf 12819095703) (lf 112156629106760) (lf 12819095703) (lf 12819095703)) (node (lf 12175256455500821782594) (lf 7674521155976508391444) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 893021) (lf 10469310492))) (node (node (node (lf 1409359877) (lf 119852807651368) (lf 1409359877) (lf 1409359877)) (node (lf 32438747488291) (lf 1103490770692259866) (lf 32438747488291) (lf 32438747488291)) (node (lf 12544308438262509879364) (lf 7305703371390492999706) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3162411)) (node (node (lf 1140957193) (lf 112161729380396) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703204) (lf 7674539163777948139528) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15504023779) (lf 909828290939273254) (lf 15504023779) (lf 15504023779)) (lf 3408225)) (node (node (lf 1237129) (lf 100062001266742) (lf 1237129) (lf 1237129)) (node (lf 6644359235) (lf 7453151215494289850380) (lf 6644359235) (lf 6644359235)) (lf 7315693645) (lf 9328820276)) (node (node (lf 12953329809) (lf 13690896460) (lf 12953329809) (lf 12953329809)) (node (lf 114912724082885) (lf 7674584206371291693076) (lf 114912724082885) (lf 114912724082885)) (lf 17181819102) (lf 85767544537116))) (node (node (node (lf 13221666949) (lf 105560230330408) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786243596) (lf 1103509463866605616) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232909840411) (lf 7305676353091263610912) (lf 52232909840411) (lf 52232909840411)) (lf 3522869)) (node (node (lf 14026940553) (lf 112155286782004) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 6272640657369000624136) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003074085041039229124) (lf 7305793455477668479024) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309935)) (node (node (lf 120407060603027) (lf 981896874993221690) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 7010483400919983849484) (lf 55531042054213) (lf 55531042054213)) (lf 974931) (lf 1138760)) (node (node (lf 8338730055520019054755) (lf 786516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132620) (lf 8560145015501272629268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3514795) (lf 85769020981276))) (node (node (node (lf 1269899) (lf 688168) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 5460866824533992112136) (lf 3288719403) (lf 3288719403)) (node (lf 6241869901) (lf 8781541979780278698016) (lf 6241869901) (lf 6241869901)) (lf 3375425)) (node (node (lf 12013756563) (lf 112155823800372) (lf 12013756563) (lf 12013756563)) (node (lf 12684992669) (lf 882806691161735176) (lf 12684992669) (lf 12684992669)) (node (lf 128108608413863) (lf 1044946176573243466) (lf 128108608413863) (lf 128108608413863)) (lf 3391869)) (node (node (lf 121506572230797) (lf 983098) (lf 121506572230797) (lf 121506572230797)) (node (lf 15503777987) (lf 855785093665898508) (lf 15503777987) (lf 15503777987)) (lf 991349) (lf 126453166194790)) (node (node (lf 125355869642884) (lf 983136) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966989007) (lf 7305649325995941199894) (lf 14966989007) (lf 14966989007)) (lf 3260687) (lf 918820092333621276)))) (node (node (node (node (lf 1204359) (lf 10469851164) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 666609718919331852) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027423888) (lf 7674755344256643710998) (lf 14027423888) (lf 14027423888)) (lf 3244321)) (node (node (lf 148439304618000) (lf 100067101294636) (lf 148439304618000) (lf 148439304618000)) (node (lf 12886352044) (lf 5903633718300100444168) (lf 12886352044) (lf 12886352044)) (node (lf 14967070927) (lf 7305793448880598712356) (lf 14967070927) (lf 14967070927)) (lf 3473749)) (node (node (lf 1237139) (lf 100062001053750) (lf 1237139) (lf 1237139)) (node (lf 106115557105825) (lf 8560289124092278980616) (lf 106115557105825) (lf 106115557105825)) (lf 1908966) (lf 112159246352424)) (node (node (lf 1318945) (lf 688200) (lf 1318945) (lf 1318945)) (node (lf 927853687049044106) (lf 828747003763834900) (lf 927853687049044106) (lf 927853687049044106)) (lf 2105565) (lf 774704901707366428))) (node (node (node (lf 2483134469) (lf 100059450884136) (lf 2483134469) (lf 2483134469)) (node (lf 11544125578) (lf 1103509462792863776) (lf 11544125578) (lf 11544125578)) (node (lf 1827027) (lf 1044936278955327514) (lf 1827027) (lf 1827027)) (lf 3391789)) (node (node (lf 2214731785) (lf 11543412780) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 6272613635771236352008) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 7305793449980110340134) (lf 15504007331) (lf 15504007331)) (lf 3539297)) (node (node (lf 1220745) (lf 981884781439172662) (lf 1220745) (lf 1220745)) (node (lf 15235326147) (lf 8781316788803793485836) (lf 15235326147) (lf 15235326147)) (lf 15906676941) (lf 1138740)) (node (node (lf 2885984291) (lf 112157300359244) (lf 2885984291) (lf 2885984291)) (node (lf 130305886871749) (lf 6494019607249497178132) (lf 130305886871749) (lf 130305886871749)) (lf 15973728446) (lf 10469408796))) (node (node (node (lf 1368199) (lf 125351037042728) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 134705074077790) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584816600607743361050) (lf 7674638256163890004000) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522871)) (node (node (lf 7674638256168252833928) (lf 7114014772) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 828762948696850582) (lf 7231871349203642138632) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9003074085041038983332) (lf 8560226095687728234544) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506547)) (node (node (lf 981870491076804746) (lf 119852807913530) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907840311429) (lf 8560009903114404757516) (lf 125907840311429) (lf 125907840311429)) (lf 1007667) (lf 13691347020)) (node (node (lf 29140078370853) (lf 868436) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465227) (lf 8560181044298291658772) (lf 5436465227) (lf 5436465227)) (lf 3211529) (lf 8043645193033766928412))) (node (node (node (lf 9887652997286160605188) (lf 8053850152) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3154468903) (lf 6272523563778688778248) (lf 3154468903) (lf 3154468903)) (node (lf 6510321693) (lf 8560289137286418513952) (lf 6510321693) (lf 6510321693)) (lf 3522881)) (node (node (lf 29139004465171) (lf 13690830900) (lf 29139004465171) (lf 29139004465171)) (node (lf 1432179870104207406) (lf 1044936277747367944) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 131407143297191) (lf 1071984267011932264) (lf 131407143297191) (lf 131407143297191)) (lf 3506557)) (node (node (lf 8117288054694580748428) (lf 112163071557696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259987013) (lf 936849886958714892) (lf 57729259987013) (lf 57729259987013)) (lf 2007269) (lf 1106040)) (node (node (lf 56628540153895) (lf 15436021862) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 7674593214670058078230) (lf 16040714443) (lf 16040714443)) (lf 3195157) (lf 981870486714220572))))) (node (node (node (node (node (lf 548869) (lf 981870487116922908) (lf 548869) (lf 548869)) (node (lf 10847144912193109426215) (lf 1103473177297993736) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 53331750412361) (lf 882806692101259286) (lf 53331750412361) (lf 53331750412361)) (lf 3227927)) (node (node (lf 112711552868493) (lf 868392) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 7674476113383164837896) (lf 7449600047) (lf 7449600047)) (node (lf 14832853149) (lf 6494019616045590200356) (lf 14832853149) (lf 14832853149)) (lf 3227975)) (node (node (lf 10182836931262867980292) (lf 119853210615860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819292319) (lf 7674728314962298044424) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 7674737355146901635140) (lf 1908841) (lf 1908841)) (lf 85771235524636)) (node (node (lf 10805829787) (lf 119859653066816) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874309) (lf 7674737324360576057356) (lf 57729796874309) (lf 57729796874309)) (lf 1693419988264583272) (lf 864776894657396764))) (node (node (node (lf 1597579) (lf 1026915279751708712) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 134702523645972) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470404363979179180050) (lf 828750302701420570) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3260709)) (node (node (lf 1302667) (lf 864785692898099244) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 7674521149379438624776) (lf 3959857203) (lf 3959857203)) (node (lf 1585320401457348688) (lf 8560226089090658467876) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440987)) (node (node (lf 12282159251) (lf 12214403126) (lf 12282159251) (lf 12282159251)) (node (lf 9445602264933595545760) (lf 6124985642184786214924) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 109412288176133265261609034) (lf 1138728)) (node (node (lf 10625756967207516209168) (lf 15435874376) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 44535388921925) (lf 828750302298767380) (lf 44535388921925) (lf 44535388921925)) (lf 1941725) (lf 774704904928591900))) (node (node (node (lf 9463472261) (lf 5637619752) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1103490771497566246) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630359) (lf 6272631663363885400096) (lf 1630359) (lf 1630359)) (lf 3244337)) (node (node (lf 5436219409) (lf 1026915281094344748) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 7453205256490795139080) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 107598678076773038304280644) (lf 8560226090190170095654) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457383)) (node (node (lf 1515657) (lf 1026920777712959542) (lf 1515657) (lf 1515657)) (node (lf 15235375299) (lf 6272586616372495335436) (lf 15235375299) (lf 15235375299)) (lf 61030076833871) (lf 100064887128118)) (node (node (lf 12013838499) (lf 13691191372) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301325) (lf 8781442893991406600212) (lf 121510062301325) (lf 121510062301325)) (lf 3227907) (lf 8412535038512355262492))) (node (node (node (lf 1188989885118226436) (lf 1026932871938015272) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 130303739076749) (lf 1103496271069052996) (lf 130303739076749) (lf 130303739076749)) (node (lf 999920078253867162) (lf 1044936279357980704) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506491)) (node (node (lf 1812127763) (lf 1026926274868150324) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 7010528434717234380808) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 936856486981271620) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 15944730714125) (lf 119853210615866) (lf 15944730714125) (lf 15944730714125)) (node (lf 125358017388676) (lf 6494019602851450667020) (lf 125358017388676) (lf 125358017388676)) (lf 2007267) (lf 14630838362)) (node (node (lf 88255274378863047984037892) (lf 1026940568922259546) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989323) (lf 8781695095570539806740) (lf 6375989323) (lf 6375989323)) (lf 3178765) (lf 105563585773596)))) (node (node (node (node (lf 1161964990027153412) (lf 1026906483659112476) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 126455045701766) (lf 101164197568520) (lf 126455045701766) (lf 126455045701766)) (node (lf 12396644407632502292496) (lf 7305766419586253045782) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3244315)) (node (node (lf 112711552966797) (lf 94563637559340) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605737) (lf 6493920521460625080328) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690034767) (lf 7305703376888051138596) (lf 53332690034767) (lf 53332690034767)) (lf 3195211)) (node (node (lf 10537312389) (lf 8053850164) (lf 10537312389) (lf 10537312389)) (node (lf 175926223028272) (lf 8560181037701221892104) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500754985) (lf 8560226106682844512324) (lf 66527500754985) (lf 66527500754985)) (lf 85770967351324)) (node (node (lf 10671579287) (lf 12885884992) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 8781587004781436207116) (lf 1663051) (lf 1663051)) (lf 1007707) (lf 85768349745180))) (node (node (node (lf 7158066364012550996100) (lf 4832264232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940892388331913224) (lf 1103490770423824406) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698569923) (lf 6272631660065350516762) (lf 14698569923) (lf 14698569923)) (lf 3260711)) (node (node (lf 1695903) (lf 918828887621337132) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 6125012661583527231496) (lf 12282388643) (lf 12282388643)) (node (lf 6913040483) (lf 7305703377987562766374) (lf 6913040483) (lf 6913040483)) (lf 3277151)) (node (node (lf 1237141) (lf 8412634131997808754742) (lf 1237141) (lf 1237141)) (node (lf 5570601027) (lf 7010429357724455305228) (lf 5570601027) (lf 5570601027)) (lf 7315742821) (lf 11543863340)) (node (node (lf 10805813393) (lf 112156629172300) (lf 10805813393) (lf 10805813393)) (node (lf 44535388872717) (lf 7674566191972782178324) (lf 44535388872717) (lf 44535388872717)) (lf 17248936159) (lf 864776894657495068))) (node (node (node (lf 11074117765) (lf 475176) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1103489672657010736) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 7305658338692754096160) (lf 1794139) (lf 1794139)) (lf 3424565)) (node (node (lf 14026940557) (lf 1026920777309929524) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 828752500516749320) (lf 105015777091735) (lf 105015777091735)) (node (lf 125909316706469) (lf 7674737340853250474026) (lf 125909316706469) (lf 125909316706469)) (lf 3244397)) (node (node (lf 1270046982634954770) (lf 105558753935418) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 46734143692867) (lf 7674539165976971395084) (lf 46734143692867) (lf 46734143692867)) (lf 16040902862) (lf 12886040640)) (node (node (lf 15235080355) (lf 119854821228628) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898132676) (lf 936849887495585812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3318163) (lf 85767544586268))) (node (node (node (lf 9731907717) (lf 6443139112) (lf 9731907717) (lf 9731907717)) (node (lf 8707709976289488486540) (lf 1103509466014089296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1810525) (lf 8560172043696106668064) (lf 1810525) (lf 1810525)) (lf 3277119)) (node (node (lf 14161191059) (lf 125351037042740) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 7305703361494888349704) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 128108608643239) (lf 999907981276201030) (lf 128108608643239) (lf 128108608643239)) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 125351439925306) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1468229558448218178) (lf 828759097855049740) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1859763) (lf 9060679776)) (node (node (lf 125355869642914) (lf 15301640288) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449862223) (lf 7674566193072293806102) (lf 7449862223) (lf 7449862223)) (lf 3162383) (lf 85769021095964)))) (node (node (node (node (lf 1335429) (lf 85769960816668) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 1103509461182251016) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912791199888) (lf 7674737329858134196246) (lf 114912791199888) (lf 114912791199888)) (lf 3522845)) (node (node (lf 385041) (lf 94566053478444) (lf 385041) (lf 385041)) (node (lf 11215908654132681310224) (lf 7305577260705321746440) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 192420910940238) (lf 936849888569327652) (lf 192420910940238) (lf 192420910940238)) (lf 3277139)) (node (node (lf 18656452626) (lf 983092) (lf 18656452626) (lf 18656452626)) (node (lf 106115691389089) (lf 8191291192222633558024) (lf 106115691389089) (lf 106115691389089)) (lf 66527500509225) (lf 85771235967004)) (node (node (lf 14966579351) (lf 13690830920) (lf 14966579351) (lf 14966579351)) (node (lf 120410416455883) (lf 8559964871516177481748) (lf 120410416455883) (lf 120410416455883)) (lf 1711434936395595868) (lf 85769960357916))) (node (node (node (lf 2483101701) (lf 6442876968) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702001000833058) (lf 1103472079396962336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 12544308438262509879316) (lf 855785094605422618) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3195179)) (node (node (lf 2214731789) (lf 981879282807242796) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703188) (lf 8559982879317617229832) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15369789635) (lf 936849888703545382) (lf 15369789635) (lf 15369789635)) (lf 3440993)) (node (node (lf 1515671) (lf 1026920777310175286) (lf 1515671) (lf 1515671)) (node (lf 13356277955) (lf 7674512144379207122956) (lf 13356277955) (lf 13356277955)) (lf 7315693613) (lf 119856096297012)) (node (node (lf 864779649745649808) (lf 981896875395989580) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 121510062301387) (lf 8560027921910960783380) (lf 121510062301387) (lf 121510062301387)) (lf 17181819070) (lf 981870486713958428))) (node (node (node (lf 13221798021) (lf 12885426216) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 134703329247300) (lf 97318390292645) (lf 97318390292645)) (node (lf 104576584825608357357961290) (lf 8781415878990712094752) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359031)) (node (node (lf 11879587985) (lf 5637619764) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 6494001586253917896712) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003074085041039229092) (lf 7674728336952530599984) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3482023)) (node (node (lf 711654513434574986) (lf 1026932871938015290) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042086981) (lf 7305631306099873546252) (lf 55531042086981) (lf 55531042086981)) (lf 974899) (lf 112159514853452)) (node (node (lf 1351717) (lf 8053850196) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 7305793440084505690132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3547567) (lf 10469457948))) (node (node (node (lf 1400971) (lf 119853210615848) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 5682227753418909384712) (lf 3288719399) (lf 3288719399)) (node (lf 6241869853) (lf 7674755349754201849888) (lf 6241869853) (lf 6241869853)) (lf 3408193)) (node (node (lf 14161240211) (lf 112156629106740) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 891813890416492552) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 999913478834339920) (lf 131407143526599) (lf 131407143526599)) (lf 3416479)) (node (node (lf 121506840682637) (lf 12885491776) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503843527) (lf 882806691430170636) (lf 15503843527) (lf 15503843527)) (lf 958565) (lf 15436177510)) (node (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 7674584207470803320854) (lf 16040730831) (lf 16040730831)) (lf 3293455) (lf 8412634117704157593628)))) (node (node (node (node (lf 1335431) (lf 85769960898588) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 1103472078054785036) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 8560226081394077073430) (lf 1728595) (lf 1728595)) (lf 3277089)) (node (node (lf 1187979) (lf 918828887084318764) (lf 1187979) (lf 1187979)) (node (lf 11879678096) (lf 6272568599774962565128) (lf 11879678096) (lf 11879678096)) (node (lf 14967070879) (lf 7674737337554715590692) (lf 14967070879) (lf 14967070879)) (lf 3490133)) (node (node (lf 12282224791) (lf 1026920777309962294) (lf 12282224791) (lf 12282224791)) (node (lf 106115288670369) (lf 5534689831825006821388) (lf 106115288670369) (lf 106115288670369)) (lf 1908964) (lf 9060384808)) (node (node (lf 53330676293661) (lf 14630469704) (lf 53330676293661) (lf 53330676293661)) (node (lf 981897982156300426) (lf 7010456383720266088468) (lf 981897982156300426) (lf 981897982156300426)) (lf 2105533) (lf 7527046286976412385308))) (node (node (node (lf 4630618117) (lf 1026920777309929512) (lf 4630618117) (lf 4630618117)) (node (lf 94569476931722) (lf 1103478676735262756) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728711) (lf 7305793443383040573466) (lf 1728711) (lf 1728711)) (lf 3457325)) (node (node (lf 3288473609) (lf 119858310889516) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 6493974564656153624584) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876069) (lf 7674728331454972461094) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 1515669) (lf 119858981978166) (lf 1515669) (lf 1515669)) (node (lf 13624729795) (lf 5682272791614206427148) (lf 13624729795) (lf 13624729795)) (lf 15906676909) (lf 864791193341919286)) (node (node (lf 6644080675) (lf 13690994764) (lf 6644080675) (lf 6644080675)) (node (lf 112713566560397) (lf 7305676346494193844244) (lf 112713566560397) (lf 112713566560397)) (lf 2105537) (lf 85769960456220))) (node (node (node (lf 1630343) (lf 589864) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 134705745166440) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610245066955) (lf 8781442900588476366880) (lf 122610245066955) (lf 122610245066955)) (lf 3359035)) (node (node (lf 1204243) (lf 475188) (lf 1204243) (lf 1204243)) (node (lf 855785096552431766) (lf 7305658325498614562824) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1892455) (lf 936853188446388286) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 981871590588432522) (lf 6443139130) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125358017388738) (lf 6272631652368769122316) (lf 125358017388738) (lf 125358017388738)) (lf 811091) (lf 9329000532)) (node (node (lf 55528357437477) (lf 983124) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465223) (lf 8781541973183208931348) (lf 5436465223) (lf 5436465223)) (lf 3227913) (lf 864776896805077020))) (node (node (node (lf 9887797112474236461060) (lf 1035953265466703912) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4228243499) (lf 6493884492663606050824) (lf 4228243499) (lf 4228243499)) (node (lf 6241820749) (lf 6272640672762163413028) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 46732801122323) (lf 6443139124) (lf 46732801122323) (lf 46732801122323)) (node (lf 1432179320012849198) (lf 1071957875511640072) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1071984270166999238) (lf 7305793463174249873470) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539325)) (node (node (lf 8117414157133615939732) (lf 105559559405632) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 40136939708425) (lf 1044936278015803404) (lf 40136939708425) (lf 40136939708425)) (lf 8121147495) (lf 1138808)) (node (node (lf 56628003266595) (lf 983146) (lf 56628003266595) (lf 56628003266595)) (node (lf 14966972615) (lf 6494019608349008805910) (lf 14966972615) (lf 14966972615)) (lf 3227925) (lf 85768350105628))))) (node (node (node (node (node (lf 286739) (lf 8412697168098940895260) (lf 286739) (lf 286739)) (node (lf 10847144912193109418018) (lf 1103478674856214536) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 53331750395977) (lf 891813891356016662) (lf 53331750395977) (lf 53331750395977)) (lf 3277079)) (node (node (lf 95118293049477) (lf 983080) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 5682263782215928414216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832738461) (lf 7010528450110397169700) (lf 14832738461) (lf 14832738461)) (lf 3260743)) (node (node (lf 10182981046450943836164) (lf 14630469684) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565935550622) (lf 8560172030501967134728) (lf 105565935550622) (lf 105565935550622)) (node (lf 66527500755045) (lf 8560181070686570725444) (lf 66527500755045) (lf 66527500755045)) (lf 819740903416971292)) (node (node (lf 10805829783) (lf 12885688384) (lf 10805829783) (lf 10805829783)) (node (lf 44535120437257) (lf 8560181039900245147660) (lf 44535120437257) (lf 44535120437257)) (lf 206716307161204) (lf 918820090991149084))) (node (node (node (lf 1335443) (lf 94565113888808) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 1103509461987557396) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794259) (lf 7010483408616565243930) (lf 1794259) (lf 1794259)) (lf 3162407)) (node (node (lf 1695883) (lf 864785693569187884) (lf 1695883) (lf 1695883)) (node (lf 3557187619) (lf 8191029983444245594120) (lf 3557187619) (lf 3557187619)) (node (lf 1585320401457348640) (lf 6494019617145101828134) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3490139)) (node (node (lf 12282224791) (lf 918834385179476022) (lf 12282224791) (lf 12282224791)) (node (lf 9445602264933595480224) (lf 6272559594774731063308) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 109412288176133265261609002) (lf 9060679720)) (node (node (lf 1297089473536073744) (lf 868424) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 44535388921869) (lf 7010483405318030360596) (lf 44535388921869) (lf 44535388921869)) (lf 1941693) (lf 94568469331996))) (node (node (node (lf 10000343173) (lf 6442926120) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 1103509463195516966) (lf 59926672416811) (lf 59926672416811)) (node (lf 14967005383) (lf 7305649331493499338784) (lf 14967005383) (lf 14967005383)) (lf 3309873)) (node (node (lf 9731940489) (lf 11543593004) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091763) (lf 7674566185375712411656) (lf 105015777091763) (lf 105015777091763)) (node (lf 107598678076773038304280612) (lf 7010555475006696325162) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391851)) (node (node (lf 828750302433935496) (lf 125356540198966) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8338874188302428700867) (lf 828747003226963980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1648378493627121710) (lf 12214951990)) (node (node (lf 15235063971) (lf 119853210615892) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323533) (lf 855785094202769428) (lf 130306155323533) (lf 130306155323533)) (lf 3252619) (lf 8486322014807327686684))) (node (node (node (lf 9740205152083120300036) (lf 112157300195368) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 6936768500368374268044) (lf 1103509465208782916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999920078253801626) (lf 7305766425083811184672) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522875)) (node (node (lf 5570256915) (lf 12885426228) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909034) (lf 7305676339897124077576) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108203214782563847118798886) (lf 1044942878038360132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473785)) (node (node (lf 18143888187405) (lf 119854821228602) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 828755799320117260) (lf 56630151028807) (lf 56630151028807)) (lf 2007251) (lf 14630871130)) (node (node (lf 125905692565667) (lf 14630600794) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 5903651740395191353366) (lf 7449731147) (lf 7449731147)) (lf 3195149) (lf 85768350007324)))) (node (node (node (node (lf 1106053) (lf 1035913683048071196) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 1103489669972656136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396644407632502259728) (lf 7305793441184017317910) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3391773)) (node (node (lf 6346382602072256233604) (lf 94564442865708) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416572945) (lf 828743704423596040) (lf 35737416572945) (lf 35737416572945)) (node (lf 1576312652513886286) (lf 7674638258362913259556) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3457357)) (node (node (lf 85771907383428) (lf 15301640244) (lf 85771907383428) (lf 85771907383428)) (node (lf 175926223028256) (lf 8781541966586139164680) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500738633) (lf 8560226107782356140102) (lf 66527500738633) (lf 66527500738633)) (lf 85771235786780)) (node (node (lf 12819095707) (lf 112155823800392) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 8560289126291302236172) (lf 58829979623499) (lf 58829979623499)) (lf 1007675) (lf 1026906483658653724))) (node (node (node (lf 1089541) (lf 112155286732840) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1103509462121775126) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 7305658335394219212826) (lf 14698569875) (lf 14698569875)) (lf 3309863)) (node (node (lf 927828394321723526) (lf 8412634126500250615852) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12282388627) (lf 828747002958528520) (lf 12282388627) (lf 12282388627)) (node (lf 7181475939) (lf 7674638259462424887334) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 12416458903) (lf 112162400469046) (lf 12416458903) (lf 12416458903)) (node (lf 5033746499) (lf 7231790286609372577804) (lf 5033746499) (lf 5033746499)) (lf 7315742797) (lf 100064886702132)) (node (node (lf 12953329821) (lf 1026932871938080844) (lf 12953329821) (lf 12953329821)) (node (lf 59928820162573) (lf 8560009907512451268628) (lf 59928820162573) (lf 59928820162573)) (lf 17248936127) (lf 85766739230748))) (node (node (node (lf 13221601413) (lf 105558753935400) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 1103490772168654896) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133398278219) (lf 7674593220167616217120) (lf 51133398278219) (lf 51133398278219)) (lf 3473717)) (node (node (lf 10805715081) (lf 12214255668) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 7305649318299359805448) (lf 101717107859607) (lf 101717107859607)) (node (lf 128108474179749) (lf 936849889374634032) (lf 128108474179749) (lf 128108474179749)) (lf 3244399)) (node (node (lf 1270064574820999186) (lf 105559559241786) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 46734412161093) (lf 6272613637970259607564) (lf 46734412161093) (lf 46734412161093)) (lf 1007735) (lf 112159514787912)) (node (node (lf 12013887651) (lf 125351037239380) (lf 12013887651) (lf 12013887651)) (node (lf 8117504253868195217548) (lf 1044936278552674324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3350935) (lf 981870486714007580))) (node (node (node (lf 79174032212100) (lf 125351037141032) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709974640019669132) (lf 1103509466953613406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510321755) (lf 7674737335355692335136) (lf 6510321755) (lf 6510321755)) (lf 3309887)) (node (node (lf 10403111059) (lf 589876) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 7674638242969750470664) (lf 12953559213) (lf 12953559213)) (node (lf 131407277777095) (lf 1044943977549987910) (lf 131407277777095) (lf 131407277777095)) (lf 3219847)) (node (node (lf 10478164982626875768844) (lf 15301640250) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1468229558850879559) (lf 8560081960708442816524) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 1728691) (lf 125353654567012)) (node (node (lf 1026915284114751620) (lf 868448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 8560009908611962896406) (lf 14027448523) (lf 14027448523)) (lf 3211535) (lf 10469572636)))) (node (node (node (node (lf 1597573) (lf 8486529180390187106332) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 666609718516678668) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912791199888) (lf 8191246163922941165590) (lf 114912791199888) (lf 114912791199888)) (lf 3178785)) (node (node (lf 647185) (lf 8412535047308448284716) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 7674512142180183867400) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967070927) (lf 1044936279626416164) (lf 14967070927) (lf 14967070927)) (lf 3391829)) (node (node (lf 18656706583) (lf 918834384642457654) (lf 18656706583) (lf 18656706583)) (node (lf 106115691323553) (lf 8560226073697495678984) (lf 106115691323553) (lf 106115691323553)) (lf 15638249700) (lf 10470121500)) (node (node (lf 14966841503) (lf 6443139144) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 6125012668180596998164) (lf 120410282221763) (lf 120410282221763)) (lf 2105589) (lf 774704901304713244))) (node (node (node (lf 4630585349) (lf 426024) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783114616866) (lf 134702523744288) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 102762974726246480931749908) (lf 891813891624452122) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244331)) (node (node (lf 3288473613) (lf 1026915279752036396) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 6051252706886319079432) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15369789603) (lf 1044936279760633894) (lf 15369789603) (lf 15369789603)) (lf 3490145)) (node (node (lf 1319061) (lf 12214501430) (lf 1319061) (lf 1319061)) (node (lf 13624713411) (lf 8191020978444014092300) (lf 13624713411) (lf 13624713411)) (lf 7315497005) (lf 125353654517812)) (node (node (lf 1335331) (lf 119860458373196) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 7305658332095684329492) (lf 114912724082829) (lf 114912724082829)) (lf 17181687998) (lf 85768349843484))) (node (node (node (lf 1122439) (lf 112155286896680) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 134703463465030) (lf 97318390292621) (lf 97318390292621)) (node (lf 104576584825608357357961242) (lf 828759099197227040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408183)) (node (node (lf 14027071633) (lf 119852807700532) (lf 14027071633) (lf 14027071633)) (node (lf 855785096552530086) (lf 828753600028393480) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9003056068993060733092) (lf 7674737344151785357360) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359091)) (node (node (lf 8043492070650799079562) (lf 112157300195386) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 7453205258689818394636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1007715) (lf 981896878281670732)) (node (node (lf 29139809902627) (lf 15301640276) (lf 29139809902627) (lf 29139809902627)) (node (lf 8707854109071898083468) (lf 7674728321559367811092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3383707) (lf 85769960505372))) (node (node (node (lf 1663115) (lf 7114326056) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 5903588682303826657288) (lf 4228259887) (lf 4228259887)) (node (lf 6510321749) (lf 8560226086891635212320) (lf 6510321749) (lf 6510321749)) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 1026932871938015284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 909828288926007304) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526567) (lf 1044949475108126800) (lf 131407143526567) (lf 131407143526567)) (lf 3441021)) (node (node (lf 121506572181645) (lf 918839882737614912) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 891813890684928012) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 958549) (lf 1138794)) (node (node (lf 25841275035683) (lf 15301689444) (lf 25841275035683) (lf 25841275035683)) (node (lf 13893198023) (lf 8560027923010472411158) (lf 13893198023) (lf 13893198023)) (lf 3326223) (lf 8486421093999130017820)))) (node (node (node (node (lf 1597575) (lf 10469965852) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 1103478675124649996) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107603027) (lf 8560289131788860375062) (lf 6107603027) (lf 6107603027)) (lf 3326241)) (node (node (lf 1187975) (lf 94565114003500) (lf 1187975) (lf 1187975)) (node (lf 12886352016) (lf 828744803935240200) (lf 12886352016) (lf 12886352016)) (node (lf 1827023) (lf 8191246171619522560036) (lf 1827023) (lf 1827023)) (lf 3539285)) (node (node (lf 1302679) (lf 12214288438) (lf 1302679) (lf 1302679)) (node (lf 141300197695665) (lf 5682263784414951669772) (lf 141300197695665) (lf 141300197695665)) (lf 59930565173291) (lf 9060483112)) (node (node (lf 53330676293649) (lf 7114326088) (lf 53330676293649) (lf 53330676293649)) (node (lf 981896882577490058) (lf 7305604288900155785236) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007277) (lf 774704903452196892))) (node (node (node (lf 2483200005) (lf 1035927976698888232) (lf 2483200005) (lf 2483200005)) (node (lf 11476942986) (lf 134702523777060) (lf 11476942986) (lf 11476942986)) (node (lf 1728663) (lf 7674728324857902694426) (lf 1728663) (lf 1728663)) (lf 3522863)) (node (node (lf 5435957257) (lf 11543511084) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 828750301493461000) (lf 34638307581975) (lf 34638307581975)) (node (lf 59930162520101) (lf 7674737338654227218470) (lf 59930162520101) (lf 59930162520101)) (lf 3424613)) (node (node (lf 12416458889) (lf 1026920777310273590) (lf 12416458889) (lf 12416458889)) (node (lf 14161600707) (lf 7674521151578461880332) (lf 14161600707) (lf 14161600707)) (lf 15906480301) (lf 918834388870463542)) (node (node (lf 2886000675) (lf 1026932872340865100) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 8781415872393642328084) (lf 121509793849485) (lf 121509793849485)) (lf 3162371) (lf 819740899725983772))) (node (node (node (lf 1122313) (lf 112155823800360) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 127555697860712) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610245001371) (lf 855785095008075808) (lf 122610245001371) (lf 122610245001371)) (lf 3391803)) (node (node (lf 1543675923) (lf 105558753935412) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 7674593206973476683784) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 61029942616135) (lf 1044939579503476798) (lf 61029942616135) (lf 61029942616135)) (lf 3375481)) (node (node (lf 1286173) (lf 7114227770) (lf 1286173) (lf 1286173)) (node (lf 112163408068740) (lf 7674584201973245181964) (lf 112163408068740) (lf 112163408068740)) (lf 811059) (lf 1106004)) (node (node (lf 29139809902597) (lf 1026940568519573594) (lf 29139809902597) (lf 29139809902597)) (node (lf 6376005711) (lf 8560226080294565445652) (lf 6376005711) (lf 6376005711)) (lf 3260681) (lf 8412580074508629049372))) (node (node (node (lf 9887797121270329483268) (lf 15301640232) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449468971) (lf 828739306377019400) (lf 7449468971) (lf 7449468971)) (node (lf 6241820701) (lf 828753601907441700) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 29139004465157) (lf 125351037141044) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115691372703) (lf 7305766411889671651336) (lf 106115691372703) (lf 106115691372703)) (node (lf 1071984270166999206) (lf 7674728344649111994430) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 1026926274868314176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729796874311) (lf 7305793435686459179020) (lf 57729796874311) (lf 57729796874311)) (lf 8121147447) (lf 774704900767809564)) (node (node (lf 56628540203047) (lf 134705744666728) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 8781415873493153955862) (lf 16040714439) (lf 16040714439)) (lf 3277077) (lf 1026906483659014172))))))
set_option maxRecDepth 524288 in
private def p22319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84602d8210847f01d411f423980ea08e211ec07504790dde02e8376812301c4048408f80e2023a269c57b09a5136e2bd84da89af15ec26b44d98af613620abc07302ad0556039815482b701cc0ad4d37809234da723c0d31b3d391629d85aa9b6736cc0314e43848207aa6d8c64f0c7b1b5431e417b817a36c20bcc17b0b5205e25d5c53f04d12d5e5ab816302c22cca5abcb5702ca2eaa148c27701820c2c1484e41842a0a4a6e5ce411b960682720c2bf1ba938fe6cc866f8d5e19ba71ec59b0b520c8a71dc0df022538e6170829e8be707040f840c7838207ba022c0c70089026e2f9809a80df007400a806e9c6f03641f880ae9c6b03646d6c3f3015d17fe6d6807e8be31b442ff41198136082c2f882bb023138ce15f81128d0b026c2f886dd0d0a3842340c68100c938c66bf85d89c5f365c70946818bb21bb43408368840b081404d4e2d81b238aa346c6ef0d1938ae03a80ae873b01dc1ce45ed813617b437685d900ce000c6fb4e29813617b42f886ed0dba17643428e2780ca38960028368874301dc1d04e23865e0da2710c05b015d387e051829c9c3b002c1b8462f857e18ba70dc0e51c330afc3234da5813617c436e86851b49385e018807e8beb026c2fa86af0da6152270ac0a3053d37fe05e83e31bfd384e1ed832f1c130e041b546919c12026a205c691081538461c0836e9c1f00241b44e0d80ee02ba705c0c9015d38262f885dd00cd381e05680a1083117de2fb809a9c0b090414e4e03806a0192700c0a1053937fe11383830b8137f601a822100c537ee0df8df69bf309041494df783e6080a36cc6f50db2158a6facd891be7085c01a80629be3088401a829100c617743224d899b1217626f7c0bb043609d43174ded806e01926d0c0370712019214ac30b0529103e251840e9ae7028417d8309053d18be6cc86af0c5e080400380031ae536662f086091b4108166cc82049bd71804031466d8da219b26f4c3091bcf090414c4de581be04520a6c0e505ca0afc0a68dd50c1b181430645ef801a026c2f785c28c731abc31c4dd9838637626f1c1c304d91a2e338868a9bc30c4c14f423b80e2095c11d4dad9b5a026a6efc04d04b637760e181ea9adf01d46b74ddb9b8a0c426ecc07504aa08f26d9cdb30341362e0e08d8a9baf17742f44dd581ca044a6e9c2e50469374614683109b9f032c14f465f8dea197a6e6c0bb0342044c6e5c6050c353726050829e9b8f035414f46018bb21bb430081169b8b1b8c33b45cf8b9e1a4a2c2c5851b87165437086f50de537066ba861a8c631b543184dbf827a0c92094c12b02520c922e9c5d30d391f4e3e9810112bd1a8e37a86a28dc71b943714dbd8bea026a34bc6f50d2d19762bc82a50569175e18685d70cb936ee15282b29b730fd40574db7838207aa6a9c579054a354a319c6ed0c6536d601880628c571b743154db38c36177636e85dc9b63086c6d84d538566354c17446438dfe19722f3c5e70c860a4a6d8c03300c536be37785e69a47158c2ca8d230dad18d637786349b3336643154dad8bda1bb42f24d978d16173e04d85cf0bed171e2f8809a8b83026c2f685f10b82171c2ec86851b2e019a6d5c6dd0d09359e6b382929b5317042f6809a9b4f06fc1014da589ca368e19783709b43018c00081129b3f012469a46438dde190a6cec07707de02ba6cdcd9b0135181636e86049b3718146ccc6dd0be1191e04d85f10233171c30281188b9b17343234d97800a0daa6cac6ed0c01364e0f088929b230fb46bc4d8f806a02ec6c6c0631acb026c6b285d89b17016c165820a9adf072411f404580ae011403746279ade189a6c4c5c10c0204526c3c6ed0c4d36161368d8384e2360603a81c3047d35fe37686809afb026c2f885c70d0a0da22f7c6ef0bdd35ee2f7809a82b301cc0ac4d7981ca35de04d85f11aeb171c30281149ae7044c0318d718c0235be37685d88bf71bbc2fd4d6d80ea08ea69ec0771a7935ae2e6862e8d8f1bd436341f38c5e026c2e685f483db07b400a81f282bb01cc077815c9ad30a446b3c09b0c82359637685ec9ac7016c0e0820a8de31bc42ca4d6188060f326afc07302b9196e1708121055a0b622eac5d50cb5354e6a9865c9abb072c0e6857088370bc4243841a8ba7174c3744d5b81060f5a6acc57d0a16160a6abc14b02d1353e6a7865c8ce71b84325c6f50c95174637185d10cee0c320e3c1c70059175e2eb86728cab1bfc32a4d55833a0c3a6a9c6ff0c9134fe15a864d8b2a34fc32645878ae6161a6a8c2a303f60b0a34cc6e50d311a8637f86a09a9f1bfc36f4d4d8c22352e372864c883706c4041817e88231044051841a9a9301dc1fb833d074119a637686689a8f16f417785aa9a8b1a1c303c6d10c0d13ae1bb84eb0ae1350e05380ab005935062ca86bf1a7f1b9437b41c7838a071c2b84d3d87f20e8269dc401015d1aa637686a89a730fcc20c4d3780ae03440374d3580ae01ba699c0d51a630c7414f4d2780ee0cdc6934d2f87e234b602e833506ed34ae1f884189a53015c069806e9a4f0ecc1f783989a4b165418686f30dea19d2691c6ff0de108e60e482389a4315cc2c284c71a3f1b8435ec6f50d79084e27d82129a3b11bc22b4d1b8ae614542c44d198ae615fc2c34d178a62221268ac58f05560bdc17342138392084a2c1c5730b05) (ReplayFast.packedGroup 6 0x3b7c3a580a5060e06d4383873d08da15cc2c7807100e6091c33e8675061e066c3b3812b18be30d2123c5a90b4a01c403a87450e5609b4137828903aa0c3433a864b1b761cba0dac71508da16a42d285731dbe1d2c2c7811100e201d4155857f036a1c2416286570cb2197c33e86771a2a0c34144824704da1c0a0dac0a5060e3b7c04e8071036a1d9c0958c5f00e630d23b3c07100e62d4c5a447158ece04d4098812d1dbe1d2c38a8eed0e0d1c563a58c270ece04d4098812d1dbe04447768714984f110c76f874b022216f45e38c270e0e2e9c774c2f50b6d309e3a5812d026a1d9c0988eec978f0aac152872e8ecf11a43b34ba78afe3ba25a9cbc7174e05945a947158afe0aac2b9858f0e1e1c2420f847105ee0b1432b865f0db219f468a851f0e292d265a48c26973b194c5ce4eef865e3ab2776c14b1dd701c40398c25168e059c5cd4ee9858a161c2eac5d50dd51d1629887449dcf10641e94ee5854a34fa771c0210022043a234c07700e6109c23446e58afe0aac15a86e505893b860d783249dbf01c4039812d026205e25a6c16702c22d3276ec09d05393b6e20f8e8b9d1618fa76cce9708653b5e2d483289dab15cc2c186e10d7a19f42ab84c6973b1bac2c14b49973a059c5a44bc782c2058c5964b73986a2dcc0b28bc698bf2dcc0b18c5e9da707241064d719b4235c4089485990de217c1a888589da315e4325867d049e0ae20e8c1cf03a215c2767c2731b793b360e0820c9d9706e42df4ec981aa0c7414c4ec787360e842418e7e9d8b0a042e34ec3831e0552760c0d5031602ba75fc189062e0c1a75ecd1f0b05132625784c89d770e9c1d28b2e9d7315cc6e18d189d6f0ffc2d94eb581ae032459a4eb387ba0e04718ce3106dd0d0622083410b6613d41bb4d279a4e2cca758c0df01ca2c7a757c0f31abd3ab62e185da9d57133c0f84ea980aa00b2753c29705de14fc042826c9d4b0fac26f836a8bcf179c03f4ea3814601bc106436587ee0d926cdcd9b022d3a860c783068d6b11dc25286b30d6a1a5c3718439086a0dec2a985829d3f352c33b4e9d890e02340c14e9b869210ca1b2c33d06ed0d761ae801706c93a6602783bd066e0d7a74bc69d0dad157634b86bd098a15742194e958242112a749c6950d8a14a219cc56b09aa134c02a833906bd3a463308d4b0cb93a3e09082d89d1b12dc0164e8b8d3210d2744c6e10b0d3a1e35986b50d2e1b8c21a85530b0d3a0e74182b49d0b12dc25a802c9d0715542c34e81886a10cc07c834903060f5c0cd8403095139fe21384649cdb11c47364dc59b8a0c3a0b6c10102d939f617a830e9cf716542a785869cf31bc4152864305d939de24c85b69ceb0a941764e739b86161a738c19d02d539be25785289cdb107c22d4e6b87ce36a2705c0711c1539a6243841b05e202bc038817e8c33068430c807a9ccf013c0484e6580a207c2731c32f07060dac718ce3100cd1b4e3698d450225398601c80b51cba397e71d8d950bc939760b3807a9cb715ec0f84e59806e0df41b58e3100c9125e24b8e57884e118a077c18d01de055272ac53f07a9394e0688e51809634d2727c0b9007a0eb403f4e4d89ea15c2725c3131c3538de132835e9c5f0c8418d85aa9c4b0fc41bb4627837237cc31382009c37036414f4319863216aa166c19306260b341834e098b7a16d231bc1bb046e18dc0f24da3834601f430ccdaf0c3117f62fe85e89aeb0a941734d539b12018a68ec0c908311bfe26e851a8dfb36a42fb85d90d163894033440b9b52102a306c15f021d053e08a860d029d1bee00e81ea8df30ffc69646f786560daa135c3ff015d099e13585a704cd1bd630381148bd703942f485eb0c0a187408981a105761bce18483068ddf0cd41b0433b9aea17a2132c33b067215c2049c04d04ca0f2c04946ed80c635c46ea46e58caa192231bc6230c6d1b7636b86b70949046602d811889d7017427546db87c638ba207c3df081d0a5613b82948dab0a0470d46d387ca368a368c05d1c6d1b361ee8e088d97163c6a945298b1614a2293c58b0a4d14962c5852488b3163422c44558b1a1152264c57509910ade2bc82b6856b15e415a42b98af20ae221cc577087110de2bb8436886b15dc21a42b38af20aca173c58f05cd116e2c6845a88af163422b46bf8b1a3472176c58f05d90bae2c782ea85d3163c17445898ae61622219c577086513162ba84c4898f15d426346598dca196235cc6e50d7d19f637a86cc8c771bd431d460f8dea183a2e2c6dd0b89188e36e86228bfb1b742fe45bf8dda16fa143c67d050d19ee33e867a8ccf19f433346538cfa194a30ac67d0c291ade35c86b68d4f1ae4353469d8d721a72309c6b90c251b1636a86ca8d831b54362468f8daa1a3a358c6d50d81172e37f85ca8ce319c435846938ce21a4a357c6af0da5109636884248d5b1b44356461d8da218722e1c6ef0b85188637786208b2b1bf42ca46d78df61652366c6f30b291a5637c85948c7f1bdc2ca45638db6158a2e5c6d70ac514e63668538884b1a5421242878c7e0a1a006c5cb001917262e4800c8b8b171400645c38b8600322dfc5bf001936ce05d8db29b7715e46dd4e4981a634aa1ccc0770731024e038809289ab15ec26a421380b6084a105c05b04150e6e03b839a873f01dc1cf420f80b6083a106c05b0419)) (q (ReplayFast.packedGroup 6 0xdc21c9c77b06fe162437086970702015c57d8379080a101c3af847708660e4c20f876487270dfc1c08057027a2a645548b1b0726050c5644393889a037c5658115156a180c22f868d16260cbc1c94ca78152006c6af4c87857e0a046cd4c858dc2320e32582b2955707846dd47678ece1622543ca75151229cc0b18a8694eb29d453b8165155529d60b3816114e917f603e85fd020d320662f8af498fb017402b8af506fe2bea554c05d00b2015c554837f15452b2602e805715920dfc5614a9380ba2a4c1c0838717a92a4e02e8057152a0de45494c5f87020e1c6704c458a7a351a58dc05d00ae2c6c688838b16152c6e1c0837f163530d629e85aa83ff37cc2ec81ff1b5130c61958e58985b017402d805715ba32041108cac984f016c02b8adf190608846574c238eaa0aca610c30917452fc61798e9c97cf192c15a4bc781be35da5d2c48706bd2e8e04f829e973712142d54ad180b6015c5cd8ba31906087c5684ba380b6015c10c822515bd2e6e02d8057162e331410b8ca4973312cc2804b97801e00740f84b918156027c20c46638b46198a5b3c01504152d762ef86870702389a5abc1b916a70a0c1014b4f9a860dda5a4c3ff06ed2d162798ecc95cb3574105434588520d142b84ae384f6081a569c483072a125a565c0e502c2053a55dcdc50b1129ee0748d5e8eef0fec1a2839a8eeb1a5436285248ed7016c1068023015d1d4e37086bd09891cfe299873e8e9b12bc262474582421d023a1c5530aaa1d32397c3010e5d1d06213846306ca112a39fc3510a1e1312347c3530ab90ec634a868f07611c96179853f011a09b2326c5790c9907ee011820b0e02029c03b80750a9a1d1c39287750eee07ec6548cb30a4632e239ac77d0e4a14543a9473199962df41228cd0803300643a5472d8b0212c4691401980321df2256c4ad0aea348a383c07700e6121423347058046082a00cc0190ed5158e2b181b58d3a10ca00cc72d036a1c0438380190e091c3e24383d28e0b1c04383857f0ae6163c03880750e1e11dc38285870dc2192c33e8dbb049e092c5b34019855615cc2c780a7014a0064038807305e206bc0bf81791cd211b424280f90e620ad432985950a6e1cd2383c5730b1e1d1438382f10e8211dc36b869d0d6e11dc03880730e7e066c0bf8179090a2aea39fc47700ee01c425484a709162b2c24384850e7e1d0c20f8a7b08652b2e23b807700e201cc0c08467157703e45a441b5836a1d0439681b50afe11ec2b9858f1ce614c43ae41b58e5a1c0423d8abb0d3a057c2c78071004200440da8101021e10d42a9858716563b4437041b588f615cc2c787471a321b840da867c957715cc2c786e90dae34643a24a9d974a2e6c0b18b2a94f70eb41d28b788ecf1b84325865c8e1337040d3470182521df4380874b0e121cb2394c72905691c2653d802304160bbc03880750e8e15fc384853d04de075439d8dbb0e53194c37585868e130c4c18e870905de01c403a80230ee2399454e826e8e1301c403981790e2e1c243b382e50e512a76392857f0a561ddc54e81e10e752a7625787250a22348253dc2ef0eb301c403a826d04ce14f432b47558d62193a399c2a305691c063a5877d02521ccc5ab87550e02050c5a947558046090400881eb0eb2008c105824100ea01cc6168c7d14f61d546424a7b80e601d4616802304160c4c7648b4e8eb3008c1058241013a01d40ed8759159629ec5698221053a329a53dc07100ea085c5718a9d14f60c4c7648ae515760afc0b18706959704fc09c87090e091d66120809d00e201d4039875916891d5610d8acb027e1d52394c07100e61ca43b34b5784621dda571c217042a2b8a326c64d1b752d4e77187088eab1d5438b4b4f96ae1d543834759849a0a746184757895e131a384c0750e121d5c0b1816517451d5e384807100ea2c9c0b08b4e8eab01c403a8b5d02c6311239ac5310eb11cce17880a7014a00640388073035e05e40bf8e6901f211b424287310cba1944329869d0e661d545a187568e67163c2b98b528e63163c2b987310e661cd429b8eda96e70e3c2924b57990e2fc415f8c7c96a714dc2ca4b49886a107c3a14b43883e10d259ec4790c7d1d3621a82b50e7b194c34f47298e520afc5c88be702ce2cf2094c1290ef91ce608882c48e5f16f42db472980e201cc6108b9702ce2d0a38ac2ef00e2004403a80231a8e198e72d826e88931b1433141298e961c5409484490e521d1c17b874c8e530bd404e829d0e511cae34a86b109891ca62d4859b1c7a04bc193470980e201d40398b451846059c5cc46e584da027414f465987c6398a224c7150b3604a417a85b50b6e112432c85a1014e0084011854d056212cc2b846598b4a01d403885a904de195e008802303e104a676f81290e2d175616285d50b0504a63a58111025203e43a386e50e7504a63a5871502522f1c384846d022215cc2c7867d0b2a195c33382e9029619643a1470980ee01cc381c427093211aa166c58f0cf906d639485310e7104a638a85a90b4a01c403a812904da1ddc298872c82531d2c38a81b502521d1c15585a90b4a044404e807700e201d41668317053a09bc0ea86591dd6195c5ab864b0cbe0acc17385210e7104a638185a90b3604a2381c767025e01c40398b728cb315fc16242478ee214b43bb41b58e2a) (q (ReplayFast.packedGroup 6 0xa4a54bc167152d096e04f800f04b6023a557c1bf0b852a8601c8a97816a01f23b0c161156117f60b38da286cf00e405a85fc82e302ac04f841906ce05c402e80570ec22bd4579837915f12a5602e805715822b1c1bc8ac29527017402b8a9316062c241c28b0c952728245838379162d1d861b38171027a1d82547c37915bd2a06542837915012a26575837915dd283602c805715420de45524a0986fe2c123b0c05715262a5a21dc2bb022d0d9e5c8843b070e0d9c02e8ceb027a2f62306c2bf1bdd173e126807e88770d9c0b8805d19c204f45ea440d8dce16221b3c38102e202ac04f805d06ce106438e436782e20df41c0813d17222f5a0fcc48f0ce2182a0b8c01f001e0d7c0b8813d03f10b0602d805715be030c55c42bd8d6a0c7a0fcc2c108760af41f48171170e016c02c840d0706173c5c88b93177207e459a83c907960c7c5fc8bc283f32e1c5c883a306ce2f0c35a81f9063f2e8c18cc31f063107e602d8bb900b22e4c1d180a90036121c241814302ae2eb40fc8ba086cf02cc018805b1772003c00e821b04ea0d9c2ff8bb30482133c0f745cf8156027c55a440d80ae2c6a160c43b057a0fa40b8805707020b0425185ce8583015c16083a3081a030c2e7c143151110362e7840c857b05c421d805d17220af45ec805d00ae2a541c58bdb0c1a0f7c05f805b176e171c2ee851d099e37cc5d8460d80b601745db827505022f045e885af86262e8a15ec13d02e107fe1188d1483f302ec0fc41719722015c21d805b00b218341f48171179a2be46048cb5070633dc3bd8137192a318c01a82170176018c2ec8d7f1b2a045c08a800903fe0dc20b8c43b0c1a1d8402b838106fe2a3c09b8abf0186128c02b8059153e0fa45bf8b87057a16ac0b88aaf01ca0454305867109250af602b8059153e2834504805b15ae1db415e8c8715fa16bc578460d887601745e58ceb026e3184251805700ba2bd43068c608ec310ec02e801f001e0d7c1e084830772329c6148c17179633ac6748c3708a604dc3b084a318c130a602b801f001e0d7c2418ca707720f0457c8a8f15ee2abc22981370ec2128c55f4c17803e003c1af84870782006c1c0810f1799174e2e9843283f303940fc4c0d8b0619cc15a4bf9817a086c13a8bf39b5235dc2ec800100c52f7e13d8da68c4f085c3134bbd8512086c6164ab182aa2ac25cec24d1acd0d9e13a81b9049a17fc03f83670bd218ac1014b97973a1cca5c3c01f001e15ec1b04b43813e0a7230ec4711685183600780bb00ba016c00d8381071633bc658877b192637cc2ef861d0c1a068a5bfc01f001e0d8429d835e9697318c1c08c60952331a41c08c6a887710ec3b44a8d8aaa0ad2545c6e10c961cca199c2bf1a0107e60b181f88583015c02d8a8b013e0a0413a8a911bc22a3215ec4e50506171c6d5837100120ccc198864705820af457fc5830b961b7a21dc057058e10ec57f8b1b97222a5a582c37b16092c3e257852d098d2bfe21d80ab013e106457f4b0b8966135257fc057058e04f457c4aa78a3a146c25984d88d6b027c28e853d053910ee21d813d0d6918be140862e8d6b0b1c055809f0d6a2a9c1c18ab588322f7a554c64b05712a9e16380ab013e017455346b5858e02ac04f805d0d6a2a9e20c8bd88d6b0b1c1be8b9117ae016c5dc877b1766085c35a443b858e02ac04f843b08322f3221dc13708751c9e393838906fa33ba393cce10706339a38ecceb0d1b0df4672443b858e016c02c801f0036003c00e8aa706fa0e0c5c88a5919ea32d46048c6319ca33dc21d80bb06c21dec2658c950d1a15c235ac7270d6a1c72553c0ab013e01741c9c41919d505c600d800f02e2043a163c05d00b6016402b801f0036003c00e840907260b1c52b8af51962301c676838b18be33bc1b0843b0996133c2b88c930d1b37cc2ec8d950d1a045a54ccdf319261dee2678b968ecb133c12e81ee83f300c403e85e90bca17743028da900c607e408945fd82ce17f23afc75f185205945aa475f82ce05845a544239b2a044a163c423070e0e4c20284070812017402d8059003e003c00e813d058e0d845498c0f1976037c08a86030c0e36bc2ef8df302f6326c669875f03dd0b1e163838700ba016c02c800f003a2a4c6078cbb01be045430186071b5e177c6f9817b1936334c0f5875f8482097470b8b7e858f0e2c02e805b00b2003c00e82c7198630645ed80df022a180c3038daf0bbe37cc0bd8ca119b207ac120825d1c2e2e1a163c57b013e017402d80590996133c1638bf919822edc21d803301be15c408a86070bbe018c6168e390036007415842c7899e132c2bd805d00b2006c00e875f182e2fcc21d8df30ae217643b28c0d058e0ac23b2c2811b511d7e2bd84bd00ba1d7c120877b1be6327c5d8843b02f615c46468765058e0c4c171477b80ba17642ed8d950c42045408b8001000e037c6d48bb103f207923afc09f00ba1d7c2ec8df3176205ec646829906261d966438c988ebf017400e8d95022a037c6d4827b047a2ef2346c2bb0561108e1c9805700ba2c2c2028409027a2a5402b805d00b22a8c06f805b15ba35dc1418281161e16c457f44218a7e02341eb4393880a0dfc1c083790ef61624370869707261d7c23b84330846108420f87650d1a016402b8499154d1bfe6cb83708d1b0454305868b0dfe) (ReplayFast.packedGroup 6 0x37943018daf1c8601ea0bdc3830702037c02d85d302f633140fe8ca48ba702ec1c0805b16c637d45af417b81760df41c083930066037c0bd8d53057a309a0bdc37d07020e4c06f81fd15ba05ec2e1c2bd191d16be1be838107260e0c06f805d00b62a446278c770b5e2d643bd81fd189116be2d7877b189116be02d8c4f006606e42f583cb077a0c7c63a8c5b065e3ab40bd41fd816637d20abc171011e01fc1c1838106fa00cc0a180df00ba016c00f800f02ae2a446278c7706361dec1af8b5918920ee40598df303723bbc63a4157811e0e0c1c0817101be055c18d8115003e003c1af83a3017600cc02d86030c0e36bc2ef8a9700c62d8c5c582170ef62d7a0abc46d011e0e0c1c0837d02e202a400d81fd090e120c0ab8c3f1596058438c870d0b12107c2e943998d2e10ca0fec08f06fa0e0402d8cbd017611b40b8803301be02ac00f85af090a0e6468583e3065e04546bb86030c16170c34581fd06e116be03f808f06fa0e041c1805b197a02ec0b8809f001e02445c081670e221c642c486e90d6e12941f48c8717f233fc2d78cd487272e1c532426184ea095e0608d7680ff023c0b8805900ae003c00e8257153e037c5c88af906f20f7463e8af307262ba403f8039007e29fc3b28acc80ff18841d1805704ae05c402c8a9f01be2e4457c808f07ba0de4579839315d209843018daf156a31f402d8ad71416027c5bf877b159a06e42e1832f15ee0ee41de8e2f14fe02e46f3807e8c43015c12b8b9115f2023c1bc85eb15e50e4e02b8059153e016c56b834b84ea03146bb432187460d7a130c25700ae05c402c8de5153d095e12b80bb017a02cc047838104c2333c5b6834b18ad0986055809f0832017404783810e3a095c0598b7b01762d2c52c82608637007c00783c906bd098604f800f053e0a740d783210636098404883c90b55095e04783830702017402d825717221c7465a8cf71be60e4a12bc08f07060e040b880330156027c02e805b00b200742ed8daf04ae1c9c65b8c0b19ee037c20983a307660f0c6798b7d065e01fc5578241047a332a12bc5db04ae2e443108171011e0e046d78033003e003c1af80a900360e8c1de8b7b00fa057c0b28155187118860b8808f0702016460480df00b632d42ec803319e20cbc76583938ef6325212bc08f06fa0e045c88ce4811f02ac04f805d04ae023c3108c5f0725188612b805d011e02ac04f862119de0e2c1c94621811e05c402c805d180e037c08a8257011e01745c88ceb017e016c65886070bbe2a622f5c01f001e0d7a1a5c0ab1a390b1e126807a811f050c047429985320e1c1c48d0e853334141c58d06829b0e24531408f84ae05c402e805b029a3184626808f18b20b1c5a1829904ba311c10b809f00ba02ac38d84130e3e101c63742999686098402e8a39063e0f141e48298858f017402c8beb01be016c6268033003e003c5aa80b30ec20b1c2f4807b00fa09041d186fb188e37cc0dc85db0b860d2c1af8c68858f01745aa80b300b22fac06f805b189a00cc2ee860500c637cc719821f188e319c638877b1c960a66634838718dd023e0b8805d029a095c054801b0532057c163817104ae053402e829902be016c626817b0bc2173413a821b017a027c0078df9011d0a6602e805917d6037c02d8c4d02f617642ed86210bf636bc05e8033020e0a6463785eb18d20d3c1a6807d155e2d546298ddf1d96311a2f5c05d003e003c1af83a3078601f45aa429980b60174626821b003e003c00e8403070e0e2c5488c710ef60d8462384bd037207941208243047a314a0a6cb911466053412b817100ba016c02c8299197e305466b833381be2b3a14cc25702e202ec019805d00b60e1c1c5825b0346186c2ee806315460a640bd8cbb0ef6330a14cc05d19a61dec66c414d956a0a6412d825707160e1c0a68a3302e202ec51683330626068c30d86051c760aec171433382e2095c5198299070e0e2c0a685eb145a037c61083328bd7017402d801f001e291465d85eb198528b602e8059003e003c5168c0f183217ae5d282bc866700cc02e8dcd1b660afc10b8cfd1a061dec64c429994662e4412b817100ba016c02c8ceb197e305406f8ba306120c4c1998dcc829b28cc5c8825702e202ec07c805d00b6016402b814715ce2afc65f8c151886053418483131b9634020a6c05900ba30540198add00b2017460a805b197e02ec054809f1be6327414c825d1bb209045c28ccd00f605342f58d0095cf006c054815495bb037c6c44a33972205c4054805d0036057c0b08a3302aa310a519c01b02be02a40b88257070e05545194acf9b1205ea561c01f001e120c1af4a3382c2057c05d805d013e016c0078a330ebe30bc61b8c3d01220f241de83cb18820c7c1ed8c33158305ec13a8d64957f096c3884ab582e203e402c8057028d2ac66eb817a95472ef402e8c2d042e323237dc00f0df52a0e04f831905311d86054805d0036057c163c1550ebd095e02b805d00b22a8c0b88af502862b0c06f81150c0a186c5c88b090186096c0d1815f02ce095c541425b89460b1a12bc05700ba016455180df022a18242e6825b04ae2b9a12dc0c300ae017402c8aa301be0454302861b00b62b74054801b04f635dc20287610345095e04f800f011e090402d805d00ae2b7412d8257159e2bb410a82750182)))) (q (q (ReplayFast.packedGroup 6 0x14bc44548c1918214d429988b09183230429b89be915f14c429788ae957f040453a47f18fe62afc3f884790ff92afe23d848113591fce23e847708fe1fca55ec04d01212ae6144826894eb1d0c53a476983c221c221bc769086d2ade2bc8e72956b3a5c21c4ab3867a0fdc1cd4ab18a5a19f2557c58b095e14b4556cd41098d2aa61518c848eeb162c257852d0ee92a961f7841890fb1454285887c8ce719cc2c44aa38a1e23ba550c50f0fdd2a7e1d083ef07ad1b2636486b90e992a6e0ce8a9985ee215a54bcaa709b52a56013823e94ef02b453b4a938cbe2a460a48e74950b2a142c44a8f85120c42546cddb0b0d2a2e2968e6e951306a40574a85890e1b8437486970d6e3a02541c5bd0b652a062c584b10afa2bfa53ec58f14f315e47724a77847e00ac1d04a758b0e10d6370864b0d2e10d2532c0d70831298e6428588948b19f431f86e11a962a342c14a39903604044ed4a3395521b82516c42b0ae104962b5812501ed28ae21580f6941b3a7c188440b818a102a00bc01703e1282600e823e91db0a5c13848db9516346242bcdc51a311fa61ad81e909b11ee640f810113b91e8e6a582b48f2f1b842c1470b801e1c2a3b0c5750ec11e3e0ce81688eff028411f802702a91dee0ce898c8edb206c29688188ec3162c2968760886b10d43b4c56105691d962c78e788ec312bc74947279b86162238fc58f0b16236a38ec90f0a5a244a163c0c1058d024e05a80928cc7167c331471b817e2d7238cc0bf1d651b6e05f86da8767100c1d945cf8076173a388c38314111c3601c8e5c8e1309f46e9440f8186103a14ac0c105291bee01c8a968843121c21044c98a5a132235ac0b31c2d18862de862080f713b403d462389ca17b2310c3010b691866013801303e117f61598561086517ae0248db68523090c14845d387f615322e1c1bf15c516be24c8e7e883b014408743c599e633ec2918cca877b0ee44fb853313850ee6297852d13810ece1c08298869712cc27e433b81a20a7a18dc8ed133204043f442c186aa0d4c42b42bd88ea355a12dc4bb005905c62778b48811f023c0b8879703c21e8a0b8c1db03ba1ee2047c77f0f1e078c3c0407f835e0bc42de832480f715942b58d5d041900ce29984c4803f13945a9400f80b2015c03d807f011e003c00f81431535007e055809f08320e0402c814317d9003e02c807b00fe023c0b8805b04b600cc1be838107060d2c00783a3003e0b045c88bfb183a2cfc15e8a9715623002160c483194e2e441d1805b00b20b045fd8c1d167e2fa41dc877b152e038460d833b17e9007e007801f06360f14160401f8156027c20c837d069602ec1c0805900b60b045fd83cb077a0c7c60d8c0107c62b02007c0ab013e007c007841306be0b021ccc4870305096e02b807b00b22e44552825b0ed10b1e0b382c6869701645c38a2a864317a431181e485830164506837d07023042130c41d0865069e238841f0865055e37080b988e2107c1cc4093807217f203dc17101be01fc047805b00ae007c007814300f6055c0498261034e01e401c80b905820c84561835f0ef6329c1d1848714ea2afc03e8ab9158a2adc19dc5e5065e3b2a190c171011e01fc03d809302ae09840d380790806007c007835f16fe0f4a160c37f00ae2b2458983a704b9069e047817100fe01ec0ab809304c20dfc1ee8403170e050c02d8057034e0b0455c8a7915c2096c18d8321057a2b52190c05700b6050c55c80df003604546bb860504ee186c56c81a302be05847618aac834f023c0b8807f00f6055c049826106fe0f740a180df0642030c12d81150eda18146438d770c3609d40d383338ba21622190cb7f07ba2e1c06f805714ee0c6c18f834b157909860a18057003e003c1308b91158e0c8412e426197222e1c0a180df00b6015c5888adf158e2a141f1832f0636098457781150c161a2c1b884e3057a2c5a130c05716220f8c02d85af15bd024e0ab801f001e0d7c0ab8b8700fe0ee41dd831f02ae0ef41d1809300f601fc0a1808f02e2015c1308ac7157a29dc1ee8ac9018a00e402b805b157209d42ff824d0ef62ada130c157077a0e8c049807b02e2037c047805b00ae0ccc5428a7914fa0f74130433382e2097606f825c81270ecc049425d82ce0cec55041fd8ace112a0abcb91011e01ec02b81fd151201fc0a18a95018205c406f825d02ae096c384415782ae050c54a80c101be02a402b801b066638cc302861b0342057c0b0815515650cce02b8143152a2c0406f8dc10666068212ec05700f607f40478a8900fe050c54a830b0b860f7412e8b008b87015c03d81fd011e2a2403f817102862a540ab85af84ea0e4e0608bc68667015c00d815f02c23b0c559425d80ae0fac1f48b190b622c520fec07b00fe050c047817100ae2e4454a8a930d6a2d0c5d18aa704820c2412e8a810072059c0bdc0b50c31055e02d8057151e2b6a049c0ab013e104a03dcb91011e0e0c1c0837d02e200cc03f814300b60e4c0ab85af017601ec0498cc5197a2b7403182bd0ef6309a049c0bb06fa0e041c98333012605ec56e8df30b8505ee05d83810066037c5688d5281270ccc1be838107260e0c04f817b1a1a024c66d825d150505ee1be83810726037c3bd82bd159e335203dc37d07020e0c0bd807b17021dec5c5407b82ce02ec019800f003a) (q (ReplayFast.packedGroup 6 0x142663f85091071322e29d84da98ff059c41c4c2583820b54105462387d6188a5cfc54d080216da2ebcd1505ee175a10cc219192e334410a8cb684332e7c111821919552e7e645821d18fd2d462de8c750b6d2d1e2bb847f0cf927d65988ba902c62e7a41ccb5102c22d1a284c1651849141e2838509110d20ae440883903c620aa488c1db03ba2442283c9f50a0e21fa444c889119a076c44b488983c2077444445078a0e220a4fac50d0a2227d2284c9f90a1227ea289c51313f10c8601d824d0642173a382c705015d3336113806a998b086c316447388e62022661c2f102fd07460e8823c99830aac1744c15805600a460a4cbf809207c40f58cbd8a7a134a57ec1c90415002e0058df695ef2bf42a88af695fb2bf42c14ad98af22b6265dc4b906e61402556c5751daa15442a78aac997312645d94885910a14bc4344cb381a6015c0cb8dac99630f8c7114caf9cbe1bea653cca70ce932b617a89aa899307842644ca988ee29d2653c65f193d32860808732993f0a941744c9d86fa343264dc4270932112a64cc47f0871323e2c782a50b950b7e280856d05bd30460e8823e858f13ec106403980720b1a56fc08d1821149629685248ff72b7c3fd47e98a7e1fa23a6c52d0e99173e05b85ce8e1b02d43864bfb890a2fea62bc53d18ad1cb62c5872c87a30a146b943cf87a216941e7471b870e37b2316c62d0bbe018c00182028d031c6c1c08607022a00240008680941b283432e4ab58aee2ad2646c297015d3216080865c9907014c1af4c7d9a9a19721cac39508c531d618180ae98e3067423d84a698d714544424c6993fa14bc4e24c67847e09ba476c08111d9316e1b28e25079931666148a2c95b7136c26a84b506bd264e2388ada81731b8405c88ac931f263c23b847d1325315e25b81e709a9314e0a9810b03011d961188764989f08c412841df83be36ea626c243061931261178d74988f16740c14c439abe05fa61cc0771871310623b84a8987f30a43a84bfb82a62fea3a8c4270ae107162b681c50ea130f60c78d5e98730cdc0164c378a4608da16bc2d7026a0b7a0a8c15108c930ce0ed8228985f076c6dd4af586fe0e2c57a4c29855a30a2616c11b028d2a062b98a809767109c5d94c29855e00b2613c479080e12a2611c42b055e15c2610c2a514c5306e046870e9833048416e4c178af21d9260ac2b104c9049e093844a81db03ac0768570951306b45444c11890e39525d9c48508c50d1e2148346937b26f423b8bb2981f049c0cc4c01810205fa5fdc42f08c92fe61348081053d2fd61798081052e09b25f6c22f071a14a2292c4af0a492fae287851110b92bde57b84c684b715c425c825a881b103426344c9984613225f4c52d17d12f1e2b684fc881b1ac42064ad795ae1b82364c6c9178d1d5e3ab858895b315fc56c4be98b061d5e68f8756976f2edc3244b15962a02ba5edc35506a6265243ac86308e621d2044c08907312f5e23b890097a305240be4aff95fe14c429688c2978f12bc293475583c21d525e1c47708de27223aacac10eaa1d5a5e0c1e313cb308c3ab48c18b1a162c4f2412f8b1a162c4f3412b825604bc0be426b80ba09aa457c8af11812abe2ba8aae8ea3134c02a81ea801f003c3a843f9871a35821cec3f907392ef6214857097730e341a483cc976f1a8422b49bd937a274a479c47908ee23ca4dec47d13792ece23c89b29763150c2d94ba58966135a4dfc2e11d1d26d622b89ab891616da47cc9b5135522b645685370a5e22e2456c9b10a6222b2448c9bf11f2224235fc41f0d7d2c6e00a802b06bd26ae58d847908de26aa58dc9ad08e6271a05cc0b91635263e4c78479132d2d2e5a586530566156c2aa8e72968715e45a14b9393b614c445d4b9190f214544d04b87834e241a5c0c2a30afe0b0a5bfc47708e2278a5b6c9e3083e27525b1c07100ee02740538ee696bf11dc21c49cd88de27325aec5730cf92d5641b851511dd1c9e2b9872691f314dc47c4b538af234fa49dc58d0b1624ea5a5c6eb1cf52d0e2c486e314c6156c31f492988f211bc4944a9f953e0f52463c8c70a5e14c445948bd93ce14c445e4b3f93fa14c44644b1b918e14bc4db4b198a62226a58ac1b1064d2c4e0ed82b2927324e4239892a9623052422d4b0583b62b02580c57f156d2b6e2c68ada938719f433a8310918f270c29b88c695ff27dc29a88c68f471e8c2a7855b0e512bf669086e10abe320a57bc555184528ce51985888f1f11ec3c7481583c60784415480b9016278c23a8814901711bc23d880a95e32bc43db847512092bc6237847b0f691e8e2b987a295df0a8c3944aed8ae639ca575c7db08de1f722c2c5730b091e8e55b863f0aaa1e8a574c2a314c51fd6574847908f61fd2574c9b909022032573cae711ea12043db4ae788f211ec3d84ae38a5e14b44d747fb8ff611bc23a87fc8ff7271c23d87fa8ba317442c14ac58a5a3af43a646c385122b120dac1b50d852b7e23f8ade95c3121c6ad4adf88e211dc4024add80aa0d8256dc41f158d2b6615186d91d112b5e1aa855c95ab11c423b8904936b11c423e847713692b4623f8abe959f159427e486f83b621ba3e1c4770f852b2626d84d506b63a32130c57106920982563c5771db12aa65548d18958b066c1884ac383c62b0615182b2915f14b445749bf8a62) (ReplayFast.packedGroup 6 0x182c303868b0bbe35d4539838300d200141b64659964608941b5c36b16710f461e88b28888f0aec050820b15fa07045938b2304fe111c685806f14e5111e15d8afd164e09fc10581c11646005410880a11a6a29cc04a8d8f16720fac2798b308687025459c8a7301762cb405680a106860aec6b18afd04222c8c59384f309e22cc459d83eb1bda17747018381085f106459a4343812a2ce453980bb165a28641b58b3b050a0d0c59884f3041a111c59b83ed1b350dae05684f10a990d0e14283eb1b35025653980bb165a02a40528a19012a2cec1a1822516462cac0e08d631d9a39cc16482bb09ba13dc5988571070638a459b8191163e3ac46ea8d710c16181c597868b0bbe0994032842f000a1b341b58b3507c6349a1a1c095167629cc05d8b2d015a28646a082bb1ac62c8c01a821104162bf403184dd09f62c9c2ee8d5d166237b432c83e916660d0c59b4d4194e602ec6a08b23006a37aa6a0c095167629cc05d8b2d1ce62cc41c18e2900d62cdc2ec8191187336546ea8b1e8c8b29cc596830b04ee02ec6b18b231be209041218d40812b29cc05d8b2d012a30e459482271c7e0a5415d86451ac617746b2cdfd164530e653980bb18722c7c0c88b3707da025459680a9014a28646cc822516462cac0e08d631c523b341648b3109f215c407a8265165e35946d04d99966e0fb46cc82bb1ac6363c5914d99965a02ec6cc866f07a138fe05d830b044e38fc17d4e7389f63b32714c0bb01420e0c1f48e2904ee09f45948b271cdf095414e4c39812a29cc61c8b3109be0fac1c185c1023208940e08b229873066c08881490332286422380e5012a29cc08c83e107ce2cd45998e6f067a02a439a8a731432358c15d8d71165e01546978c39185213e4516411981ca046204aca73012a09fc1428279164e2cb459481c90326063c58e8b1f1bb239be5918035044a1bb4732c2bb0415354e141821f07e20fdc59a8b33071602fc6a94d0b8312065c5908d0b166d38ce13f8b3b04e62ca438c8e329cc71cd472f8b2d1cc636ce6d98b269cbf09dc1428e5e9cc709cc13f8e5f96522cec06c83f51c41384626e8e109cbb2bf45934e3981a238e45954e5983823aaa72acecd0422377c5914e43857e171c323862b000e081a38cc4fb166213c459c80b10146028404e871914e6034c70b8b3516520f7413982430446359a38cc4fb166213c459c80b1006a0e0c11280670bb2178438c85cd165209cc12182928e33036459a871907ba0f8459884fb16751c6606c8b35006a137472187191661390e05884fb167609fc6d44e3381a229cc06a8b2101b22cd40588e33164a390c720820c9c8702c40688a7301b22cd406a8b211c662c9472a8b311c86083272ac0d114e6036459a80b10d01390e05880d114e6036459a80d5164238cc0e68b249c8328641ee83df1662111c59b4e3384f6085c6c7862f07be0f845968b370b622cea379c27304861bcc6f84e2f9656362c5914e2d800e080a713c4f31d460dda711c09d1a69385e02b80d1015d37d60af81549bdb09f42e34de784ea09ec5948e2d164d377e10b8b2b059e2c92132c2651d51376e5948221018a09e4769829304862c9a6bdc3131655189613e81551af6189458f41cd943207340e58d1e99670fa46598b369baf371c6e9c31d1655373605f80669b9705045394d7384863902367cd73164a1b3c6d58dc309ba3b326e2c2cf1655370e1c083eb06dd2d9e5b38d349b8301a410f8225164a36de6b18b229b672bf46d6c2cb1655369e2218b1c827f04fc5954da3842a086c5918a731ae6391c59a4d739ae636265398d75828a2caa6b9c0c50506086c311c3810c4532ce1f183dd16662cd403b8cb29ac30fac1f68b311ab7110459b4d5784ea37dc6b381b7037e090411e8b269aa70f6c2f64d4f9a7e2c726a6c2211645350611c8b269a7f04d45954d239d22327a54ec2f30102060a284c5091539347e21e8570888f111c6ae4d1d817606820a8c48502a117ce2bd85f28c4b18d438445f18be21892688c053021d21ee0f0887a9a1b3b4c766826e9a170fb46c74d0785c62972682c0f302a92c1e1c08379160d340e0ce82bc96c711f455b445d820211723b0cd191a9e34521c7c38f0ec11dd62ba8774853314141c18298938711ec2c7819d138527d629d8b628ebf1d7c4fa4d01814a00641834cff884e11aa564c53b15910ac60158029056133f629d84d28eab14b43aa4cd384de28265048e2a8fb325f423d87d895d7164c4b2c51119a51f4623d84770ffd0ede17983b68f9f1f444b2847b0f9d1f4623a846f0fa1260e575847b08ea260a048c26f0196024267dc4990b6503ee15480fb056933d623d867c99db28546768a6c8d6b375c35a4ce987020e1c6748a6899db0e045344663804601d400880710cc600622afc55f05652c560b3808e882b15ec28e43b7991a2c52066c3b7019a0fbc20a47978a6a1e5a674ca6700aa3362670c1b904ea080a4cbc99702021f9a33fcd7f0cfd01f66d7807c99b7012c3774cd98af61bba66bc72f196e188255cc2f71a2a0c341178ab888bb11fc5a94343868611741d04cd581da00b23cbc1e315ed15762ae879699a7078457b4ccf8a7a135262ccc59005932de2008ec0995712842db42a7854e0ad20d2c4a3034931fe2d285a702fd22c62d285a904d920e61d582491161))) (q (ReplayFast.packedGroup 6 0x2c7407880dd0576103e32382af8bbe2cc408d8b1d01ba006c0108061016202540578b3507e60fbc59b86d31665062e0a4818b0236009c207820e8317009c0c58dad0415062e08d8027031602540528b351652082c6ba8e1b055e0b64539831d01762c820c5c18b167213c422385df16622cec32cc3eb0c17046c58e80dd01e2191a0c5c1490bbe2cc408d8b1d0036008403085050c1609f432c83d907ba02bc59a8eb5031603640698b210bb22ca46ca8dd50576191232cc11b0bbe0524282860b04fa2c74078809b0c0e111c6ea460b978e13f42b580f68bbf046c58e85df0cb22c9459582bf165a0aec030860b165218b618983068c170294316860b09ba35d4539821b1aad196622385de8c83082c592462d8c5a29cc1ec801b0042018405780d308822cd41ef8b368c5b18b430585df0576009c030820b164a087c10d8b39165213bc0d58b3a8c5b025c30584dd02362c7407880dd022a181c3168b250c6713ec6b08b3a8c1700a41bb811b163a03c406e83d907e22cd404a8d768bbf046c58e80f101ba177c1ec83f1166a025432345df8026177c59a860b1a5229ca305c60b165200a4215837702362c7406e8441166e044c30380a509ba046c58e80f114323314592819309f603cc59d8d91163d182e2ef8b350042018436845df9ab6025408d8b1d01e203741ef8646888f009c732440f855e28aa00fce1d003d0f4605d813116410db67258b2a8687018410e821f1652385c539433d847e2c9a13ec01b004201840588095015e0fd459a419389f215c20c5cb3501b2034c5948a7307063332078c33d004e082c19e80f116760a140c540f1867a0374013827d07ea0ffc1fd8b3516622ccc1a1820f05760dac0788b1d0226351465840f1804e0cf41a1820f143203c416a8b2d1822064a1b5c3811b110d0e2a5827c867f1b4c58e427d867a006c010802700c202bc11f8b2704fa2cb410687191c5d0cf6592827b152a2c9a14ac283167601841fa8de6836f13846a941ab87c20fac1f38b3516622ccc03b86d0832f2c8415d80b1013a2ca4030805f01b62cac1658b2d1cbe0c2c71f82fb167219ac27885dd032b3b346b2419384fa2c9a004c5dd012a37b459385d91afe00246d4828104ee2c94594819314e63b4c26e84fb0d9a2cc20c9ce3915f906260c3860100f7025450c806507020e2c5988b3900f6347a0c3c095000a000401a81131646182c3028ecd0d1613743668b3109f62cec1f082850b8d06166eb8b2082470e0404a83eb04fe026c6d485f70c0e17643458123030a13945928ecd04222c8c15d803500ce395458e8e0f0225061613f83eb012a1a12091c0950bee1a2c708411f84fe1b6a054c27f186d01866c480a91c0e2cd404a81231662018459280ad070e0e2c5978b391a5a110426e84ef088a2cdc59d8b1d023a0a0c7218d79165a063c58f40a99c0e2cd405483df166e048c05fc441166102a67038b35017e2c840548b2d0326063c0cb8b1d1d622cdc08a860b0d26103a054ce07166a025408f8123166202a40308b251c0e2cd404a82811c8504fe277851a817f381c59a809500c22c940c3818503122c747588b2d0502386204ac0bf0186025208fc4dd02462cc47038b3500c22c94056837706ca0cd419f8b33079e3aec08f8b1d190e2cb40c78197163e11ac59b84531321048e0308b2502462c740c98b2d0502381c59a81871642030c0ca8b3707ba026c35684a30925048e7038b3502462c841ee80c30d023622091ce07166a0f740308b25027e06140c48a73163e2cb405f86d4823b0fa459883ed07ca2cec599833d02e102a62228b1c814b030405e80959b962c82037c0bd1bf9018604a806114e637140374061814a02540c38b210176063458f8193165a018405080630bb2178431985cd0152082c57e81b703822c9c59182910e12381459440a99b8a0252052c0950152029450c8035006e2c8c59781c104160b4c0918264812b0254037811d1c722ca45958b3b04f2050459082bb00c20b2c596830b052a190433482fa831736b45964119839a13cc1064095963a29cc04a8118823b018408e8d750356025458e411996420624596818b166e061458f80610356082c08e82bb167637541f682850c12046433780bd07a106ae5908189165a061458f8061015a02a40528a17143607040e48b23164e0b9454481ab108e1e0c421847b02de185430985950cf2092c4118a8f04cd0256539806101760db459d811d03822c8c01a80630bb236541a1809506d50db653980bb00c23584223836d000200d43238b2304f209fc5948dd9164d0db603080bb088e1bb46c68b1f050a063c596406f8416028403740619aea01821a1c115031e3ac2163c3eb1675018653980611d9a083476982111646196459382bb0442377c59d827f16522c74595836d0596386c1a18b351642390405f81851d62191a030c2c7167229cc26e84f109e62cec59883eb00c22c740c98187165a2c8414280bb0be901861638b3909e22cec2798b3107d629cc0308a730142082c0e08b2304422ca414f836d94e62cac1108b29063a0c4c1a18b2080c32cc459d84dd0576045c305868b06de0dc403080090c8e0a1413f8db316590b1e53980a1044a089c5918b2b1652358c16782cb163a02546988b20823b083427882c71662082c08e8b1d16720aec10684dd022e) (q (ReplayFast.packedGroup 6 0x2cd404a8b29003a01740348061015638ac04f83d907fe2c8c59d8b57050607ca055c097166a0254594801d00ba01a40338b3900c22c9c13d8bdf1ad602ac05783d91b7902ae59380770e422ccc2778b3b0a461c8a04fce6f1651025e5948d2b003b007404b8418803b025c598806900c22cd400e8b33013e2c9c03a8e21164a02ac6ba8a730db60a04091409f966201a459a829f01762c9404f8d4e81772cc40348d7514e62cd400e8b33012e019c59c806105f6047c59d401d966a007414f40ab80c22e8c715401d812e018403b8e21164a2cc403480af003a016458e833d013f0f7404a8b2b06262cb415f8ded0c56170a04bcb31012e0a7c14e83d900d2019c6ba8a73013e2c946e98b21017602ac59a8117167603746d58ec5024735ec59641179aea29cc1418117042e2c8c12a8123164d02ae6ba8a731ba62c8405d83d90156035c1f782951676369459941179aea29cc04a862281bb35d453980d707f619a459a409f853a16a42d2806700d20f6459c8d0d09e22cec04f8b3501ba0612078cafd1ac609ba06ecd7514e602ec6188b2f0782104204fcd7514e6048c593811d15f9025e14e83d91aea29cc00d80610482025c2d3829f04b2097c5938b2303762cac69983131642060c59680bb0c49025e14f8a1906322caa035c3811b9901a603384dd063d019e6ba8a730e6a01a426e836b00d62c940c48ecd06da2c8c01a80f11662137c1c18b3b00ce0fec2ec80dd166501ae034873500c213842718b3b04d62cc2034cb2b00d237846ba8a7300b62c9410f8059012e2c743178b2c80d31cd46ba8a730036018450c806b00d2087c1128b2516462cac7108d6303820b3c6c583d90592025c1328b2f013e30c4598409f87fa16ea034c06b16761cd40308069036e2c92034c3b500d62cec39a85051aea29cc0308e2107b20dd45988bc707060f4459a83ef1cc62ccc197809f0d16178c08b8d63164600d403441179aea29cc197809f0d0e19b41c182bb0b8202ec04b8b2105aa045c6e343d19aea29cc1c187350036286404a83d1164607041328b2f040600dc34585e31b990ed639a8d7514e60ed459281891d9a2c8c1b683d101e22cc21e8cd7514e60e0c01a83d91c610ed60358b3b0e6a01840dbc0af050635d453983d906da0dbc0db8b3086df0e0c2f6436d9aea29cc1e8809680d71cd4030806b015d0dae6ba8a73043e0894592833f9d9a2c8a035c0610e6a00a459a8d7514e60fec59983ff1662384c34585e308022cdc1c5809500d62c940328d7514e6006c50c8001006e00d45978b231ac6070413282bb05a60cfa035cd7514e6087c0354369965239bc59140a9853a0904054420387ba0de437b41b996760fec599836b065e02541ec81c9164e09cc6be418980c2062471041979a3a37d458f41898422036459a811d96560aec16782cb05922c740c48b2c81af0abc0698a73039a2ca459c8b2b01ae065c592821b04ea029418f84dd09de2cc428e811d0bda0df459784cf164606e41018d870bb237f208ec11d166e007c6d3431f8a362ce20cbc4f104220b3c0cb8b1c85f713c43b540d781ae0abe1fa841884fb0cd40b841cd87ea062e06c8418822f2cb418482fa812f2c7439a80a51652025459a80610da22cc41c18097022e062c1b7805b09c62c9208bc3830d0e1a2c30385e3022e045415d80011b81062e03080b1012a2cd439a80a5165236e459d86d1015e2cc41f7809f065e2cca078c1cd041903766bf8cb0813f0e0c752402981b236e200fcb2114e600a400f8b2904fa017459883e31666025c04c805b164a2cac04f83d914320afc3138b23053a097c18f83b5082d00a606e80611c6a00a206ec01b0046004401280770e6a2ccc59c83e3166213bc5a7401f80b6007c5924029964229cc59483d900c202bc00f8b250b62065c322401f8c1a16c4596401b8052177c598801b163e007c1ec83e907c62cdc599845f0741007e013801f164a399400f8b2502362c7407880dd0c8e009c15784dd0419007e08d8b1d003e0afc0c58b2c803f177c598801f1676139408d8b1d01e20374207418b83162ca400d8b1f05762cac1898ea084fb0db4596401f84fa007a0c5c11b163a03c406e80a51aed00862728da30015007e08d8b1d01e203746bb400b9b2e002c1b8401b8316007c59d811b163a177c59880f100360084030827d06d202bc06c8b3507ba35e21b4c01f1676177c59880f107b20fec1fa85f716662cd434583688317007c59d85df166203c459480a50c1617dc345818b07f60fd45998b3506d30cbc1b5836883172ca4052811b163a03c430585f70ce2062c5928447057e2cb400f8b3b0b622cdc0148495089a114c1d08b328c17046c58e818b164a111c15f8b2d003e2cec2ef8b3107d216c459b44479652062c59285df1662046c58e801b004201842238b2d0c160f641ee8cb3015e3ad45398def1641182e59480a50c15111e052818b164a046c58e86d50bbe2cc408d8b1d0036008403083d907ba02bc59a80d31d6a29cc3068b20803f177c598818b164a139408d8b1d00c2111c00f80a5055e2ca415f8b2d0c5a2caa00fc5df16620fac0c58b2509ca03c46de85f71ad61a2c32c8b291b46007a32cc11b163a062c592865916560afc596844700c218b2334ce13166519662ef86591661111e2ef8b3107d6062c59284e50236) (ReplayFast.packedGroup 6 0x29cc02e8001000602c400d806100122ca406d827904e609dc0038b3b164e2cb459880d703920e0c666801d18721762004c005164a000469f8b1d00060024596800b164e38cc717400b80122cb40028b25001634fc58e8d7514e6017400180b1003601840e4801d163e1bb40178035164609540f540098006036459a8005164a002c69f8b1d1aea29cc000809901620a140c38b3b00c617640048422803b3b0c11e8d5f090a2a72002cb2b000209d45948281165a0c4c1718d3f163a35d45398003016200145918df30bb2365421d400580020a04596827516520c4c13d8005164d002e0008d7514e6002c5928275050209ec10b8b29165a2c9c5918b2b06260012005c0010132000c04e8d7514e601840058b2d04ee397c5948b35023a00da005c00101320192003c00104ee2cb41398b2704f22cec13a8b251b5a084a000c003000e007c598800b000201ac75a400b80f62ca46ba8a730436002c5924001800e35d403d800301b600745998b21003e2cc469f8b1d00ce2c9400085d91b2a361c1b284dd1c5a045200ecd3f163a35d41f383e5003900065908067164a34fc58e8d7514e601ec00180db1652001c00f8b310162018c0108001165e34bc26e86f51989019e0348db71aea29cc03d8b2900d2000c05880611bfa17842e68067164e0a443798b2c80cf17842e6807b1652000c0588066801701ec59480071aea29cc0058d4c80f7001c00180d900f62cd2034c007057601a4592807b1a7e2c740018d7514e62cd475a80d9164237bc5944069857634fc58e8003016235d45398069164601ec59a80d9165218046fe407b803e2cc4035c3df1ab501a600f8b31038218cc106401f9a7e2c740018d7507ba0fac1f48b351d6a007659d801f166d002e0e08d7514e608340058b29044e2ce45a284f1058e2cc2005c00300c203640d58b3516760f7427d8b30800f001c0058b25003a01966d68d3f163a000c0588d7514e608446b18b23044208945948b3901b213cc59a86811661002e005801d9a7e2c7400180b11aea2fcc539400b9a7e2c7400180b1014602746ba8a7304360d0c10b8b2916722c8c06c8b351b52176400580011aed002e00180b11aea29cc38d8065165e0e0426780550dde2cc2003cd3f163a000c05880a31aea29cc59680071652036459a801d164a0afc005401d800e2ca400e8b2d006f35d45398d63164600d400180d9166a02c41058afd03962c9c6f685dd00f5001e00e8d7514e6001c110821b00d22c8c0e08b24800f000c0588d3f163a2cb42e3862b0c0a00dc59282bf00d6001c0894037803a35d45398037006a36da01bcd7514e6000c0588d8c804335d45398037004101ae15f820080d335d4539821b0c81008600180b11aea018c539401d965a00740108b2480cf0a4c120823880430aec00180b11b52171c30b8605004234fc58e80031aea29cc00d8061166a3ad406c8b2116523754185819680b3070413240219aea0474539401d857634fc58e8b2d000602c40518d7514e618bc10d8b2901b22cd4005cda90b8e191c2ec862b0002001c38d8065040e2cbc1c084dd1a5a2cc2002c2550535000e00e8005164a09d40528d7514e600840058b310436359c1208003164e286421e81d08007000c59a802100162cc400e8005164a09d46ba8a73043602946fd8ecf0b8e137435785dd00b22cbc19a836516922ccc59d85230a8d016601b83871b99000e001801d000a2c9413a80a51aea29cc010800b1662086c26e8d2f165e00dc6c64003804200740028b2504ea35d4539821b014a37dc0018d8c80430f640108b3707be10ba010c0bf001701a402c800b07c601ac599400b80ce2cd400e8005164a09d46ba8a7304360294005802109c6035c59d406b80ce2cd40308d9c80d3019c59a801d000a2c9413a8d7514e6086c0528b1d165601a426e806b1676035c1b783e9166e050c00f406b803a00145928275014a01aa034c01d000a2c9413a80a500d22cec035c3eb004101a60338b35003a001459282751aea29cc06b84e31bfe174c5994067800a2c941ee8d7514e60e0400e82750436029437e405d82862caa002c05b003a02946ba8a7300c2001459a8d9d1666019c598805d07c60cbc113822101ae2c8c59d8ecd04f2137437f4067800a2cd402d806107e202bc0128735167213cc712405d800a2cd400e8d7514e601741c180d7167609e419783e3014a171c6d5837104f202946ba8a731cd6176426e819480bb0f8c0028b3500b600740528d7514e6017406b8b3b04f2170434884dd006a0cfa02ec01d1aea29cc0308735015e0fd459d84df04f237fa002c0051aea29cc59c838b003a089c42e4005803a35d4539811916620f7402e84dd09e22cec13c8067000a088459186cf0a9100160528d7514e601ac0178005006e00d43668b2f16461a2426781c10b9a37e40f740679aea29cc2ec8d7f1b85017608c8b31003a0a246ba8a7300c23b345918035044201ac2f085cd1bb608340dc876a803b2ca40338b39003a017408c8b2480bb025c59a8b29003a017403080a900d20f6c05540698152027c593827b1656025c59a80951652007402e806900c2171c31585c305760a7c38080ae8157383459940a9813e2c9c0df827b012e2cd404a8b29003a0f641fb83ff16662cec6de86390151027e6ba8a73013e085c1b4409f812e))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc57883690b1e16745aa87270b121b8432f86a31cda1afc24585b705ea0bac290891281fb143c29981c8806f0bbc01b898105de0cf4179803702021f6c20f80fd13060da4152858f0b4e040c0ea81090a0a16243708697034e0d2400e84b30fc62a043f0410989b62c2c26a83490fc212ac2be8248820704041b48dbb0ca61bac0b6858881fb00dc1b482f305de03f408082c90f0a14440f08c2081fb0bbc01b8980818315f428685828117276c29789b2806f03040808037067a0bcc404403785e60304080870b020603f419e80f90ff60da4152858f0212107c0b6858914c61c9c37081d50d2e069c1a484c3046e0d341a7808b006e0b94259801c811716243708573048215f454086d9037a171429c4037867a0bcc2d485a70f8e1c4c40b87f7003a15ac25a84b718b62a7c01b808b02b20494016423785e60c6c00e87ed09662a043f5416d82da068e17987ee82db0bcc28a879281830304179880281ff162437486b70b3a2aec65684a681830cf44e58369018203fc19e82f30ff615cc120814b04ae05b44cd819d029609ec17c850f0a2a068c6dd86510c96184c35b867504aa309c18880b70bcd068e0ce814b04f60be417a82a50b3a068c2c38553046e1acc4d584a6846f197c35182ed0722116a0d1c19d054a1b8437486eb0c1e197c35b867b04aa0bb4613831103760c820b6c19d054a162453186e10dd60754307865f0cf60954176831100f20f6a060c369067a0bcc060816d138e052c3fe416d85e6265c19e87fb06d20a942c78101100a107c0b685890e4e1b8434b81a714c60d240ea84c3101a007440884b31502203a0b6c5150f1903061798997067a1fec1b4859d0b4e030417a816d0202201420f85b70916115c3528d4b0dc636ec2c48d5903aa141411b829282db0da419e82f30ff6265c06082f5054a163c2ce89c70b6e122c43685150b121c9c370865f0d460bb422c852113a1030612086cb193e09ec33086650cbe1b8c30986a70cea16242c3830d0446154c4f080c108ae116c1f284930d5619c46d7861f0e1a068c0b6886c8723148431b427b994e0c3a12bc58f138619342ca8c170512075430a822f04ce01e412a42379616203a0dfce7d0b6d04261b4833d05de0bcc08489830b1e15fc0df82370fb61eb420f8aa916022b642c381d5097e12ac37087df0d2e3a6c00e42378202239a0dfc2ef13020426155857f04820bdc2178d1910ae2e9c37086df0dd6037c6f2865f0d46195433d86030c12181468a8cc105860c3431a85fb0b9a186c0b08acb04f606fc0608257046e068c1c8846f08aa107c6b98aa9021110be17b82ab1a32215c5d386e10dd6037c6f2865f0cf6181468a8cc1061a186c13981611596030412b848d03450f6e11783da884714bc47d440f92e214bc4ac41258ada0492203c2ef11cd0dae0a5810106d50fde0a58bb70cb90da6179836887d302cc6da43e7861e19d433b864b0dc63a0a1f1ca7512990cf6179833c87b70a2413343d18b1e1c9a0fcc4a303f10ed617b8cc0876311ec39343a1968e1acc2bb834f080e2ad4254816707610dc623b87b686df11fc0808a7886db1f6423f84770fb90cf621385a90b46167424c8cfb0b5e0bec23183fb01de0cf4225436b98fa05a21b4c33f12c10d0e3e98912867f1f5408088dc867b13d42a6432f928e14b44a4431f8a5a262a18cc9f30ef6207a185c73d056d0bee21384990b5e16dc2b8818f1a090b9e297891285830b043a042e585e60b1a164c7df020225fa163c819121e275c55f89f88583110c0778e7e852b15a4140429395422062148c49f1d6d0a062b78c1082b703cc0ad426b86fe2c1a12fc531189d096617888ec82db11fc0b6425588f639c20c6c0d116cd05760c6815c849315dc2b1424585de319a11cc52d13c9084e2bc8b4a840f14c45e042018a5a1b220fcc1f91bc9070e0f681f1038622c20c9c3f706ca10f40c984eb09fd071e02881c683e702dc5ce41ef88be34f20e9c4910d52185a0e8cc8119d5072e23c83550ab902662b98098839315cc31f85850d72154439f4099883e1b5c4c986a7013211520dcc1b1065102ae2de80aa836f16142c185570ea5027e178809e835708240e9419781f22f420cac57b186906260808c9882d3040423f8168830f120c29d839706b20f520c2c5750aee2662093c4bb047d048e2bb8e8a815702ac2db411f8afe161208ec2f50b7504662c782ab0db1045e24c84830e8904562bc86950b2a1ac432981138abe131a06ecbb518962d845fb8ca3194a0e9c65740d797b6266c1a889b2817f15ec3f48c3e8177152c2d940ab8b7a0c941918cb70b69009e013802b16362b241b040a990b202a41a7885a81530b0442c40a587ae120c1d083ce813f0b847704099874a0ea436e4097843609d46c640958c7e155c262407b8a4e1124173406b8a1e21f2034c5791a49019e1aa84c880cb0d5401940638aae3482030c2f302f9017625c837309f9016e1648209145a099202cccdf19960b9461d40378942049a002c00516de2d841218b68805f16642d38322804315e43b2401f80b6016200ec53d09b1006e0858bf080172dfc4e689d4801314fc60d400785e20c9a002c005199209246484005849a091464440038b36311a000c007057600145928d3f163a00040018d63164638cc72e4007800a2c9469f8b1d1aea) (q (ReplayFast.packedGroup 6 0x80e101820f97d6268c28a887e840726a4289888683d72e0c6368e611825068e60f8c7b171e39845f1404980960cd40df803d00ae01240d18377014e009c10741a3809606fc01e833501c30d841af853b1615037e54183068093012c69a83350096336402b809d014630a41bb820909f2098a01ec057009207042f98d3504160274766803d037e13e412a833518b1031e0c48101061500f602481c10be63b3401e8d3703e213c412a834909a207ac02281d503ea017c06380df1c6e0a84070899b11de04040d1829504d90386070899b131e10e2070c69b0d3e18c432982b711e220b45aa822a81bf015c02481c10be6082c69a809d1d9a00f427b81f109e209541ac8c58818f05140e08045009234d40698ecd007a07ac278820b0242038406380df040508ce5c58c1d1cc231da101c2410576318c6048e6116f5037e07080df18ca0dfc63040df809207ac12082bb008a037c1bf8c0b1cc22df206fcc071cc22dda063cecd007a13c406f813b018e2f3a06fc0491a6a034c09d8bcc818f0dfc5e5403d8276031c022803d028a2dda01ec203018e0a4c13980491a6a070410582bb0162038401e8ba918e6037c1f08646807b080c0638293009201140e0820b1a6a3b3411b8e5904e60aec058828717ba2f541f083ad007a08cc2ff428781be32bc32383e1050d080e0638293009234d40e0820b0576034c0708045170a31bc09d8bd904663982063c14500923b3411b82731cb20a4c063813b01c20704024820b057634d406980b1008a080c1f582330515080e32380df1799031e1498ecd0382082c26e8045018e0a9c10186870c0e04ec15d8e3b00010a9e0638045028a2dd2063c1c10092082c69a80b11d9a137413982930576031c09d814507ba191c06f8bc8818f080c1538683097a36bc06382411c9d0a9e1d6803d06f20cac101867f06ad0a4e0248d35028a0a4c0698c09054e012476681c1041608dc0f884cf028a0a4c28281d5057a0b6415082c906f23012164c9a914c623ba15ec057009234d4766809d0382082c11b84ed0be60b4413142a785260514603427384e617aa145cc79171a04ec7308be084e735bc12081c104160aec69b80e1008a09cc099828a84e709cc13f827918a22d94730813b177509ce153827316d6315409d8e61177d0a9e5b88c5d027639845e2428b9a6e0a2c5ff827318050a4e0e0812104150a2e69b828504fe09e45fe8c25198d0a1e68483ad171105ee61d8ce718ca2df401e816302f509ee14688c884c72ef462c42579296263417b897284ab01240f884b3197d092640d852f0ff108de0e0834b03e108ce12085ea83ef107468884d883e70f24733404d809a07c20e4c3fb073506fe71384f3005608320dec0751a75067e6798b7d1996339c64b83c5107105be1ef83ed1a2505b602b804719a905a61f0840a82b716d465b85b6824b05e40c1848518790426046853f153d03fe29a8533116500ee01b82f3103e00dc179833d021203fc092896b101627544f1814b0b3a040464286490ca21a8432186130075049601b833d13d204940a5803712e5049607f8125020204240ce8037067a05a43088d4b0d3218746428966824b00dc4ee4109806e0bbc4c641058b1a163c46b40ff806e245201dcc9f0f1e0bd44f18b6d136900de082810901fe00ec01b87670a2a0bbc42a410581fe00ec1528037067a167432e86490d42190c092810502b630342a989e108ea052c1748cad08ad056e2ce803701fe00ec0848125020a145443c41058cba192c33a86510d6e04146aa412581fe00dc01d865d0ca61bac084833d05e61fec68d8a750f11042601b80ff0212049419e82f30ff629d401d865d0ca2184c4018d03139504961778974821300ec19e812502120bcc3f3412585e6056c09287e682b70cf44f0412581fe00dc01d865d0c92190c15282e905ea39d4350858f0b3a11d45a985b709161164290899e8213052c4f040b78ae6291201dc969067a00dc07f82f30f9e02dc1798a7500761f3205bc33d05e61f3c07f803705de0f8a01dc19d00760c4454686750aaa2f9a01dc19d07ce0bd42ce803b016e0ae40818650816f1e8c0ce83e704ee130411180b70b0e155415a86510c261adc0b78c7109520f7c0f940b78dc21ba4307864b0d6e05bc15384a9075e0c8201dc19d07ce09dc3d182410b1228cc37086e90c1e1adc0b78c71095200ec05b83df075e17fa07fc037067a0bcc177859d15e203fc08488d911a2235c09288d4820716dc35b8102824b067430e8e8718e21a7c245867b037d0426485833d120e1674177803701fe04240ce840682130af430886150c261a6435d86790c3a237c187810585ea16dc081c48b18e103fe17987ba81c3033c6cf404182b605640c78e8e806f00dc19e82f315e20bbc070804111fa237c3d9819d16aa03fa070caf111c224143da88e91066067428a80fe808300dc19e82f315e20bbc1b485a90b3a169c20f81090f5a1ebc3db87811a36145437086e90dd6040c07f86970d461adc070819f034e0d24020834d069e04143d885f90b7e049422a83f909490496245848d0b6e16cc6d482f50a860a2c11981f7050d042601b833d05e62bc41b4858f0b52169c0a5810911d620d428a87270b121b8434b86a3034e39b41a483a906a60e3447a890907aa098c54b410986d2052c081c037067a) (ReplayFast.packedGroup 6 0x326064826c841f083c23987f8841f120423a89b682470a643888b03070a2c22063caf515f20e0c6754021841e12cc010850516aa031c00f84b3199e07541d740c78a0a333c0ea801f0a2a2aa442040218042266c010851510e500860108b55041e007c28280c708ee27bc4c38941117e0cd44b440c783d6048c2bf8949113614c4063821283d7163c2c589708247161c37086970c9612cc576852b09a62c2c1a481d50bf9008601088ef004222ac00f8925155203860ed885c818f07540f58349174900865aa80c7041e12cc00f850501c2075455481231292162c01040e1818e083c2828ba5161614ec2d282f10af6007c60a80e11906013c0d78182818f083c00f8505018e244c46787bb1126162c19c40c78966031c0ea8b0b0a560e82063caa90246031c1dcc58b12910e86585853b0fe60e842bf8b0115de162c080881a87431fcc4a487c9125e25042c583a0875f2aa4492402185e22aa44a4889b035e008423b8940804314c44c9893d090a2ad407c817d123e0524010412386920d3c67e892f155223ea063c0c7155215844a4889b0f9214c423f8122818f2aa406387c8875715642194369884e096a1afc47f0f850ce6298847f1d710cd6118876085b70a8c2bf858b1a322b4455487290dd620640ea80f90cf60a2c4e083b916c50b4e1a789c0856f04dc6df42658b1e162c44f423386b233f20c6c42312250176119818280b70da43d9847b11f9007e00f8b54806f0f8c3bb8cfa803f0ecc39a8203003e0eac1d78b1b17220d242bd84b3184615cc282818d05b614f401b8ccf03d20ce40ea826506be0a8419a805d19763a542a5805b05a600f424c85ad032a1224119814701f20adc32886530d3a16545af808a85b706341d588c715da154c563821310e6076c45d418d8b1631ac0c6401f8e6a080c1d7857b0966308c29d835b06b20b6c115801e87c7126472b43af840614142598ba503aa0eba1eec85f09021e221edc47d0f0d0f1643c847710e50ede68b882887670ecc42e850d13490ece28a850b11050ebe28284d319fa14ac10983ab931e14541bac37510e50ea60ce8c26874f2af413640138ada004a1d2c56d03890b6e39a850509b60d6410441c5838a1352009c2db0026083200fc4b30af61cd42828c231a3e007c5cc41238202048a190c58f06410e465d980ef19fd0dd623b847d10c50dc6134804d04d90da623f837086af1cbc200862083270b840c9434d88ea0fda1a5c47f08e2201a19ec54b015d0be618082f8865711e423b89ae8643162c4b6407b85ea01ea163c9d7058e1f4423f880c863707d4114430d811a121c0bf430b8cf60a2a183c101181906fe24381be85ff11ec2c242f985c202aa174cb9f0b690b0624c82c085cb127c05742d98b7a0c5c0ad42d185a20b5616a83a7074a2dd216acce3075a2de2168cb7b19e20eac67242c98602340411b40bb893e02ea15ec1d505150a9e560873303aa0a4e07c828b97e21b0c0b241bd8eae244a0dcc2f30371003e00781bc80af003c02b4263801e098a0e3c00f038d056e007815a8157003c0554027801e009a02dc00f00b5096e007825a817f003c05f4265801e0992014c00f00510a1e00783b68503003c7424273801e335a135c00f16a1099e007870484ab003c6464237801e31d2119c00f151108ae0078c288413003c56441f9801e382a0d1c00f1cd106660078e34815f003c057402d801e00b208ec11d1351061629f8d46823b068c24c89511336068c0cc8483134606140c689a108ee07e42aa84270b5e118c4d38149071a14b43ba86f10a86190c08e41f98406266c4d189a108ee06342c2852d134d06664cd89a3031a263c4ca89a901ae06640f5cac70aa62bb20dac4990e5d00ce23e835502aa15442a981b50065072e17a8c9e837f0bcc0468adf03020e3458841a39336267410181a3135106e629f808d04dd068e4d18471031a269c2968726833f003c055830300ae32340dc411d823a0ba20ccc5331345064e180807e831b163c4a8417b83aa2aa20b7c52f16e505b617b8c4d1a290596179808d02c314fc13841558a66072a092c2f7061d02960d88c0080af31d4055404180822c5c64e8d0e809315f42bf883e80830ecc1358b0c802712dc0e084d4800300040b2816317590006000816116b1000e0a284fb007a01240df8ba5008a063410480a501a20cec14e8d350612090417780110026011c1018141000602b4020812502aa05ea020c2ef064a16641224003828204cc17782410576015c646844105fe39240cc823703460c940f5816f00060104226823302da393c5ad81f9168105b62f485e50c0a1aa471d848f09462fba052c1410276029206ec20314b902960c680a5008a051402481bf007a392416a84fb05a20aec27c816d01ba33445be8bcf181631941268e6081bb29040c980dc82db2e9410140a5828200f40df804909f613e40a2818d04120aec0228ba506ea048416c856902da110472482810406099c002823704560294559819e845716942d3854103060e8c115808f02cf2df40b38c6482db011c711816c831b05140c68255028210f457285970b460ca212ac20b037e00f40248ba5028a080c68384fb031a011457e8267002a357469a842701a635241e7819e846f00040d18bd317ca2e545d783ed050a02d46cd422b98962ed45fb8caf16c1))) (q (ReplayFast.packedGroup 6 0x192c29d893702aa233a0dfc14f001a162c01085730b121b84375864b0cfa19ec295852d0672248449f88cd07ee24d40aac47b14ea158407c82bd0565053e00683a7004200342c5848d0e4d04664948938820f246448d891d0066245a073c52d0a5e24b2021c791020221c2006c00d0086244c2bf80210b061b8432586eb0cf61b7c32a865f08a6229c5828852812b01d403886e48087010c006857f0042244c1518a39181901762c7811e808700342bf80210086160c37086eb0c9619ec02e82a71225017602e853d001a010c2bf80210b061b84375867b0cbe0bcc4898ae903aa2ae44b8405d801a010c04a805d122614ac2bf80210b061bac33d86e10cbe0bcc57481d51572255a02ec00d012a01744d84095801a15fc01085830dc21af437180e713d62744299835508fa0252073c043001a039c48985330a5615fc01085830dd619ec370865f05e62ba40ea8ab912d9039e23c800d0afe0084073815506422adc48940e792262c042c7895e80bb244c4dd84771602163c4ab404393160036021800d0afe162c01083f9023214c408388928087003402e814f02be15fc01085830dbe195437080430a62039c450414f8afe00842c186e10cbe107208cc3f90b09010e2bf80210b061b8432f858b083a05a44b481ff117d0036010805d001a010c29f803b0232053c48587bb153623720a7c57f0b061bac33d86e10cbe192c574873303aa2ae419f41198afe160c375867b038e200c08c89608087017400680210086121c2bf85830dd619ec370864b054e197c2d78149076a2372021c0210afe160c375867b0dc2192c15380431201049630e81a701f206fa021c53f1216010c4834119833a0492073c2f70cbe15fc15583b502320b14073841f029d071e2bf85830dd619ec370865f11fa25742038ae881cb01d4038826e80bb017401082350b1615fc2c186e10c9603940b488e308a22292072c57f0b061b8432582350b16228c22888de80bb008402e857f0b061b8432584aa80bb0034072802103ca076424389f5011a15ec01d8ad3084e061c24c8bfb182201740e381b883cb15fc2c186e10c96237c1518c0d158203e40ea844e83b314fc4c380431309039601080e50afe00842c186e10d8e003422a82da81cb0db42c5857f0b061614370852d0c96129a021c41f08f500fe1518306801b10cc006858b0afe00843f8845901ca161456881e50a621e72006c43302be076468c86e10cbe192c2c58021001a12f401f804305461ccc25f8d190dc2197c29888ad113a0bdc1da8a9902322e9c20f8aca807f162c29781e5023e0ebc23c803f12b9003601088af001a0caa219c58b0afe008421983af08461612219c02103b210cc29e803b1a321bac33d86e10cbe2ba40ea8ab9098207944ac44c18042162c04584bf937a047a219c03b03b23464375867b0dc2197c010832b03ca003429688f715d20754219852b157100360f2858b0afe047c0b483af001a26e20f2c58b03c90cae2c58ae3023e0ebc006832a83b3162c2bf80210b061b8425f81d90ae619f40b4847d12f112fe2c5897d12ee14bc23c858488b300844568584886714b42978954880f075455c41198afe15cc08c433588662f0c23889de82331d8428f811883cb14bc23e811e837714c444941078b162adc29884070f4d03960108891023d00fe574857f0b061b843258733007e0a8c36f86550cbe0cd417b83b50ec2116416280e5037607942f881068973235423b88d889571f944738ca11301129e47287df194225fa250c349092112062c584808927162c2b98ab0892314ec5538c8a88a315fc582845088f70bcc046847a891f15fc2c5858488a72b04010848f08b22c14229448f904e05b442544598afe2b042e88215170111464288169109d113e5f884319b8e0592212ca9911b90cae19589ce801b15fc2c186e10d7a2c3c3a686c70a5a197c325858b156e2b0c071800c865b162c393427f95ce047a11ac53111510766297897a81c714b468c86df0b1615fc1518431156d010e22c888a801b010c257858b0e66076456c832d01c600342e48639084a113c228852515160ed413f823485cb128417244558a5a1152246c52f125d11565f484af158a07541a48454890314c467a434185220d020d2c579191d029617780a4804f153c013401580460052061c0c3034908261048233896a08ca23dc477150902662378098812b15d404a4097817a025a0b4c4770b0902a613c816880c70e8c05440278b22018a00ac015004d11ce1c58ce888b7163c326445983fe234a22ac1b917da2b7a229c2f7113d11266738cef06f233da223c021025e10f647c872680a7014c1b140578a96015a218c573095e2b1421885ca8877250423b893686d311a41b44439887211fc23887c0887324c423a87be88672f0c4e7442f80421c9a0dfc349037d0b6e4fb898913ae0b6c487441d917607fc4b0440b936e14bc4f34407972614c408088db1135037e1f983f501bd0fe61fc880308f6274a1fcc47708fe204a1fbc935119a2afc3e243eb95a21f221f3c2a3123d0f76215844a87b715fc2be89428767163c2c5884a875f23cc47e847d11e90e9e1d3892b08fa24ca1d3c47908ee249a1afc35f126611ec3df43a187da17d219cc339112e14b444c43398a6214d44a2429987ba11fc1ed402180420eca109c3a704d1) (q (ReplayFast.packedGroup 6 0x3fe24f8a8280ff0bc40d882590102169463f8065830603a461e405d803a001401080270b7a065414b8e0900ba01942db854b073a105c2de8cab05ca099c008802500e21c04094875b0e8e0d8c16a82be80cb16f45cf8e0880bb16f45cf85b70a961274143870100fd0076002801d0042041c032857f1081007602e80050042009c2de84850a8200742b3856501fe16c42318ab307f60e6c2a6802b0416147428040ff8b7a39da02ec0050042045447c8a830916017407f810791f204bc457802100ca15fc08382730589019647c88af00c901261d780490b09026624283e3084e2acc219405d91f20264457827f05b6017410381fa84ff22bc4b24099825e22bc48982dd11f20fac4198835105e026441841158b7a33ea013c005022a001413f83bd12ca009c15882ef0e760be213fc02705620bbc002877105f1009e0028027022b0a641da83b30e4d009e10b827f03c2009c57583a707aa04521d3c21704fe0784574427f919e085c38f837504fd00ce37084a70ae62b9c37083a700662b9c56b88f4842f001410b890e8773095413443ab84aa0ab21d3c2cd11a50dd629988fa85ef0ef4190896f023e0a943e2845d12690ac600282b1115e0bdc4b283078f2e20a217bcae7106e22bc44981dd15590b76447888b0066223202ec82300ba208216dc2a3054a20ea158c00510fe001445787f5121e25bc22d81db118503fe07f884900ba20f2156c1b3064d09ce08f888908b50926257852d081908f63f885330ff210d44d9421790322b444eb41fb90ee219c019887083a32bac5734195835e001a0b9c2db05ed02465208a47042e2852020c2b1068900fe0208145089100be039807708cd00761788b9a800b0014259803f003a14f4009803b1636319c027802f17f2024205cc1d1060d00fe463803f032a111c2138cb90932022e5598e94806f12140b94005800a14f454b808b000a2c6c179853d06ea319a002c005118e2a5c23085990b4a00dc223400580260a6c28d808b163608f41a480210b1202e437181fb000a3a6465c40b98b1202e422341f78d2e0eaa0aac58f0b16257a045c0210fe205542c9808a832b008446387f102a905ce24c874482ab1c9c2c7858b12260d0c3d1408b811606340aa81010491004e01f81930025055604581550319004e0ca853d05de05cc259801d00260a5c733802f04dd06560098173007e12cc76e829d04e603442bd82e105f206542d380ed81da07da0b9c03f0b7a0c045cf8620805f2c6c11f4013807e004c0b983010c421cbc0178b0b09e2110c16e41ab855a06aa1c4c51b199d0dd628d8a97009e2b6a009c03f02e6146c1ba812100250dd601f8301005d004e00984d4832b04840a3417385c200fa08cc1190cf900fe0b9803f001a0bc41d38375071216f40ca893b085d0e26246894886eb05cc1d383b9048b00841c4417382e609142bf8021025e0dd2122c245098200fa205c57b18890dd61ba88850b0909160b980210afe231c1d983750b0907ee13288c70ae622fc59e88b282ef02ec2034173807e003425f853d0af6123c26280210afe160c36f86550dc21a5c1518d470b7a102c1a4801d0ad615b425b84b3048a07ec0b98177098e03dc23a82e88817111c04581a70815131e29e84b70502021c12244c5807e12fc260c4850af614f46a3800c897f123c010846f118e15fc0108265117605a445f44ab970e2402247c0211226108c2c5857f11f6240423e8584886b04040aac743086a160a01fc1550fe2008401f89db0116123a01fc57f004200fc2c186e10c960924650818c807f008425582c50afe00fa255c57f0042206c409858b02d1129e16688d4892322ec65087a688f70cb4489447585ea1ce2162c9131202242c467858b05890fa635a83e888df076c5744189912606243d343ab875619f2230c51b09ad116658c894881ff03fc412853710c90fde1fb88a088ab386c230800888a722fc23b88ba84f709ec443445195fe1c9a219c13508950fce1fa83f30b7109ee13d898c883b0d64248440785ca09aa1d7c3af10e90fde29b8958876b0ed443f43eb83ba2aba155c57f055617521eac533125d0ed62998868875f11bc23c886083cb079423a847f10d501962c185850dc216342ab858f11821af44ad806512a504262438108871727f429689f8860b02bc1728305181d063e1ad84d882b305640c781910b6d054624e81508713231c393435386a611fc23a88b486db25bc29a88a086a71e7c23887a0869725a423b8960867f253c23b894c8673153c0db42d3954a0f5206bc0d705a5024604882688657127c225430780ee01c4168874e85a70b4c4eb42f7939e0d3c4dc42db86a20d4c4d642c58afe05a215fcc0919ba0afc65a412d825a112a11ac35d04690af624383c31c0e310a153c3ff150508d6020811c8247324c1c08c948083048c02041ff83fe08d41c5838515e508d657d838719cd031e06382a683a3074411a868d15f10a9e57d8cf7070233ba11acc5f06f22bca0ffccf715f20e246724195890a06520f2c78b08e21e220ecc6bd0d8e1d345dc8524837f0d2c4e484750ffd053e60881b8801b00340a7894882ab1f2449b8ad1119d053e0a7800d0875053e00689410b1600840a78727001a2c620a7c00d119e0084006814f037e248c0aa83eb126d071e0a582fc82ab1624375867b0dc2) (ReplayFast.packedGroup 6 0xbcc236859301b2044c57b81d501e9036622983f9021604242368593084e054c06c81d50379036607e81510a7e0bcc0dc8165045e28242188e1b01b22b840a78913061a0e5c1a48597040207bc5d84153854a16243b38a6304fe1baa085c3f900360282084c02103a503d60dc80f5045e03e41458181152619d207ac65d0c92190c15282f303720594117828905da28340a4819b061903a64b1847712d5021e04382708143275c23b89ec81272c4c15c82a90cf637441b38477012502761818caa81131ee448a401b80362fc4179830d01d201cc004808d0112006c5f882f3061a03a4039808d0af6027411a8359030e2b7c1a28a771d5d027600d8bf105e60c34074800902ca02740b282f300360c34004857b08aa304204ecdc91abd02260dc8725046a37240c38d5e80370024243853d0036108410b8359086208d454a8dc70e49006e00d8089090e27d404682f30a7a15ec62b81fb021606040a980f301ea042463384cd0ae10226004848713ea006c218808d090e0bcc267823518a6042200dc1ad011a121c29e835902b9002600d8089099e2b7c21083ef14ca022400d84cf08420024243808d05e614f45f8830d01d208d40c38d5f01420572044c01b001215ec04682f30a7a06e40d78bf1061a03a4044828109b20d6401681cf0a3602746af82bd14ee1c3a04ec48706d1006e00d800980ee027405384190011006e0d7801a84ff075433d829284e715e416640f78ad615b407b42678086251a12fc1ed148208ee12f882a81b308ec06c83d284bf097c48888151129097e44089111189078620e800481c30bc42bd85bd03c1004e00980211351004e4d488ef12a20a9400981d514c5004e4a8801312ea23bc08e825f0fde26a40028c2101c2266c4d08ca90b1203e418586ea81c322ac07088ee802704744d4857b04be1fbc17885bd03c2004c0ea88ef1842254212fc25f11dd098e23f843484bf26a4568899a81ff11fc07f424983b6097c6d88c2e841308244c4423d819e394211ac1e903ce00b210cc8b710de23fa0decaf70379085e038807707a508466338dcf04d10006543800107021d7a059cb7714fe0e045bd407d816601f4314420b8b363b5a104c87f051a230a103c19d1881006e119801b03f500060008c2b00022d345d041ff8af60d641ad84cb0456098a0fdcc57005a07a410441e38a7a12dc0f384d88193032410941c59832196c747820d0ada13c40e241e1890e39120eec29b0406147464841cb8292072a0e9c9f303a311dc4ee41b783c22aba0d5cbd71215068e4c384771301067e1468892832306446c98828832307740f1883682bb0b4c208413d921a11dc481408985e206bc044412d80ea01c4136412b80e601d40388c7f04dd038e325865f01c5043657d83e916f9010e010804281fb126c1ca4083890e0bc41cc8cc3021630f2021c04301fa020c24385bd0a7e1c540c2808d022a0a5c16c8bf1198603a40ae8237021904563928d8102c9020e02181af0b7a010c07e848705e206442d5812d065204f468083030256057416480830229057624f8ad3052205740fe412b85e216f419484870836068c09582e5052207f20c8c04305e216f4096832901fa045407e80430b7a04f425e808307960f1c0c882c8825b12f409e85bd008603f424382f1062604b42d581978a3a2972096c13d008603f4178829d08360c0c041839901d2357c06c80d11c3e0c4c2de84bd093232e42138cfb077604b42a684ef03fe04720c8c0bb0522047428b803e827b16f402180fd05e20c9c09e8083053904f602182f101fa16f41928115827a0e62086c5b7032206646af845f07a50226086808882272b5448040fd8b121b84325801d03aa045435e80fd0225045600e81d50492244a00bc02b002d038e32e8197193d010e5f580430a5a162c0d581150afe067c17f875501c621b208ac0430a5a162c08a41ab808614b42c5805b023e1eac1d888ca833f038c40140438086244a0cac76d15a2276a021c9490afe2ba45cb81e1008504561af8726820f07843c840fd95d20f52061c2a507cd01fe010847a8067085c3f880fd0186007c03f8107022a00cc2c4407f8186007c002823d00fd04564b2805d0202217a083c3d10f9503fe08082b9098610da07ec53301fa259414c853301fa2594061801f016e0d54061801f07a2211207ec0fd03a2030c00f8533000a02dc1a8811c81fb030c00f853315ce02dc1aa88308187007400640b78ae606dc2a8854f0e55027e17388f6813314cc07e8351067100ce3f88573006501fe1ba890e80bb02dc2a7855b1819015e25d81aa80930a141d04027877a1c9a00ec5bd003a0c04010809f004d00760108027003a017407f8049052e3afc02b854b03f5015e0028021004e007402e80491d7e03fc0ca8313052e16c418182f102be0c24226870703f600a402b83d90a3233e46328cf70946074c061404980ba03fc2d8801d0042009c17885bd0eb201242a58237033e026403f4049800a008401380ff0a32084408383bd025e012402e80ff0b620014010802705e200743ac810700fe09ac1fa83ff0a32051411a41078a9a0fec65c40ff8042009c00e805d022a041c75f807f01fe07ee18182f1046e01cc0388c7f19a5065618983bd0042146452f843c80930864024410780ba0084013801d022a0bc43ac807f046e)))) (q (q (ReplayFast.packedGroup 6 0xd043a841238af601040e440c3818601e208dc0090e4d044629884911631043e0c48b9281db057c554845881d7007c5a140c5818a0f7c6de40d59a6e394c26d40b5831e0012059c7a504c622e2055c53112e100660f487e9000900062d284b309b216a42de8e53015600042da8a83062602cc2218146800316942d484b309aa02ac00c800509b2394c2de815909de07340598001103d02ae2de831701aa056c072829c803312cc2d280b309b20f041ad828906921354282846d0af616f40768019062616d42db854b01561c0405a80ea81db12cc2d280b309b20f0426a8e530b7a0564000813f0b6a0c4c28440b38af603b2055c5a5152e16f40ac80ab1ada3b7402b81fe815716a42d280e5052e0c1200cc5a90b7a0c9418183011ca6051c21f811b0252096c05d82550b7a0564097846d0b52141400c8349017602cc2da80ab056e13bc0a18145064e0a2407580018002004a075c12f02de1c9c2c488bd02ae2e4a059c2f5059206cc0598313028a036a059c46d0b5214142de815d04160a24075810f028e0444222850902de004c059879905561e6a059c1230166093c393416f8f521ef43eb881d04921e52075c0eb1859059e0b3856d0711059e29e82ef01ca0be414a853d0ade15a457281670a960bbc0728269052e101a0b3c2ef01ca16f42b685b50a062a0c14a830307fa0ee2095c657025503460f1823e819f272c5688808816b0a5c1724039827600e403680cf18ca03440228b7d179e02d4386816f0bd102d66688b7d048209343988ddd192d00e60228b7d1a6a367c0238c97179e05bc2f4861b028231940b380b500721c340d08de919a105be30281331bca302a061c0c302dd045e1778116818303e406041ab83b6037a0d1c4f10419067e25e819f048202820cfc043003e1e5c0af41879bc609c20c0c5a503e2039202dc7270ab6016a0bec4990722326a0bdc4b5068d00ee11f803b042105d600f858882df0acc0af405b8566016a0b6c38b18d2006c59f4169944a16aa0b2c175041501360e0804c82c308fc136404f86ba0d840278160810f14f4214842b046a021c016415d9ca608f419440698af201a422d8595051207543338c4904d1037e43c883701be03e44398ca9110d037e41b88730012221c568879302ca21540b488411a322aa437086eb03aa197c33d815d089e037a0aec869000a21fc1da835502b905a60048837110e21cc0b28ad10f26221c00f85890dc2192c41b884d04e636ec0ea8169000a0ed20b4c837110e007c426885502a60eda0b2c837110e21cc568879300120bc40b28841003e1624370864b0cbe21341398dbb03aa06bc00e80c1090e20a40be824b152105964398887106e2b443c982bb008621fc41b80e102f6001206fc84d02da20a2056c0ad01bd03f624180fc82570bcc095415f80f224520aec57703ed0546080841f02960d346568d22829f002421a89d2827b12c40b740d98d2e1a8c06c41259226162c558412382462b3208bc53d04dd044e11981fa82172854084ca6906fa299a081c3fd054d03d620b80ad01be0fca05fc35303ca2bc4237843880f3008448988dd1202016c4838471083e040c21180bf00f21eec0a580f50b061b8432f86a31cda115c290848b1dd20baa07ac1bb0e7615fc46780f500760be2081c90100b6241c2c486e108e216345ae40f58042239c4858423017e1eec03c80e880b7244c2c5805b031a008448088fb08fa1c9a03fc34f0025016e0108913090603d42bd81030f76016c03f81bb121601e40c280e911cd040e01085890dc21b1c46e89130b16120c07a8901003602fc449823107c60e34294855102d2242a07ac90b121e2a8c480847712261c7419640798b7a003403c80090ae6007c2c488dd0dc2163c33e80bf92261c7400d81ba80f316642cd85bd1216002403c87bb0e760f8c1cb8913004200342c583b10e3a06ec05f84b3022d01e647387bb033a240448380f50576007c2c48abb0dc21ba4375860f0d2e1adc33d84ab040e31c4188834908060f7c062827707ae36f403c866f038e05aa07ac8e70f76067421288ce81d3067455d858905ea040c37440d9883e0492060c48705e6023407481b88143080c05080c10412230c4c4887f121e076c57489470b12298c19986e705420bd416b86310635030610180a10322030406c889315ee1624370864b15560db206cc0a1040603040c881ed01b2239c0cf81dc81b30284101879681830c1c41b40a184f607b411d81dc8127181c6f2407d849a0fa2018c3a306b9002e51385aa801300c4004834b001608c403e85d7051a0f12018c43b0062007c0e9403183a600c41e2407d8142068a018c1ab137a0e8c050800907f2057c0ed803118420cfa018c1db0b260a34049858301821554589864f0c6218f4619822d04a2094c2e1803100f9024e14681db0b261b84375863b0c96024c12940a1937a0f1406c81d301422bac0d540d981c20fe2005c9db08ee27ba004c00901b2064c1fc400981ea03641fc89bd08a600240058043066903d64de84530a7e03641fc846d030a1c542b380fd02a2095408a40d981b226f2074c181045e2a4206cc0e903a20362074c0d908a6042c23b8593120225941e240d988a6042c08480d913e203a409e82a510f608e206cc1a308a6042c2c980d90972259442340d988a6042c1fc808d0212) (q (ReplayFast.packedGroup 6 0x1b84010811d09ba0024000802d13a6260404c802f033a31c46aa80e9095216642cd8403081226cc4ed804903b100be0028021001220040db8788805b001c0ba86e10042047400280090d1e164400e4027800a0b1a011c5910b1603ac489401d801215cc33e852d032a057a00cc58f0ab6162c38f8343056900160028006801f15ec0ba86e10d2e02d426c822b04c10016011801d003600140ea81750dc2192c00f8009001e008c00e801b000a07540ba86e10c96007c0048018804700740008023004e057c00f898902a625ba013c023003e07ac013815f063e14b40a98970804f05d4370800916b9008e0ba86e1003e00242b983bd004619f405b858f0b1605541aa895680470c8433e401d8ae600240ba86e1003a008c57f867c804709940cf8320803b07ac2b9800902ea1b8433e800902ea1b840af801d0a76121c4fa864b004636ec0ea80270d2e00dc2508032804f15ec2598c23016a07840168d6d00ad009661780de804702ac450400f801e016a00cc00f003100760ba86e10c96007c00281d502522d0a00cc5730cfa2d0c082400f831a36ec207400d88e212b2003c00d00030004003801d05de14f4022800f0a36315c06a8160801f001c00e8001008a0bbc29e84b3003234d414b8d848003000401081d5004e008a000c00f003a001c29e8a97000e0014070801d052e102c01781f3022e00041c484b7047d003e003801d08160bbc29e800f000a2eac13883c901a1003e01c801d05de001c0f3853d025a003c205802f047e09b40128237010a1222012c01d05de001c29e81e7047e09b401c85bd004a0ca4096840b0146040c10981f3077e127c0bd8235026a0f7201cc0070b7a007417780250652079c007853d025a0c0c11f8bf5015e040c09a832b0a7a04b40434025800e00740f3800f08160c540128165047e22c2012c5bd005e0564007801d000e079c177853d0606102c11f826d01920f240fc83bf020607a40f380bb02f6350c28d8131026e03dc65e400f800e007420585bd05de003c71e8143064d003e00e82970b7a16d42db804f000e009c177853d19560b940078073004a01c403b87350e961c040728059031605c426783cf0171009e003801d004e102c01781930911009e1d181750dce18c43108301003e001c2de801d05de0904170865b137e0be460c832302ce01c40fa81a3007a0a240ea822902190076003801d004e0c04310853b05c20712013c02f000e0074070812f004202fc01085890dc2192c0138727076e057c08881db0165009e0108026806722f40d38b92804f03b439340238ce6030a00ec02f025e00741078244803b064c0178007000a0754463812f0042162437080790c9615cc15982a30231001e2de809d000e00fc08d401182fe29ec0c140078072009c00381af00460074008803f00ca169402140078b7a06bc1f98033000d01960568d8117ea08da021c0390b7a01940178d5f004e00fc05280f48047009c201803f008600e42de848700120234010802f0b121b8437486b700d612a4252819b0916008c2db406b8012277c06c89d2804f00e40d78027007216f4008800700a70954027c5b7080216d2013c027035e00e2013c2f5007e010c01c82f10b7a00440278027004202ec1ed85830dc201e4071896e804f00e4029808d08da00fc021802f004223040134053807200fc02182f1005e008c243806b02f201b4189801d002e07540298021073e0b444968ae911ed01b62d28d83116101ae01c802f0046121c61e80658c320072011c2f100ca330a008c2f100e6008c0088071030205fa027c03904aa08dc04080db00720bc42de8329005e020c09c806d003a070c0c1403f832600e601c86210086027c283881900f2098c4eb4039813e141c03582ef0a3a023c2a680a306ae0ffc01c811d007e39446768c1515ba013a01cc5bd0a0e047401c831305d1023e1fa80e680d701e404f80fd023a01ac13380fd00862ba40478ad1043100e601c80c681fb18841ab80e78a9a027e28e802f013e010c0df80fd05ea0c0c46080e705de008408a87270a9614ac12383bd015e095475380851b0504562de85b3008600bc46080210e4e091c1de832f02be15fc15185870dbe195416181f509fe049c75382e481cf00bc04f8043118206fc07340fd8b7a027c021802f037e16d446080e7004216dc2008727048e0bbc2de8cab07560b92073c02108a1027e39784410b7a00bc28e8159023a027c0ba86e90d6e1cbc2458301003e0b7c6b782e119de00e402c8afb12d21f3c1c084a4813f110c397403382560952017c499027e00bc39780430246027c019814901ce1c1c0a340e78012008417b4033813e04fc017872f0086048c2de85b715060bd4019848501fa1c1c07340fd87f6125a073c48505ea010c091823703622a7407c8d2312dd00ce01080330fea047c0ea8ae901ce2512017c5bd0906061401780fc813f04fc3978043024616f439b809f0906061407ec56701fa11942db8237052e3a9c08a877e813f1cbc0218123119a15fc190890b11ee11e404f8aec823f0c842b985950cce008408f8c9f1239051e24285bd08ca2a0c233842d07f616dc1cd841b046d04fe397812302372bfc02183210042046a094c8911b760fda091c57b0b7a06d467d8e77060604a4091848301c20b0425982fa825332e4381817d1a0a) (ReplayFast.packedGroup 6 0x162328004809711ac0024049890a0012023c427000901162c08d5080872a0c2db854300f5010624c8004800300044fc403f8002022201ec00113f500ee00087b88073000412b403780020c6201ac001167d00ce000877c806300044c6402f80022712016c001103d00ae00089f2805300044b9402780022772011c00118d100866c08258803f00040b6401d800227f200cc0011295005e00088c8802b118c002400380063b1a009c1011a4500466dd865d03aa0302001c0030081003e0018184801b000c608400b80063932003c483000b27a400289e9019e241a001c00302660032001c003001a003c20a801300222b3c003859f0b2e00342d0857b0b46141c5388a2f14a629b413c83e1028204ec51d83930015004e0698d38801f1104001c00d0006034c723800d008a34d402381450b3e001c2d18271001a16842bd8597147e05a45108141146e060c58a40038af61474008800d0aca07f40078373000613fa007c00f0026167c2d0857b0a0e0d9453383cd01ad00460068145001a16842bd859f0026004452e801514b2005c52b827d09de29541b28441079a050452d8173094628da00bca590026005c1bc8a54802f00342d0857b0b3e012c1ae8361066e01141e9401581a60aba008c013001a16842bd85a30b2e167c0088a5706f60dfc52a8a5902760504099835d02d228dc51483a304ba0062008c013001a16842d185970b3e0ffc0078a55070a296409d81410266034c0b48a371452104c6f283a30c0636bc37d80451441003e006857b19b5003606f800d0af6003c003857b001a290c00b851d14a5003e007822704361474523400f81be15ec0068a05002e008a006c0070af6168c2cf800d0a32141c7698a1514a6003c0088a4104d208844144011800e15ec2d1859f03820052007c57b048207b40038a531482090c524400d8af60044007800d0a3a007a008c011001e00342bd84f309f628545368a7101be08845208473003a01345338a23075a02a200fcced00250046003800f14a613cc0038a07001a294452783810025003e00680070b4215ec2d1859f0022294400f81c1003a01340f68a4d07ae287c0078370803f001c0088a07147a089406f401d80aa17ca008c01d001a284c00385a10af6168c2cf80df0446280c0e085f3009a07b402a83d714020dc4507800f95fa0eb400f89c4801b003c009800d000e15ec010851d14a6290411080bd006a009c0088a6700c600a403784dd000e294c2ec85db1b0e36bc67085cf148e288c27d80cd14e229ac13c8e6a80530fc40038a5308820ddc1b28a6f005629ac10683e5012e291a013c00714a608842bd835d07860e8c03e8a228047147450a4021882a2852006c0230019005e003821f043a281a00ac37103d900360098415002a008420a80070af6168c2cf83f1001e285452980bd03da005c120837709ba11042228a6f145e003427d8a470436009c1f28a6b019a3612013c275040a35a415d830905c500360038a53017a16842b285a30b2e167c53884ff04f20fb4006809b0126002a011c055000e15ec2d1859f03da005c72d83630786061a010c57b1416065c0038a4b003b089c06f401994aa0f0c510401180be0044084401582160046008814d142100461bd8383141d003602885f2800f1054003800d05c215ec06e400f8af6080a003c00d0cc6003c00382970b2e05da007c00d0af607b4000823b147e0c4c18e857b03da08ec51a8e01051216842d185971cee0a740658a1d002205640b781631461003600780151c2a167c2d180951b92385c70d8dcf01e2003200ac2e30af607b451f80010475003e15d80070af6386c14f8dcf067602c40068013082a080c5368ced14ba13ec16582cf14e2298451783e1050a366a006c57b01420904009851d040629b45118a15070e11cc533809100620fa2003c57b0a3215ec283800d14ba0c4c2cb8cab001a00040078a5d0626001c2cb8052801f15ec12f400d800e15ec2838dc91a0e29740908a2f001e00a419d800c801f0aec2cb8a710b6a16cc165819905ca291c53680b105060f846cd40078b4215ec03a8077014e1cd423489ff149229ac2a6824714e2148c3b987790eba244c3a487630ede15f41528006801b29b450a801319da1be41c38a66800f107c00640018012001c01081750dc2192c34b8001001e005400c8913020203fc02e40198002001c0ba86e10012124a00ac0050002001c00480150b16008c0838912802b001400084bd000e05d400e86e0801f001400084bd000e05d43708009003a162c0118769122500060108027002a000413180788003057c00381750dd619ec0008981002a274c0ce830f062209dc37386c10dc2192c36f8021001e03ec4ed80df13b212c4147857d12c236ec0ef81a503ae085427384e90a8a0cc42f7401580f20014003800f0a3600040ba86e10d2e192c0048573003219f429587d51b7607540d58a970692005401d810e801f057c0098001000e00b40ba86eb0cf61ba435b86e10c96183c15d8021000a00242b9800f029e2b444c0819d18e235541d48311095209dc204840513b603142fb84810cde19c46b382fd092a077c0a585ff02d5003e40d81750dc2192c25980090ae6162c33e852b10061c5c3ea8dbb03aa0784007402d804e001c0ba86e1001215cc092800702ea1bac33d86e90d6e))) (q (ReplayFast.packedGroup 4 0x140a4801d001a327c2cc82f50b76150c277800b0eea03cc0008113074900360208005039616da001c0df004a00a40af82a5005e009c00e8067000214f401c840b00660bbc2de82f9003200340518297055a0bd400180210091000e013815f005200b40268013008e01040a480030095003601280390052057c152802f004e00740338001081600cc2de800d005a013464280410c9216dc027865505ea011401e400d804a00e4011800d00910096021815e802f18fc6a58025002d00e6014858f0046057c4de85790de2190c028803f000a01040238149002a327c045803880a3008c028802e806f00dc1b58028801f001c0074043937a231c00b80df03b6116c014400d803a00cc014815f054a0154013822f001a0b9402384710086014c29f853d005e0e3c00040438b7a102c02184af0001014e1798009045e0154018802902be0a942bc858f0066165434a806916a6305c32986670d8a0bd407c81490022018401781a9000a014c17285ba809314f400d89bd0052057c1528579003e0074019840b17ea0124013841f03260064396803d05ca013e2de85b30a9609aa01fc055007e057c011846d009d0156243802f090e008c024805180a2009a029c543067a00f409e801c80a301fc4c9404f94fa00a2002c04700820012026c44d0911) (q (ReplayFast.packedGroup 2 0x57c0c8845a800f00140138577000600a4004801b0b1e005c0af40058046057c003801f005a009c01b8007003e0012003c03502be007c0168027001e16f40a88028800b0fe40198003000e01040238005002a0524077844b06ca00a400586650c2600ac016803b0f1e00c2005c0410006001c0238015071a) (ReplayFast.packedGroup 1 0x57c0148027000200b42c7800506dd0006014858f0012000c0138577000a16543298667000200440af4001800e00040148009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22319 : (runProg 6 (evenMask 217) (s22319,get4 s22319 0) p22319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h15 h28 h30 h56 h64 h76 h84 h87 h90 h93 h107 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22319 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5017 u106 106) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u3 3),Z5954,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2023 71),Z7243,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3422⟩,⟨⟨Z287,(R (R Z5181 u84 84) u124 124),Z287,Z287⟩,⟨(R u7 Z1146 7),Z6723,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2368 62),Z7494,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3642⟩,⟨⟨Z459,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),Z459,Z459⟩,⟨(R u127 Z1586 127),Z6851,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2663 u123 123),Z7777,(R Z2663 u123 123),(R Z2663 u123 123)⟩,(R Z4052 u84 84)⟩,⟨⟨Z703,(R (R (R Z5614 u56 56) u106 106) u120 120),Z703,Z703⟩,⟨Z1825,Z7011,Z1825,Z1825⟩,(R u57 Z3033 57),(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5058 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R Z6062 u28 28),Z982,Z982⟩,⟨(R u57 Z2091 57),Z7294,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3489⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z6756,Z1235,Z1235⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7550,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3733⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5437,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1652,Z6886,Z1652,Z1652⟩,Z2729,(R Z4172 u84 84)⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R Z1923 u117 117),Z7063,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3205 126),Z4929⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5099 u56 56) u84 84) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,Z6394,Z1076,Z1076⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7377,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3545⟩,⟨⟨(R u7 Z342 7),(R Z5299 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1361,Z6785,Z1361,Z1361⟩,⟨Z2573,Z7615,Z2573,Z2573⟩,Z3780⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R (R Z5491 u56 56) u112 112) u120 120),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u65 Z1701 65),Z6915,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2821 u117 117) u120 120),(R Z4332 u106 106)⟩,⟨⟨(R u65 Z840 65),(R (R Z5740 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1961,Z7121,Z1961,Z1961⟩,Z3318,Z4958⟩⟩,⟨⟨⟨Z160,(R Z5140 u84 84),Z160,Z160⟩,⟨Z1118,Z6594,Z1118,Z1118⟩,⟨Z2339,(R Z7446 u28 28),Z2339,Z2339⟩,Z3593⟩,⟨⟨(R u1 Z392 1),(R Z5344 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1426 76),Z6816,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2620,(R Z7741 u28 28),Z2620,Z2620⟩,Z3859⟩,⟨⟨Z653,(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120),Z653,Z653⟩,⟨(R (R Z1762 u100 100) u106 106),Z6957,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u57 Z2947 57),(R Z4622 u112 112)⟩,⟨⟨Z879,(R (R (R Z5820 u56 56) u112 112) u120 120),Z879,Z879⟩,⟨(R u7 Z1987 7),Z7166,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3357,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5033 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R Z5989 u28 28),Z958,Z958⟩,⟨Z2048,(R Z7252 u28 28),Z2048,Z2048⟩,Z3428⟩,⟨⟨Z291,(R Z5193 u90 90),Z291,Z291⟩,⟨Z1182,Z6733,Z1182,Z1182⟩,⟨(R (R Z2396 u106 106) u112 112),Z7510,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3649⟩,⟨⟨(R Z463 u12 12),(R (R Z5397 u90 90) u112 112),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨Z1606,Z6864,Z1606,Z1606⟩,⟨Z2670,Z7802,Z2670,Z2670⟩,Z4072⟩,⟨⟨(R u71 Z739 71),(R (R Z5640 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1834,Z7021,Z1834,Z1834⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z4911 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z992 u28 28),(R Z6194 u28 28),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7300,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3500⟩,⟨⟨(R u71 Z327 71),(R (R Z5244 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),Z6762,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7568 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3750⟩,⟨⟨(R u76 Z573 76),Z5456,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1658,Z6890,Z1658,Z1658⟩,Z2744,(R Z4192 u90 90)⟩,⟨⟨(R u76 Z785 76),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1930,Z7075,Z1930,Z1930⟩,(R u126 Z3209 126),(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5109 u84 84) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,Z6486,Z1082,Z1082⟩,⟨(R u107 Z2228 107),Z7406,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3563⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5310 u56 56) u120 120) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,Z6791,Z1369,Z1369⟩,⟨Z2585,Z7641,Z2585,Z2585⟩,Z3805⟩,⟨⟨Z599,(R (R (R Z5503 u56 56) u117 117) u120 120),Z599,Z599⟩,⟨Z1712,Z6923,Z1712,Z1712⟩,(R (R Z2850 u56 56) u63 63),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5762 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,(R Z7129 u28 28),Z1968,Z1968⟩,Z3323,(R (R Z4963 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1124,Z6646,Z1124,Z1124⟩,⟨(R Z2346 u125 125),Z7461,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3606⟩,⟨⟨(R u65 Z418 65),(R (R Z5355 u90 90) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R Z6829 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2637,(R Z7748 u28 28),Z2637,Z2637⟩,Z3863⟩,⟨⟨(R Z675 u30 30),(R (R (R (R Z5569 u56 56) u93 93) u112 112) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1787 u3 3) u43 43),Z6980,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R u121 Z2953 121),(R (R (R Z4662 u56 56) u112 112) u120 120)⟩,⟨⟨Z909,(R (R (R Z5835 u56 56) u120 120) u124 124),Z909,Z909⟩,⟨(R u7 Z1995 7),Z7183,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375,(R Z4996 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5038 u112 112) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z6002,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7267,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3454⟩,⟨⟨Z295,(R (R Z5204 u90 90) u117 117),Z295,Z295⟩,⟨Z1203,Z6739,Z1203,Z1203⟩,⟨(R (R Z2425 u15 15) u63 63),Z7520,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,Z3689⟩,⟨⟨Z493,(R (R Z5406 u90 90) u124 124),Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6869,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2681,Z7830,Z2681,Z2681⟩,(R Z4094 u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z5655 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1885,Z7037,Z1885,Z1885⟩,(R u62 Z3181 62),(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z6238,Z1032,Z1032⟩,⟨Z2141,Z7332,Z2141,Z2141⟩,Z3512⟩,⟨⟨Z334,(R Z5264 u117 117),Z334,Z334⟩,⟨(R (R Z1282 u90 90) u93 93),Z6772,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2518 57),(R Z7590 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3757⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5465 u106 106),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u1 Z1674 1),Z6894,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 Z2781 62),(R Z4272 u90 90)⟩,⟨⟨Z798,(R (R Z5713 u106 106) u117 117),Z798,Z798⟩,⟨Z1950,Z7088,Z1950,Z1950⟩,(R u127 Z3257 127),(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5120 u84 84) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1098 u30 30),Z6514,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2302,Z7423,Z2302,Z2302⟩,Z3569⟩,⟨⟨(R u71 Z366 71),(R (R Z5327 u90 90) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,Z6801,Z1378,Z1378⟩,⟨Z2605,(R Z7695 u28 28),Z2605,Z2605⟩,Z3823⟩,⟨⟨Z629,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),Z629,Z629⟩,⟨Z1724,(R Z6936 u28 28),Z1724,Z1724⟩,(R u57 Z2939 57),(R (R (R Z4502 u56 56) u100 100) u120 120)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5770 u106 106) u112 112) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1973,Z7138,Z1973,Z1973⟩,Z3333,(R (R Z4972 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,Z6710,Z1128,Z1128⟩,⟨(R u62 Z2354 62),Z7472,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3613⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1542 126),(R Z6839 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2646,(R Z7754 u28 28),Z2646,Z2646⟩,Z3873⟩,⟨⟨Z684,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z684,Z684⟩,⟨(R (R Z1791 u3 3) u43 43),Z6991,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5848 u112 112) u117 117) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z7203,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3385,(R Z5002 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5044 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z974,Z6030,Z974,Z974⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7276,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3470⟩,⟨⟨(R u7 Z316 7),(R Z5218 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6746,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7532,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3710⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z5421 u93 93) u106 106),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1643,Z6877,Z1643,Z1643⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4114 u124 124)⟩,⟨⟨Z754,(R (R Z5666 u100 100) u106 106),Z754,Z754⟩,⟨Z1919,Z7056,Z1919,Z1919⟩,(R u126 Z3201 126),Z4922⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1070 u87 87) u93 93),Z6322,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z2162 u44 44),(R Z7357 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3524⟩,⟨⟨(R u7 Z338 7),(R (R Z5273 u106 106) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6780,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2547 121),(R Z7596 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨(R u76 Z586 76),(R Z5481 u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1694 65),Z6899,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2795 u56 56),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5732 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1955,Z7102,Z1955,Z1955⟩,(R u127 (R Z3261 u125 125) 127),(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R Z6550 u28 28),Z1106,Z1106⟩,⟨Z2319,Z7437,Z2319,Z2319⟩,Z3575⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5333 u90 90) u93 93) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1390 u123 123),Z6809,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2611,Z7716,Z2611,Z2611⟩,Z3835⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5539 u56 56) u93 93) u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1744,Z6941,Z1744,Z1744⟩,(R u57 Z2943 57),(R Z4540 u117 117)⟩,⟨⟨Z873,(R (R (R Z5780 u56 56) u106 106) u120 120),Z873,Z873⟩,⟨Z1977,Z7153,Z1977,Z1977⟩,Z3351,(R Z4981 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),Z247,Z247⟩,⟨(R u7 Z1139 7),Z6718,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2362 62),Z7482,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3618⟩,⟨⟨Z440,(R (R Z5369 u90 90) u117 117),Z440,Z440⟩,⟨Z1555,(R Z6843 u28 28),Z1555,Z1555⟩,⟨Z2655,(R Z7766 u28 28),Z2655,Z2655⟩,Z3877⟩,⟨⟨Z699,(R Z5601 u112 112),Z699,Z699⟩,⟨Z1819,(R Z6995 u28 28),Z1819,Z1819⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨Z922,(R (R (R Z5860 u56 56) u120 120) u124 124),Z922,Z922⟩,⟨(R u71 Z2018 71),Z7220,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3412,(R (R Z5009 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5018 u56 56) u106 106) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u3 3),Z5974,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2030,Z7247,Z2030,Z2030⟩,Z3424⟩,⟨⟨Z288,(R (R (R Z5184 u56 56) u84 84) u120 120),Z288,Z288⟩,⟨(R u7 Z1148 7),Z6724,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2382 126),Z7496,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3644⟩,⟨⟨Z460,(R (R (R Z5380 u90 90) u106 106) u124 124),Z460,Z460⟩,⟨(R u127 Z1589 127),Z6856,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2665 u123 123),Z7780,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4056⟩,⟨⟨Z704,(R Z5625 u112 112),Z704,Z704⟩,⟨Z1828,Z7014,Z1828,Z1828⟩,(R (R Z3092 u44 44) u64 64),(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5059 u84 84) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,Z6094,Z983,Z983⟩,⟨(R u57 Z2093 57),Z7295,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3491⟩,⟨⟨(R u71 Z322 71),(R Z5237 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),Z6757,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2463,Z7555,Z2463,Z2463⟩,Z3735⟩,⟨⟨Z531,(R (R Z5440 u56 56) u120 120),Z531,Z531⟩,⟨Z1654,Z6887,Z1654,Z1654⟩,Z2735,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R (R Z5695 u56 56) u100 100) u120 120),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1924,Z7070,Z1924,Z1924⟩,(R u126 Z3206 126),Z4931⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5102 u84 84) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z6406,Z1077,Z1077⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7378,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3546⟩,⟨⟨(R u7 Z343 7),(R (R Z5300 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),Z6786,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2579,Z7616,Z2579,Z2579⟩,Z3782⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5494,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u65 Z1703 65),Z6919,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2825,Z4340⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,Z7123,Z1963,Z1963⟩,Z3319,(R Z4959 u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z5141 u84 84) u112 112),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1119,Z6602,Z1119,Z1119⟩,⟨(R Z2342 u125 125),(R Z7448 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3594⟩,⟨⟨(R u1 Z396 1),(R (R Z5345 u90 90) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6818,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2623,(R Z7742 u28 28),Z2623,Z2623⟩,Z3860⟩,⟨⟨Z654,(R (R (R Z5549 u93 93) u106 106) u124 124),Z654,Z654⟩,⟨(R Z1763 u106 106),Z6966,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u57 Z2948 57),(R Z4636 u117 117)⟩,⟨⟨Z882,(R (R Z5821 u112 112) u124 124),Z882,Z882⟩,⟨(R u7 Z1990 7),Z7170,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5034 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5990 u28 28),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2053 u56 56),(R Z7255 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3430⟩,⟨⟨Z292,(R Z5197 u90 90),Z292,Z292⟩,⟨Z1187,Z6735,Z1187,Z1187⟩,⟨Z2401,(R Z7512 u28 28),Z2401,Z2401⟩,Z3651⟩,⟨⟨(R u76 Z467 76),(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1614,Z6866,Z1614,Z1614⟩,⟨Z2674,Z7803,Z2674,Z2674⟩,(R Z4074 u100 100)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1837,Z7029,Z1837,Z1837⟩,(R u62 (R u57 Z3129 57) 62),(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5071 u84 84) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z994 u28 28),Z6202,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7302,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3501⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z6764,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2507,(R Z7578 u28 28),Z2507,Z2507⟩,Z3752⟩,⟨⟨(R u76 Z575 76),(R Z5457 u112 112),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1663 1),(R Z6891 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2772,Z4196⟩,⟨⟨(R u76 Z790 76),(R Z5709 u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1931,Z7076,Z1931,Z1931⟩,(R u126 (R Z3210 u125 125) 126),(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1083,(R Z6494 u28 28),Z1083,Z1083⟩,⟨(R (R u107 Z2241 107) u123 123),Z7409,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3564⟩,⟨⟨(R u71 Z363 71),(R (R Z5320 u90 90) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,Z6794,Z1372,Z1372⟩,⟨Z2589,(R Z7650 u28 28),Z2589,Z2589⟩,Z3806⟩,⟨⟨Z609,(R (R (R Z5506 u56 56) u120 120) u124 124),Z609,Z609⟩,⟨Z1713,Z6925,Z1713,Z1713⟩,(R u127 Z2868 127),(R (R (R Z4412 u56 56) u93 93) u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5765 u56 56) u106 106) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1969,(R Z7130 u28 28),Z1969,Z1969⟩,Z3325,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R (R Z5149 u84 84) u106 106),(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨Z1125,Z6666,Z1125,Z1125⟩,⟨(R Z2347 u125 125),Z7463,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3609⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),Z6831,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2642,(R Z7749 u28 28),Z2642,Z2642⟩,Z3864⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5570 u93 93) u112 112) u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1788 u3 3),Z6981,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u121 Z2961 121),(R (R (R Z4664 u56 56) u112 112) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5839 u112 112) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z7195,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3376,(R Z4997 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5039 u56 56) u112 112) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),Z6010,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7270,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3456⟩,⟨⟨Z296,(R (R (R Z5205 u56 56) u90 90) u120 120),Z296,Z296⟩,⟨(R Z1205 u56 56),Z6740,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2426 u15 15) u43 43) u63 63),(R Z7524 u28 28),(R (R (R Z2426 u15 15) u43 43) u63 63),(R (R (R Z2426 u15 15) u43 43) u63 63)⟩,Z3696⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1637,Z6872,Z1637,Z1637⟩,⟨Z2682,Z7848,Z2682,Z2682⟩,Z4104⟩,⟨⟨(R u71 Z748 71),(R (R Z5656 u100 100) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1893 u5 5),Z7048,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u62 Z3191 62),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5080 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1034,Z6266,Z1034,Z1034⟩,⟨(R Z2157 u44 44),Z7346,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3517⟩,⟨⟨(R u7 Z335 7),(R (R Z5265 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6774,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2535 121),(R Z7591 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3759⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5466 u106 106) u112 112),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u1 Z1675 1),Z6895,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u62 Z2789 62),(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5714 u56 56) u106 106) u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1951,Z7090,Z1951,Z1951⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z4942 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5123 u84 84) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1102 u30 30),Z6526,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2310,Z7427,Z2310,Z2310⟩,Z3570⟩,⟨⟨(R u71 Z367 71),(R (R Z5329 u90 90) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,Z6806,Z1381,Z1381⟩,⟨Z2607,Z7705,Z2607,Z2607⟩,Z3824⟩,⟨⟨Z632,(R Z5534 u93 93),Z632,Z632⟩,⟨Z1726,Z6937,Z1726,Z1726⟩,(R u57 Z2940 57),(R (R (R Z4504 u56 56) u100 100) u120 120)⟩,⟨⟨Z859,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),Z859,Z859⟩,⟨Z1974,Z7143,Z1974,Z1974⟩,Z3337,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z6713,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2356 62),Z7473,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3614⟩,⟨⟨(R u65 Z430 65),(R (R Z5363 u90 90) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1546 126),(R Z6840 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2649,(R Z7757 u28 28),Z2649,Z2649⟩,Z3874⟩,⟨⟨Z687,(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),Z687,Z687⟩,⟨(R u107 Z1805 107),(R Z6992 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4696 u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z7208,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3386,(R Z5005 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z6031,Z976,Z976⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7278,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3471⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R Z5219 u56 56) u120 120),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6749,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u127 Z2441 127),Z7539,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3712⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5424 u93 93) u112 112),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1646,Z6881,Z1646,Z1646⟩,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R Z4146 u84 84)⟩,⟨⟨Z758,(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),Z758,Z758⟩,⟨(R Z1920 u117 117),(R Z7058 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3202 126),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5088 u84 84) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6342,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7360 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3528⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5274 u56 56) u106 106) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z6781,Z1341,Z1341⟩,⟨(R u121 Z2548 121),Z7605,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3764⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5484 u117 117),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u65 Z1695 65),Z6900,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2815 126),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨(R u1 Z817 1),(R (R Z5734 u112 112) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1956,Z7107,Z1956,Z1956⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5132 u84 84) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z6558 u28 28),Z1108,Z1108⟩,⟨Z2320,Z7439,Z2320,Z2320⟩,Z3579⟩,⟨⟨Z386,(R (R (R Z5336 u90 90) u93 93) u117 117),Z386,Z386⟩,⟨(R Z1391 u123 123),Z6810,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2612,Z7725,Z2612,Z2612⟩,Z3840⟩,⟨⟨(R Z650 u93 93),(R (R Z5543 u93 93) u106 106),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1757,Z6944,Z1757,Z1757⟩,(R u57 Z2944 57),(R (R Z4544 u56 56) u120 120)⟩,⟨⟨Z875,(R (R (R (R Z5783 u56 56) u106 106) u117 117) u120 120),Z875,Z875⟩,⟨(R u7 Z1981 7),Z7156,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3352,Z4983⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R Z5176 u84 84) u112 112) u124 124),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u7 Z1141 7),Z6719,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2364 62),Z7486,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3619⟩,⟨⟨Z446,(R (R (R Z5370 u56 56) u90 90) u120 120),Z446,Z446⟩,⟨(R (R Z1578 u15 15) u63 63),(R Z6846 u28 28),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2658,(R Z7768 u28 28),Z2658,Z2658⟩,Z3878⟩,⟨⟨Z700,(R (R Z5605 u56 56) u120 120),Z700,Z700⟩,⟨Z1821,(R Z6996 u28 28),Z1821,Z1821⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4722 u56 56) u120 120) u124 124)⟩,⟨⟨Z926,(R (R (R Z5866 u56 56) u120 120) u124 124),Z926,Z926⟩,⟨(R u71 Z2019 71),Z7222,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3413,(R Z5013 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5029 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u3 3),Z5978,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2035,(R Z7249 u28 28),Z2035,Z2035⟩,Z3425⟩,⟨⟨Z289,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z289,Z289⟩,⟨(R u7 Z1149 7),Z6726,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2384 126),Z7501,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3645⟩,⟨⟨(R Z461 u12 12),(R (R Z5390 u90 90) u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u127 Z1598 127),Z6858,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2666,Z7798,Z2666,Z2666⟩,(R Z4060 u90 90)⟩,⟨⟨(R u71 Z733 71),(R (R Z5629 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1830,Z7017,Z1830,Z1830⟩,(R (R Z3093 u28 28) u64 64),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5067 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R Z6130 u28 28),Z986,Z986⟩,⟨(R Z2105 u43 43),(R Z7297 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3493⟩,⟨⟨(R u71 Z324 71),(R Z5240 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z6759,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7559,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3737⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1655,Z6888,Z1655,Z1655⟩,Z2740,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z782 u15 15),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1925,(R Z7072 u28 28),Z1925,Z1925⟩,(R u126 Z3207 126),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5105 u84 84) u93 93) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,Z6422,Z1079,Z1079⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7399,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3547⟩,⟨⟨(R u7 Z344 7),(R Z5301 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),Z6787,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2581,Z7625,Z2581,Z2581⟩,Z3789⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5495 u117 117),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u65 Z1704 65),Z6920,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2837,(R Z4356 u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1965,Z7127,Z1965,Z1965⟩,Z3321,Z4960⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z5142 u84 84),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1121,Z6610,Z1121,Z1121⟩,⟨(R Z2344 u125 125),(R Z7451 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3595⟩,⟨⟨(R u1 Z398 1),(R Z5346 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z6820,Z1461,Z1461⟩,⟨Z2632,(R Z7743 u28 28),Z2632,Z2632⟩,Z3861⟩,⟨⟨Z657,(R (R Z5559 u93 93) u112 112),Z657,Z657⟩,⟨(R (R Z1764 u100 100) u106 106),Z6971,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u121 Z2951 121),(R (R Z4638 u56 56) u120 120)⟩,⟨⟨Z887,(R Z5824 u117 117),Z887,Z887⟩,⟨(R u7 Z1992 7),Z7172,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372,(R (R Z4988 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5036 u112 112),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5991 u28 28),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2054 u56 56),Z7258,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3445⟩,⟨⟨Z293,(R (R Z5198 u90 90) u106 106),Z293,Z293⟩,⟨Z1193,Z6737,Z1193,Z1193⟩,⟨Z2403,Z7515,Z2403,Z2403⟩,Z3663⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6867,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2675,Z7810,Z2675,Z2675⟩,(R Z4082 u106 106)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5650 u56 56) u120 120) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z7030,Z1871,Z1871⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4914 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z996 u28 28),Z6206,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2126 121),Z7308,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3503⟩,⟨⟨(R u71 Z331 71),(R Z5258 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z6766,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2509 57),Z7581,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5458,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u1 Z1668 1),Z6892,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u62 Z2777 62),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u76 Z795 76),(R (R Z5710 u106 106) u112 112),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1937,Z7077,Z1937,Z1937⟩,(R u127 Z3245 127),(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z6502,Z1088,Z1088⟩,⟨Z2295,Z7416,Z2295,Z2295⟩,Z3566⟩,⟨⟨(R u71 Z364 71),(R Z5321 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,(R Z6796 u28 28),Z1373,Z1373⟩,⟨Z2596,Z7668,Z2596,Z2596⟩,Z3813⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5511 u93 93) u106 106),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1714,Z6927,Z1714,Z1714⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z4460 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),(R (R Z5766 u106 106) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1971,(R Z7132 u28 28),Z1971,Z1971⟩,Z3326,(R (R Z4969 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1126,Z6682,Z1126,Z1126⟩,⟨Z2348,Z7466,Z2348,Z2348⟩,Z3610⟩,⟨⟨(R u65 Z422 65),(R (R Z5357 u90 90) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z6832,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2643,(R Z7751 u28 28),Z2643,Z2643⟩,Z3866⟩,⟨⟨(R Z677 u30 30),(R (R Z5573 u93 93) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z6982 u28 28),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R u121 Z2962 121),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5840 u56 56) u112 112) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z7197,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3382,(R (R Z4998 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5040 u112 112) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,Z6022,Z971,Z971⟩,⟨(R (R Z2079 u100 100) u120 120),Z7273,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3458⟩,⟨⟨(R u7 Z305 7),(R (R Z5206 u90 90) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u56 56),Z6741,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2427 u15 15) u43 43) u63 63),(R Z7526 u28 28),(R (R (R Z2427 u15 15) u43 43) u63 63),(R (R (R Z2427 u15 15) u43 43) u63 63)⟩,Z3703⟩,⟨⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1638,Z6875,Z1638,Z1638⟩,Z2686,(R Z4108 u117 117)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1899,Z7051,Z1899,Z1899⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4919 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u5 5),Z6294,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z2159 u44 44),(R Z7353 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3519⟩,⟨⟨(R u7 Z336 7),(R Z5269 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6777,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2541 121),(R Z7592 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3760⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5467 u106 106),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u65 Z1689 65),Z6896,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2790 62),(R Z4284 u90 90)⟩,⟨⟨(R Z808 u112 112),(R Z5725 u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1952,Z7093,Z1952,Z1952⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z6538 u28 28),Z1103,Z1103⟩,⟨Z2316,Z7433,Z2316,Z2316⟩,Z3572⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5330 u90 90) u93 93) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,Z6807,Z1384,Z1384⟩,⟨Z2608,Z7707,Z2608,Z2608⟩,Z3830⟩,⟨⟨(R Z646 u93 93),(R Z5536 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1729,Z6939,Z1729,Z1729⟩,(R u57 Z2941 57),(R Z4516 u106 106)⟩,⟨⟨Z864,(R (R (R Z5772 u106 106) u112 112) u124 124),Z864,Z864⟩,⟨Z1975,Z7145,Z1975,Z1975⟩,Z3339,(R (R (R Z4976 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5165 u84 84) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z6715,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2358 62),Z7474,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3615⟩,⟨⟨(R u65 Z431 65),(R (R Z5366 u90 90) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z6841 u28 28),Z1553,Z1553⟩,⟨Z2651,(R Z7760 u28 28),Z2651,Z2651⟩,Z3875⟩,⟨⟨Z693,(R (R (R Z5595 u56 56) u100 100) u120 120),Z693,Z693⟩,⟨(R u107 Z1808 107),(R Z6993 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨Z917,(R (R Z5854 u56 56) u120 120),Z917,Z917⟩,⟨(R u71 Z2013 71),Z7210,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3388,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5052 u117 117) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z6046,Z977,Z977⟩,⟨Z2083,Z7285,Z2083,Z2083⟩,Z3472⟩,⟨⟨(R u71 Z318 71),(R Z5224 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6752,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u127 Z2443 127),Z7547,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3713⟩,⟨⟨(R u76 Z525 76),(R Z5425 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1649,Z6884,Z1649,Z1649⟩,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z774,(R (R (R Z5684 u56 56) u100 100) u120 120),Z774,Z774⟩,⟨(R Z1921 u117 117),Z7059,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 Z3203 126),Z4926⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5096 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6358,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7370,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3531⟩,⟨⟨(R u7 Z340 7),(R (R Z5289 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,Z6782,Z1355,Z1355⟩,⟨Z2560,Z7607,Z2560,Z2560⟩,Z3776⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5485 u56 56) u120 120),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u65 Z1698 65),Z6901,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2816 126),Z4320⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1957,Z7111,Z1957,Z1957⟩,(R u127 (R u126 Z3294 126) 127),(R (R Z4950 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z6562 u28 28),Z1114,Z1114⟩,⟨Z2332,Z7443,Z2332,Z2332⟩,Z3589⟩,⟨⟨Z387,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),Z387,Z387⟩,⟨(R Z1392 u123 123),Z6811,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2613,(R Z7736 u28 28),Z2613,Z2613⟩,Z3854⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5544 u93 93) u106 106) u112 112),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6947,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u57 Z2945 57),(R (R Z4576 u106 106) u117 117)⟩,⟨⟨Z877,(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),Z877,Z877⟩,⟨(R u7 Z1984 7),Z7157,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3353,(R Z4984 u112 112)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z5178 u84 84),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u7 Z1143 7),Z6720,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2365 62),Z7489,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3620⟩,⟨⟨Z450,(R (R (R Z5375 u90 90) u106 106) u112 112),Z450,Z450⟩,⟨(R (R Z1579 u15 15) u63 63),(R Z6847 u28 28),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R Z2660 u123 123),Z7769,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3879⟩,⟨⟨Z701,(R (R Z5610 u106 106) u112 112),Z701,Z701⟩,⟨Z1822,(R Z6999 u28 28),Z1822,Z1822⟩,(R u57 Z3020 57),(R (R (R Z4724 u56 56) u120 120) u124 124)⟩,⟨⟨Z930,(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124),Z930,Z930⟩,⟨(R u71 Z2021 71),Z7227,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3415,(R (R Z5014 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5030,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z943 u3 3),Z5986,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2041,(R Z7250 u28 28),Z2041,Z2041⟩,Z3427⟩,⟨⟨Z290,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),Z290,Z290⟩,⟨Z1151,Z6732,Z1151,Z1151⟩,⟨(R u126 Z2394 126),Z7503,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3647⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1600 u87 87) u93 93),Z6861,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2668,Z7801,Z2668,Z2668⟩,Z4064⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5635 u56 56) u112 112) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1831,Z7020,Z1831,Z1831⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5069 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z6162,Z989,Z989⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7298,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3498⟩,⟨⟨(R u71 Z326 71),(R Z5243 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),Z6761,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7567,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3739⟩,⟨⟨(R u107 Z538 107),(R Z5454 u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1656,Z6889,Z1656,Z1656⟩,Z2741,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1928,Z7073,Z1928,Z1928⟩,(R u126 Z3208 126),(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5108 u84 84) u93 93) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1080,Z6442,Z1080,Z1080⟩,⟨(R u107 Z2226 107),Z7404,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3550⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1368,Z6788,Z1368,Z1368⟩,⟨Z2582,Z7634,Z2582,Z2582⟩,Z3803⟩,⟨⟨(R u76 Z593 76),(R (R Z5496 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1706,(R Z6922 u28 28),Z1706,Z1706⟩,(R (R Z2849 u56 56) u63 63),(R (R Z4360 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),(R (R Z5761 u106 106) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1966,(R Z7128 u28 28),Z1966,Z1966⟩,Z3322,Z4961⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z5144 u84 84) u117 117),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1123,Z6622,Z1123,Z1123⟩,⟨(R Z2345 u125 125),Z7454,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3596⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1469 u30 30),Z6822,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2635,(R Z7746 u28 28),Z2635,Z2635⟩,Z3862⟩,⟨⟨Z663,(R (R Z5564 u93 93) u124 124),Z663,Z663⟩,⟨Z1771,(R Z6972 u28 28),Z1771,Z1771⟩,(R u121 Z2952 121),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨Z897,(R (R (R Z5832 u56 56) u117 117) u120 120),Z897,Z897⟩,⟨(R u7 Z1993 7),Z7173,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373,(R (R Z4995 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5037 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z5998,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2055 u56 56),Z7265,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3452⟩,⟨⟨Z294,(R (R Z5201 u90 90) u112 112),Z294,Z294⟩,⟨Z1199,(R Z6738 u28 28),Z1199,Z1199⟩,⟨(R (R Z2423 u15 15) u43 43),Z7517,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,Z3675⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6868,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2680,Z7825,Z2680,Z2680⟩,(R Z4084 u106 106)⟩,⟨⟨(R u71 Z745 71),(R (R Z5653 u100 100) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,Z7034,Z1879,Z1879⟩,(R u62 (R u57 Z3131 57) 62),(R Z4915 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5077 u84 84) u90 90),Z35,Z35⟩,⟨Z1023,Z6226,Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z7325,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3505⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5262,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1277 121),(R Z6769 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2512 57),Z7583,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨(R u76 Z578 76),(R (R Z5461 u56 56) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u1 Z1672 1),Z6893,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2780 62),(R Z4256 u90 90)⟩,⟨⟨(R u76 Z796 76),(R Z5711 u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1940,Z7080,Z1940,Z1940⟩,(R u127 Z3246 127),(R (R Z4940 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5117 u84 84) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z6506,Z1095,Z1095⟩,⟨Z2300,Z7418,Z2300,Z2300⟩,Z3568⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5324 u56 56) u90 90) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1375,Z6799,Z1375,Z1375⟩,⟨Z2602,(R Z7692 u28 28),Z2602,Z2602⟩,Z3821⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5514 u93 93) u112 112),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1723,Z6934,Z1723,Z1723⟩,(R u57 Z2938 57),(R Z4472 u100 100)⟩,⟨⟨(R u65 Z854 65),(R (R Z5768 u106 106) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1972,(R Z7135 u28 28),Z1972,Z1972⟩,Z3328,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5151 u84 84) u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1127,Z6702,Z1127,Z1127⟩,⟨(R u62 Z2351 62),Z7469,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3611⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),Z6834,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2645,(R Z7752 u28 28),Z2645,Z2645⟩,Z3868⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5574 u56 56) u93 93) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6990,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u121 Z2963 121),(R Z4680 u117 117)⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z5847 u56 56) u112 112) u117 117) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2007 71),Z7200,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3384,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5042,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z6029,Z973,Z973⟩,⟨(R (R Z2080 u112 112) u120 120),Z7275,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3469⟩,⟨⟨(R u7 Z306 7),Z5216,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,Z6743,Z1222,Z1222⟩,⟨(R u107 Z2438 107),(R Z7529 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3708⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R Z5420 u93 93),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1640,Z6876,Z1640,Z1640⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,Z7055,Z1902,Z1902⟩,(R u126 Z3200 126),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u5 5),(R Z6310 u28 28),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2161,(R Z7355 u28 28),Z2161,Z2161⟩,Z3521⟩,⟨⟨(R u7 Z337 7),(R Z5271 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1312 u28 28),Z6779,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2542 121),(R Z7595 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R (R Z5470 u56 56) u106 106) u120 120),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u65 Z1692 65),Z6898,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z2792 62),(R Z4292 u90 90)⟩,⟨⟨Z811,(R (R Z5729 u56 56) u120 120),Z811,Z811⟩,⟨Z1954,Z7100,Z1954,Z1954⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z4945 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5127 u84 84) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z6542 u28 28),Z1105,Z1105⟩,⟨Z2318,(R Z7434 u28 28),Z2318,Z2318⟩,Z3574⟩,⟨⟨(R u71 Z369 71),(R (R Z5332 u90 90) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1389 u123 123),(R Z6808 u28 28),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2610,Z7713,Z2610,Z2610⟩,Z3833⟩,⟨⟨Z647,(R (R Z5538 u93 93) u117 117),Z647,Z647⟩,⟨Z1735,Z6940,Z1735,Z1735⟩,(R u57 Z2942 57),Z4524⟩,⟨⟨Z866,(R (R (R Z5776 u56 56) u106 106) u120 120),Z866,Z866⟩,⟨Z1976,Z7147,Z1976,Z1976⟩,Z3341,(R (R Z4977 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5174 u84 84) u112 112) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z6716,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2360 62),Z7481,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3616⟩,⟨⟨Z436,(R Z5367 u90 90),Z436,Z436⟩,⟨Z1554,(R Z6842 u28 28),Z1554,Z1554⟩,⟨Z2652,(R Z7761 u28 28),Z2652,Z2652⟩,Z3876⟩,⟨⟨Z696,(R Z5598 u106 106),Z696,Z696⟩,⟨(R Z1814 u100 100),(R Z6994 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨Z918,(R (R (R Z5857 u56 56) u117 117) u120 120),Z918,Z918⟩,⟨(R u71 Z2016 71),Z7213,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3390,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5054 u56 56) u120 120) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,Z6058,Z980,Z980⟩,⟨(R u57 Z2089 57),Z7290,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3475⟩,⟨⟨(R u71 Z319 71),(R (R Z5231 u93 93) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z6754 u28 28),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7549,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3715⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1650,Z6885,Z1650,Z1650⟩,Z2726,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z778,(R (R (R Z5689 u100 100) u112 112) u117 117),Z778,Z778⟩,⟨(R Z1922 u117 117),Z7061,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 Z3204 126),(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5097 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z6362 u28 28),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7372,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3543⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5295 u56 56) u112 112) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z6783 u28 28),Z1358,Z1358⟩,⟨Z2567,Z7613,Z2567,Z2567⟩,Z3778⟩,⟨⟨(R u76 Z589 76),(R Z5488 u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1700 65),Z6912,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2818 126),Z4328⟩,⟨⟨(R u1 Z823 1),(R Z5739 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,Z7117,Z1959,Z1959⟩,Z3317,(R Z4956 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5138 u84 84) u106 106),Z141,Z141⟩,⟨Z1115,(R Z6563 u28 28),Z1115,Z1115⟩,⟨Z2336,(R Z7444 u28 28),Z2336,Z2336⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R (R Z5342 u90 90) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u123 123),Z6813,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2619,(R Z7739 u28 28),Z2619,Z2619⟩,Z3858⟩,⟨⟨Z652,(R (R (R Z5547 u93 93) u106 106) u117 117),Z652,Z652⟩,⟨(R (R Z1760 u100 100) u106 106),Z6954,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u57 Z2946 57),(R (R (R Z4578 u56 56) u106 106) u120 120)⟩,⟨⟨Z878,(R Z5817 u112 112),Z878,Z878⟩,⟨(R u7 Z1986 7),Z7165,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3355,Z4985⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u7 Z1145 7),(R Z6721 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2367 62),(R Z7491 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3632⟩,⟨⟨Z457,(R (R Z5376 u90 90) u106 106),Z457,Z457⟩,⟨Z1585,Z6849,Z1585,Z1585⟩,⟨(R Z2661 u123 123),Z7771,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3881⟩,⟨⟨Z702,(R Z5611 u106 106),Z702,Z702⟩,⟨Z1824,Z7009,Z1824,Z1824⟩,(R u57 Z3022 57),(R Z4904 u84 84)⟩,⟨⟨Z935,Z5947,Z935,Z935⟩,⟨(R u71 Z2022 71),Z7237,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3417,(R Z5015 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22319 ok22319)
