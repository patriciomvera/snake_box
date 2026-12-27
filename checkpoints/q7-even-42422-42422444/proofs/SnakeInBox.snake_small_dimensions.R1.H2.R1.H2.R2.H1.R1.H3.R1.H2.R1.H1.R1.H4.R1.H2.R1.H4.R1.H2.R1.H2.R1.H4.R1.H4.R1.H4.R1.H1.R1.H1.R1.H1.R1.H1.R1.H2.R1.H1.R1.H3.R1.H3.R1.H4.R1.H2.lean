import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s38470 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391773) (lf 828753600833699860) (lf 90117)) (node (lf 4228112407) (lf 1116994970222805003) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 864785692092792876) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179297) (lf 101165002874900) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 6494019610548032061466) (lf 79791760605864921497911300)) (node (lf 3020234789) (lf 126450682986507) (lf 3020234789) (lf 3020234789)) (node (lf 112713432342723) (lf 1008908577555529786) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755045) (lf 1044931878828441648) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139277) (lf 3408241) (lf 999900283352629284) (lf 139277)) (node (lf 97318390243469) (lf 1144000075715117084) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 109957874368584) (lf 14698537163) (lf 14698537163)) (node (lf 1007667) (lf 972865489569316872) (lf 1007667) (lf 1007667))) (node (node (lf 828750302433935496) (lf 1144000075715018763) (lf 118760410644548) (lf 828750302433935496)) (node (lf 12819308723) (lf 1008908577555300392) (lf 12819308723) (lf 12819308723)) (node (lf 65427317907479) (lf 9150593986731289870426) (lf 65427317907479) (lf 65427317907479)) (node (lf 14093884496544902529118) (lf 7453178237092054122508) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335429) (lf 3260711) (lf 999917874464931860) (lf 1335429)) (node (lf 35736342732817) (lf 981890281211904064) (lf 35736342732817) (lf 35736342732817)) (node (lf 175926223028256) (lf 8265060173910305767468) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 1103509462390210586) (lf 15504007363) (lf 15504007363))) (node (node (lf 42334217805837) (lf 3178833) (lf 8191210137324945391642) (lf 42334217805837)) (node (lf 88859811084653856798556166) (lf 136347495612427) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 9150620990736868098106) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 1103509464806129726) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812111379) (lf 3187075) (lf 909828290939273254) (lf 1812111379)) (node (lf 3154468903) (lf 864776897073512476) (lf 3154468903) (lf 3154468903)) (node (lf 1062962225558880396) (lf 9150620998433449492552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040053) (lf 8560081958509419560968) (lf 2040053) (lf 2040053))) (node (node (lf 120407194837147) (lf 6711214087) (lf 8560172060188781084734) (lf 120407194837147)) (node (lf 1107989974287270054) (lf 1008916274136809512) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825607806998102042) (lf 134699570651148) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067201) (lf 8560036924712169029644) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 828759098526138390) (lf 2483101701)) (node (lf 12953329821) (lf 109960223178824) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545776) (lf 9371954890327439704108) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808365639) (lf 1103489671851704356) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7527046286980976582794) (lf 3391835) (lf 8560081971703559094304) (lf 7527046286980976582794)) (node (lf 57727112224777) (lf 123152013983755) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 105559827841088) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857723248810) (lf 122060287205470) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5704425491) (lf 85770966892555) (lf 7453277332776530870314) (lf 5704425491)) (node (lf 1450033) (lf 1116978477548601372) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 9150621000632472748108) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 999917873659625480) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888187405) (lf 94563637493771) (lf 1071984269159415912) (lf 18143888187405)) (node (lf 105016045559979) (lf 126450682986536) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305037) (lf 101164197568520) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 891813890684928012) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 999917874599149590) (lf 13221666949)) (node (lf 6644097059) (lf 981896874993221643) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 900822186766958650) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 1103512761730449446) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433745) (lf 3309923) (lf 8781695102167609573408) (lf 1433745)) (node (lf 6862972516324592599178) (lf 1117019160485757030) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044953874296258756) (lf 918844280784126024) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 17114718415) (lf 7231790284410349322248) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563860629) (lf 900805692213133323) (lf 972885283463266352) (lf 14563860629)) (node (lf 864788446912544912) (lf 837764092583575592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1117019159478976596) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 972858892767887372) (lf 1007707) (lf 1007707))) (node (node (lf 103914386137229) (lf 918836583665713163) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 1117015860944044072) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195679) (lf 1103473177566429196) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260687) (lf 999917873928060940) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155655) (lf 3522845) (lf 972874286467776532) (lf 155655)) (node (lf 10805829783) (lf 900825487650652224) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117023) (lf 864785693166534700) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 1103472078725873686) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13490069641) (lf 3293511) (lf 8191120065332397817882) (lf 13490069641)) (node (lf 6778363941) (lf 139647037456468) (lf 6778363941) (lf 6778363941)) (node (lf 918844288368394372) (lf 1144016568389910586) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274537) (lf 107764488560708) (lf 7047274537) (lf 7047274537))) (node (node (lf 3288604689) (lf 3359091) (lf 8560181053094384680996) (lf 3288604689)) (node (lf 130303739076749) (lf 8486276978811053899804) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996997) (lf 8265123239698251857992) (lf 5167996997) (lf 5167996997)) (node (lf 13651140118577370775602) (lf 6493992579054663139336) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 972878685320429704) (lf 102263909990440) (lf 909835988728627270) (lf 972878685320429704)) (node (lf 16577454265) (lf 900825483422728232) (lf 16577454265) (lf 16577454265)) (node (lf 136904298930377) (lf 9372063002007264231514) (lf 136904298930377) (lf 136904298930377)) (node (lf 141304358887647) (lf 6125039685380314759180) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335431) (lf 3424553) (lf 7010456384819777716246) (lf 1335431)) (node (lf 10625756950164884652048) (lf 105559827677195) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691421873) (lf 981879282807242796) (lf 106115691421873) (lf 106115691421873)) (node (lf 55531981545509) (lf 134702523744288) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 95117487743109) (lf 3342673) (lf 972888580521803802) (lf 95117487743109)) (node (lf 11745419427) (lf 1008926169741606923) (lf 11745419427) (lf 11745419427)) (node (lf 127007486173379) (lf 900825484362317888) (lf 127007486173379) (lf 127007486173379)) (node (lf 136355080093896) (lf 1103503967650562116) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5570224147) (lf 3416479) (lf 1071957877524906022) (lf 5570224147)) (node (lf 7449468967) (lf 900805693018800156) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 112156897607756) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 118759604944904) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008776339) (lf 126452897726504) (lf 8560181070686570725444) (lf 102815008776339)) (node (lf 1107989973884518550) (lf 1144024264971190312) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610245066955) (lf 134703731400778) (lf 122610245066955) (lf 122610245066955)) (node (lf 1157564758855778496) (lf 7305676342096147333132) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 882806692101259286) (lf 4630618117)) (node (lf 123708011454621) (lf 1008916274136809479) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 9372062976718496792620) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 65427854647335) (lf 1103509463061299236) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385041) (lf 3539291) (lf 909828290536620064) (lf 385041)) (node (lf 10920940892388331913224) (lf 1117015861950873696) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7047028745) (lf 981890277923536960) (lf 7047028745) (lf 7047028745)) (node (lf 1941709) (lf 130856380227694) (lf 1941709) (lf 1941709))) (node (node (lf 10537312403) (lf 109960223064075) (lf 999900283755282474) (lf 10537312403)) (node (lf 4362477615) (lf 1116978477548617756) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 136347495612500) (lf 16040845519) (lf 16040845519)) (node (lf 141303956299993) (lf 5534689831825006821388) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1279039888305586188) (lf 1008900880973791243) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911276699) (lf 123151745466408) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 891787501265010696) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 7305766414088694906892) (lf 3227913) (lf 3227913)))) (node (node (node (lf 73735) (lf 3309887) (lf 6051252716781923729434) (lf 73735)) (node (lf 12013838499) (lf 1035940071326973963) (lf 12013838499) (lf 12013838499)) (node (lf 46734143692867) (lf 918836584202731578) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941383) (lf 1103509463463952426) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 3424613) (lf 8560036937906308562980) (lf 1695883)) (node (lf 24741897609229) (lf 1144040757645852683) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258696) (lf 8486421118188385828936) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1144045712428351662) (lf 828744803935240200) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12416376969) (lf 85770967367708) (lf 8560181059691454447664) (lf 12416376969)) (node (lf 483379) (lf 94563637493800) (lf 483379) (lf 483379)) (node (lf 5839151171) (lf 1117012562409111638) (lf 5839151171) (lf 5839151171)) (node (lf 2105581) (lf 6272568601973985820684) (lf 2105581) (lf 2105581))) (node (node (lf 8117414157133615939732) (lf 102260353220619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356244511) (lf 139646433263656) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202699612319) (lf 882782501033508876) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 8781695091172493295628) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3277089) (lf 891813891221798932) (lf 548875)) (node (lf 12819095707) (lf 918839882200645643) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866543) (lf 900814489111822380) (lf 140200551866543) (lf 140200551866543)) (node (lf 1153045214430691488) (lf 134704671146006) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 221195) (lf 3195211) (lf 8191147086930162090010) (lf 221195)) (node (lf 11544076450) (lf 123154362794070) (lf 11544076450) (lf 11544076450)) (node (lf 1630279) (lf 9150566947541339553850) (lf 1630279) (lf 1630279)) (node (lf 7047258153) (lf 14497022075) (lf 7047258153) (lf 7047258153))) (node (node (lf 10805715085) (lf 3252619) (lf 8560289139485441769508) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 8043618171436002656284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849541) (lf 9371927884122838220872) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007219) (lf 6494001586253917896712) (lf 2007219) (lf 2007219))) (node (node (lf 50031738740763) (lf 9060384808) (lf 1071965575314260038) (lf 50031738740763)) (node (lf 12819259559) (lf 1008911876090232872) (lf 12819259559) (lf 12819259559)) (node (lf 136354476007624) (lf 9150621011627589025888) (lf 136354476007624) (lf 136354476007624)) (node (lf 140203773386943) (lf 7305631306099873546252) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597579) (lf 3195179) (lf 7010483406417541988374) (lf 1597579)) (node (lf 10625756967207516209168) (lf 1116998268757737483) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 141300197744817) (lf 94564711579692) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134550210374361710628) (lf 134704671227936) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112711552868493) (lf 3473749) (lf 6125057710773940551712) (lf 112711552868493)) (node (lf 26940786663461) (lf 1035947767908483083) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035941177416278150) (lf 9371846814931498893376) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040960203) (lf 118760544362566) (lf 16040960203) (lf 16040960203))) (node (node (lf 10403111059) (lf 3539325) (lf 8191246172719034187814) (lf 10403111059)) (node (lf 12819243183) (lf 900805694092541980) (lf 12819243183) (lf 12819243183)) (node (lf 909391) (lf 112156897624140) (lf 909391) (lf 909391)) (node (lf 17114800375) (lf 8191210127429340741640) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043492070650799079562) (lf 136348502523944) (lf 8781695121958818873412) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 112156897542184) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 1103469878763061256) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227907) (lf 8781415867995595816972) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3473717) (lf 1044936278686892054) (lf 9463472261)) (node (lf 123708011454609) (lf 109957874253835) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 8043645209526441345082) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 134702523793446) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385035) (lf 3318163) (lf 972881983854592032) (lf 385035)) (node (lf 10994520702000933650442) (lf 126450683117579) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 110514274869385) (lf 981890278594658368) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735143) (lf 5682227753418909384712) (lf 8523735143) (lf 8523735143))) (node (node (lf 1252017190627065862) (lf 85770966990876) (lf 891813893100847152) (lf 1252017190627065862)) (node (lf 4362477609) (lf 1008892085149630492) (lf 4362477609) (lf 4362477609)) (node (lf 6510190665) (lf 1144034160575987796) (lf 6510190665) (lf 6510190665)) (node (lf 141303956054201) (lf 6124985642184786214924) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121506840682651) (lf 1116987273641295883) (lf 121506840682651) (lf 121506840682651)) (node (lf 855787295844221082) (lf 139646433148968) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 1103503963624030216) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178765) (lf 972886380558991372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122439) (lf 3440961) (lf 7010483408616565243930) (lf 1122439)) (node (lf 15235080355) (lf 5772050443) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 8486421110491804434490) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394310) (lf 1103489672657010736) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433759) (lf 3359079) (lf 7305703376888051138596) (lf 1433759)) (node (lf 1351106279510458380) (lf 837755296490520604) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12175202411205714526218) (lf 981894675970031688) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 860209) (lf 5903651732698609958920) (lf 860209) (lf 860209))) (node (node (lf 14563942549) (lf 1008892084880637963) (lf 1071975470382039088) (lf 14563942549)) (node (lf 1466531) (lf 94564711235624) (lf 1466531) (lf 1466531)) (node (lf 119860928987282) (lf 126450683117654) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007261) (lf 8559964867118130970636) (lf 2007261) (lf 2007261))) (node (node (lf 1302559) (lf 1008908580172857402) (lf 1302559) (lf 1302559)) (node (lf 11732417495893935505438) (lf 7527109346167288709164) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9371954918371161129118) (lf 1103503963892465676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293463) (lf 7010456383720266088468) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 105562176667712) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751483038) (lf 900814490185564204) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6778806307) (lf 134702523695130) (lf 6778806307) (lf 6778806307))) (node (node (lf 1269899) (lf 3440973) (lf 999900282681540634) (lf 1269899)) (node (lf 11544076420) (lf 6711590923) (lf 11544076420) (lf 11544076420)) (node (lf 98530627489893313900199942) (lf 9150593969139103825978) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032777) (lf 127555697860712) (lf 8121032777) (lf 8121032777))) (node (node (lf 11879587985) (lf 3449251) (lf 8560081975002093977638) (lf 11879587985)) (node (lf 3288719403) (lf 9150422815860589019164) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 9371954905720602493000) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 8560036922513145774088) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 119855827861544) (lf 127557845844072) (lf 85232590957989897477251082)) (node (lf 16577454247) (lf 918844280247222312) (lf 16577454247) (lf 16577454247)) (node (lf 12765696389844703002698) (lf 1144040757645852772) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1153061708313116862) (lf 8560027917512914272268) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 828752501456273430) (lf 7158066364012550996100)) (node (lf 12953329823) (lf 918844284475113544) (lf 12953329823) (lf 12953329823)) (node (lf 106115288670369) (lf 981879283478380588) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273482311) (lf 792723702625468452) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 112711552966797) (lf 3408215) (lf 8191102054232423186464) (lf 112711552966797)) (node (lf 57727649128487) (lf 1144034161180262490) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259987013) (lf 9371864829330008408128) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040878251) (lf 1103503968053215306) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161240211) (lf 3441023) (lf 8560289140584953397286) (lf 14161240211)) (node (lf 16040452267) (lf 918820092602056732) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 9150593979034708475980) (lf 6375989319) (lf 6375989319)) (node (lf 2089207) (lf 7453376393276635529224) (lf 2089207) (lf 2089207))) (node (node (lf 1286173) (lf 139646432772107) (lf 8560289158177139441734) (lf 1286173)) (node (lf 11585104751532957909034) (lf 5772050472) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 1103475376321282056) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326211) (lf 8191147079233580695564) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 972886381230080022) (lf 10000375941)) (node (lf 2885984291) (lf 1144024265575612488) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 900822185693216826) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 1103492970520854566) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723245044590002182) (lf 3440993) (lf 8560181050895361425440) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 136348770959460) (lf 11611234467) (lf 11611234467)) (node (lf 128107668906181) (lf 9150593972437638709312) (lf 128107668906181) (lf 128107668906181)) (node (lf 13503584176538181550126) (lf 8559919828922833928200) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1237139) (lf 837755301658050588) (lf 1044936280431722544) (lf 1237139)) (node (lf 106114751766673) (lf 1116978477548732444) (lf 106114751766673) (lf 106114751766673)) (node (lf 794697) (lf 1144037459110920276) (lf 794697) (lf 794697)) (node (lf 9445854497302812229816) (lf 7010429357724455305228) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506572230797) (lf 900822189115768890) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559227) (lf 1117012562409111592) (lf 12953559227) (lf 12953559227)) (node (lf 69825364418591) (lf 666609718919331852) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326221) (lf 972888579582279692) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3547567) (lf 6272640667264605274138) (lf 1122313)) (node (lf 1351717) (lf 123151745449995) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 1008908577555513402) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870068535266164902) (lf 1103492971191943216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 3244399) (lf 882806693040783396) (lf 1187857)) (node (lf 103915728511147) (lf 1008892084880736284) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 1117002666804412488) (lf 13893214411) (lf 13893214411)) (node (lf 974931) (lf 6051252706886319079432) (lf 974931) (lf 974931))) (node (node (lf 12416458889) (lf 1116978478555529244) (lf 909831590682116158) (lf 12416458889)) (node (lf 20669939748) (lf 900822184887795752) (lf 20669939748) (lf 20669939748)) (node (lf 186922681532436) (lf 1144040757645852758) (lf 186922681532436) (lf 186922681532436)) (node (lf 1810621) (lf 6272586616372495335436) (lf 1810621) (lf 1810621))) (node (node (lf 6375612447) (lf 102261292744715) (lf 6375612447) (lf 6375612447)) (node (lf 12953575611) (lf 837764095402262572) (lf 12953575611) (lf 12953575611)) (node (lf 6510338081) (lf 1103473178103300116) (lf 6510338081) (lf 6510338081)) (node (lf 3244315) (lf 972865490374623252) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 8191102047635353419796) (lf 155653)) (node (lf 6375596055) (lf 1116994971498381370) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 864785692227010604) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490593) (lf 1103486372243030036) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9740205152082650513412) (lf 3211591) (lf 828755800259641370) (lf 9740205152082650513412)) (node (lf 55528357437477) (lf 136348502523988) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342661) (lf 102261292974138) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273498665) (lf 1103512762401538096) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214731785) (lf 3441009) (lf 1044936279626416164) (lf 2214731785)) (node (lf 103915728511117) (lf 7379472334386467536924) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 1035937872303800392) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 8191075019440519381000) (lf 811091) (lf 811091))) (node (node (lf 972865490509791368) (lf 94560953106443) (lf 999906881764573252) (lf 972865490509791368)) (node (lf 12416606375) (lf 102261292744744) (lf 12416606375) (lf 12416606375)) (node (lf 12618104422856248672326) (lf 1117012562409193562) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14093884496544902529086) (lf 8191048000041778364428) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597573) (lf 3309863) (lf 1044953870738718740) (lf 1597573)) (node (lf 53330676293661) (lf 1008911878707740736) (lf 53330676293661) (lf 53330676293661)) (node (lf 1441187619047604256) (lf 918828888695078956) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 1103472079396962336) (lf 15504007331) (lf 15504007331))) (node (node (lf 80999653353768227677749252) (lf 3211601) (lf 7305793443383040573466) (lf 80999653353768227677749252)) (node (lf 10847144904496058220550) (lf 139647037456470) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 113812943986883) (lf 9372062984415078187066) (lf 113812943986883) (lf 113812943986883)) (node (lf 136355080093896) (lf 1103490773510832196) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3422724115) (lf 3219847) (lf 118759605190694) (lf 3422724115)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 1062970472097464460) (lf 9371981927318366765128) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 882806691161735176) (lf 2023543) (lf 2023543))) (node (node (lf 102814874558611) (lf 9060515880) (lf 999917877283504190) (lf 102814874558611)) (node (lf 1107989974287270038) (lf 109957874253864) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610379350171) (lf 134701181263908) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249018081) (lf 6494019602851450667020) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 972874286601994262) (lf 4630585349)) (node (lf 15100813469) (lf 981894675969933319) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933595545760) (lf 1116987273641754668) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 56631493189671) (lf 1103490771363348516) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7527046286980775231620) (lf 3440987) (lf 8781442900588476366880) (lf 7527046286980775231620)) (node (lf 57727649128457) (lf 1035951068658057312) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047028805) (lf 1035933474257272896) (lf 7047028805) (lf 7047028805)) (node (lf 130857723052202) (lf 134705745428584) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5704491029) (lf 9060024331) (lf 8560081977201117233194) (lf 5704491029)) (node (lf 26941189365801) (lf 981870486714236956) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714443) (lf 9372062994310682837068) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 1044953869933412360) (lf 25233924214) (lf 25233924214))) (node (node (lf 1279039888305635348) (lf 94563771711499) (lf 8781695136252470034526) (lf 1279039888305635348)) (node (lf 105016045559963) (lf 136347495596072) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101304989) (lf 1103486371437723656) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 909828289194442764) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3162431) (lf 1044953870872936470) (lf 13221798021)) (node (lf 3422904355) (lf 1008918473160097803) (lf 3422904355) (lf 3422904355)) (node (lf 15235375299) (lf 8486403096093294919738) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 1103478677137915946) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 3342691) (lf 6494001601647080685604) (lf 1695889)) (node (lf 1417261) (lf 1117019159478976523) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 918844280918343752) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114718383) (lf 7305577260705321746440) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805764233) (lf 900805696709787676) (lf 8560172052492199690288) (lf 10805764233)) (node (lf 105564995960976) (lf 864785690750451752) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839167571) (lf 1144050653250650196) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 8191020978444014092300) (lf 1007675) (lf 1007675))) (node (node (lf 121506572181645) (lf 102263641767994) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 1144037459110920232) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862863) (lf 1103475376589717516) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293455) (lf 1044953870201847820) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548871) (lf 3178785) (lf 8560081965106489327636) (lf 548871)) (node (lf 12819112095) (lf 900825483422728203) (lf 12819112095) (lf 12819112095)) (node (lf 12819325103) (lf 9150449846254446313516) (lf 12819325103) (lf 12819325103)) (node (lf 9445746397716005191840) (lf 1103478675795738646) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 900799099506311300) (lf 3342663) (lf 828759098794573850) (lf 900799099506311300)) (node (lf 6778298373) (lf 139646433132555) (lf 6778298373) (lf 6778298373)) (node (lf 109964384813188) (lf 8265123232001670463546) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500754985) (lf 134703463465030) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 270353) (lf 3391859) (lf 8560199067492894195748) (lf 270353)) (node (lf 6936768500368374268044) (lf 9150359765465805717532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996941) (lf 981894676641169480) (lf 5167996941) (lf 5167996941)) (node (lf 2023669) (lf 828752500516749320) (lf 2023669) (lf 2023669))) (node (node (lf 972878685320413320) (lf 105562176487464) (lf 118760544862278) (lf 972878685320413320)) (node (lf 12416508055) (lf 105558753935400) (lf 12416508055) (lf 12416508055)) (node (lf 15101272265) (lf 1035951066443448416) (lf 15101272265) (lf 15101272265)) (node (lf 140204310388959) (lf 6493974566855176880140) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1597575) (lf 3457321) (lf 7305604289999667413014) (lf 1597575)) (node (lf 10625756967207516225564) (lf 1035933476472012864) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691389105) (lf 1008900880974118956) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 101165808181280) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112709673787525) (lf 3375445) (lf 8560199061995336056858) (lf 112709673787525)) (node (lf 15503515811) (lf 1008926172627337306) (lf 15503515811) (lf 15503515811)) (node (lf 927851487757353094) (lf 8043681241621995257920) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136355080093896) (lf 1103509465208782916) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10403094675) (lf 3441021) (lf 8191210143922015158310) (lf 10403094675)) (node (lf 7449600047) (lf 900805693153017884) (lf 7449600047) (lf 7449600047)) (node (lf 647243) (lf 1035940071327039564) (lf 647243) (lf 647243)) (node (lf 8523800679) (lf 999900281473581064) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073901723) (lf 126450682626059) (lf 8560199085085080240196) (lf 120409073901723)) (node (lf 1581241) (lf 112155823800360) (lf 1581241) (lf 1581241)) (node (lf 122610245066907) (lf 16443441275) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 891813891356016662) (lf 2483200005)) (node (lf 12953329809) (lf 1008916276754251848) (lf 12953329809) (lf 12953329809)) (node (lf 4765294659) (lf 7379562422871689527354) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 1044925281758674980) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647185) (lf 3162463) (lf 118759605141536) (lf 647185)) (node (lf 1400875) (lf 1117015860944044043) (lf 1400875) (lf 1400875)) (node (lf 12101532526851584983048) (lf 105559827857472) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1941677) (lf 1103509466953613406) (lf 1941677) (lf 1941677))) (node (node (lf 10537312389) (lf 126452897726475) (lf 1044936280029069354) (lf 10537312389)) (node (lf 35737416605737) (lf 8265123215508996046876) (lf 35737416605737) (lf 35737416605737)) (node (lf 647245) (lf 119853479051348) (lf 647245) (lf 647245)) (node (lf 136905775456473) (lf 5682263784414951669772) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88521223397525) (lf 94564711235591) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 6711590952) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 1103492968507588616) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 7453340366678639755276) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3350935) (lf 6125039693076896153626) (lf 188423)) (node (lf 15235063971) (lf 1117004865827602443) (lf 15235063971) (lf 15235063971)) (node (lf 46734412128323) (lf 8043699252721969889338) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805726941351) (lf 134702523875376) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 3457381) (lf 828755800930730020) (lf 1302663)) (node (lf 26941055082509) (lf 1144050653854679160) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 909417) (lf 7305586267904576503816) (lf 909417) (lf 909417))) (node (node (lf 14563860617) (lf 85767678558219) (lf 8781541988576371720240) (lf 14563860617)) (node (lf 417827) (lf 94563771711528) (lf 417827) (lf 417827)) (node (lf 5839151123) (lf 123152013983830) (lf 5839151123) (lf 5839151123)) (node (lf 2105565) (lf 7010438364923710062604) (lf 2105565) (lf 2105565))) (node (node (lf 8117414157133615939724) (lf 981886982408585274) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823350956091) (lf 1117019159478976552) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621479630) (lf 1103490769752735756) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211543) (lf 8559964871516177481748) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3326241) (lf 999900282278887444) (lf 286739)) (node (lf 14966579355) (lf 105558753935367) (lf 14966579355) (lf 14966579355)) (node (lf 140200551866527) (lf 900814489246040108) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 1103509462121775126) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3244363) (lf 882806692369694746) (lf 352267)) (node (lf 94569074278532) (lf 123151745466379) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630687899719) (lf 9371927876426256826426) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 134705074077790) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456909) (lf 3375481) (lf 828755801064947750) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 8264979100320919928860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1008916274405441608) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 828753600028393480) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 5637472267) (lf 118760813297738) (lf 50031738707987)) (node (lf 12819259543) (lf 105559827677224) (lf 12819259543) (lf 12819259543)) (node (lf 1794139) (lf 9371981940512506298464) (lf 1794139) (lf 1794139)) (node (lf 1153061708850118878) (lf 7453205258689818394636) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1335443) (lf 3244331) (lf 972865490508840982) (lf 1335443)) (node (lf 10805829789) (lf 1144019867529101376) (lf 10805829789) (lf 10805829789)) (node (lf 141300197744801) (lf 1035922479141011500) (lf 141300197744801) (lf 141300197744801)) (node (lf 1603336999258325028) (lf 1103509462792863776) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293049477) (lf 3490133) (lf 828752502127362080) (lf 95118293049477)) (node (lf 22542605918217) (lf 1117012563415990362) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035941177349128326) (lf 918839883811356736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960171) (lf 1103503967784779846) (lf 16040960171) (lf 16040960171))) (node (node (lf 12013723795) (lf 3359103) (lf 8560181054193896308774) (lf 12013723795)) (node (lf 16040468655) (lf 8486403079600620503068) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 981896875664425036) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7305793433487435923464) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539944263818) (lf 136347495235595) (lf 999917877820375110) (lf 8043618172539944263818)) (node (lf 1531963) (lf 1035940071326973992) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 720650715424620552) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260675) (lf 828759097855049740) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 8191210135125922136086) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 109960491728968) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13356277955) (lf 8265006138411358617658) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643271) (lf 101166210834470) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385055) (lf 3342687) (lf 7305793446681575456800) (lf 385055)) (node (lf 102816082665643) (lf 136347495727111) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906183) (lf 8486484164185122619456) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927727) (lf 5903588682303826657288) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777031044682629126) (lf 85764591550475) (lf 909828291610361904) (lf 10256777031044682629126)) (node (lf 3288670225) (lf 9150593952646429409308) (lf 3288670225) (lf 3288670225)) (node (lf 630857) (lf 123152013983828) (lf 630857) (lf 630857)) (node (lf 136904835801273) (lf 6272559594774731063308) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86322065875085) (lf 1144008871808172043) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844155546) (lf 1008926169741606952) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364451415) (lf 1103509461182251016) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 8191246158425383026700) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3473729) (lf 7305631313796454940698) (lf 1237127)) (node (lf 12013887651) (lf 119852807913483) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 9150503897146556252218) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 882802292242808880) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695903) (lf 3408231) (lf 972874287541518372) (lf 1695903)) (node (lf 1351104630041640972) (lf 900805692213231644) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12175256455500821782538) (lf 1008916274136907848) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 202317522337840) (lf 6272586614173472079880) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 12416360585) (lf 85768618082315) (lf 8781695110963702595632) (lf 12416360585)) (node (lf 1466515) (lf 1035922479140667432) (lf 1466515) (lf 1466515)) (node (lf 186922681647172) (lf 136347495727190) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007229) (lf 8781325796003048243212) (lf 2007229) (lf 2007229))) (node (node (lf 2214846491) (lf 1008908577555300363) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719620923932718) (lf 837764094328520748) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1144037465621381278) (lf 1103509461450686476) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326231) (lf 6051252713483388846100) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 8191237155624174780436) (lf 1106053)) (node (lf 1318945) (lf 105558888153099) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 8486403088396713525292) (lf 1581121) (lf 1581121)) (node (lf 6913024035) (lf 1103490770692259866) (lf 6913024035) (lf 6913024035))) (node (node (lf 1400971) (lf 3457357) (lf 1044936278955327514) (lf 1400971)) (node (lf 1368103) (lf 126452897726550) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9371954898024021098554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032745) (lf 134706147819630) (lf 8121032745) (lf 8121032745))) (node (node (lf 792721505079361672) (lf 3473785) (lf 855785095410728998) (lf 792721505079361672)) (node (lf 3288719399) (lf 9371783744745506291740) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 1035937872303915080) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 828759097586614280) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 119856096297000) (lf 130856380727406) (lf 85232590957989897410068490)) (node (lf 16577454231) (lf 109956800512040) (lf 16577454231) (lf 16577454231)) (node (lf 12765696389844703002650) (lf 1144050653250650212) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1148553160883421374) (lf 6272640659568023879692) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1089541) (lf 3391789) (lf 8560027923010472411158) (lf 1089541)) (node (lf 15100813471) (lf 109960223162440) (lf 15100813471) (lf 15100813471)) (node (lf 141300197695665) (lf 9150566939844758159404) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616135) (lf 134702523777060) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 6346382602072256233604) (lf 3424599) (lf 8560036935707285307424) (lf 6346382602072256233604)) (node (lf 57727112241161) (lf 1144034160575987723) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 105558888316992) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040681643) (lf 1103509465611436106) (lf 16040681643) (lf 16040681643))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 8781650069469870669862) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 9150503880653881835548) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 9371954907919625748556) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 972886380290555912) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 837764092583575563) (lf 8781650087062056714310) (lf 18143888236565)) (node (lf 11585104751532957909018) (lf 119852807913512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305051) (lf 1103478674856214536) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 8560081960708442816524) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 8191246163922941165590) (lf 11074117765)) (node (lf 6644080675) (lf 1144024265844047944) (lf 6644080675) (lf 6644080675)) (node (lf 13624729795) (lf 900822185827434554) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 134704671277094) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187979) (lf 3490145) (lf 999917875270238240) (lf 1187979)) (node (lf 12550774955) (lf 139646433263623) (lf 12550774955) (lf 12550774955)) (node (lf 119310502109321) (lf 1116998268758032448) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718439) (lf 5682263782215928414216) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302679) (lf 837755296490422283) (lf 1071957878195994672) (lf 1302679)) (node (lf 864788446912544912) (lf 1144000075715608604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 598033) (lf 126450683117652) (lf 598033) (lf 598033)) (node (lf 9187586568371679461560) (lf 7231790286609372577804) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88521223348365) (lf 900822184887795723) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107373) (lf 1144034160575987752) (lf 12685107373) (lf 12685107373)) (node (lf 105784551419033653416149022) (lf 1103466580496564236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 8191264172823892541452) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926016521) (lf 3178821) (lf 828753601236353050) (lf 40134926016521)) (node (lf 2751766563) (lf 123154631229524) (lf 2751766563) (lf 2751766563)) (node (lf 55531042021381) (lf 102261292957754) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870067985174806694) (lf 134704671359024) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 3285391) (lf 891813892295540772) (lf 1140957193)) (node (lf 97318390292621) (lf 85768618180636) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 1144024264971288648) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 6125039683181291503624) (lf 974899) (lf 974899))) (node (node (lf 14563942537) (lf 1116978477548142603) (lf 118760007991358) (lf 14563942537)) (node (lf 20669939732) (lf 918836583665713192) (lf 20669939732) (lf 20669939732)) (node (lf 52232641470487) (lf 1144050653250650198) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153055660864929980) (lf 828747003226963980) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 2080595991) (lf 1035930177937129530) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405487) (lf 9150422824656682041388) (lf 106115691405487) (lf 106115691405487)) (node (lf 193520556818464) (lf 1103475377126588436) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277083) (lf 8191075026037589147668) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 8191120062033862934548) (lf 286725)) (node (lf 6375858207) (lf 1144016568994218042) (lf 6375858207) (lf 6375858207)) (node (lf 17114341567) (lf 8043645201829859950636) (lf 17114341567) (lf 17114341567)) (node (lf 141302345441441) (lf 134704671129620) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 9740205152083120300038) (lf 3227975) (lf 7453250302382673575962) (lf 9740205152083120300038)) (node (lf 2751766533) (lf 136347495596043) (lf 2751766533) (lf 2751766533)) (node (lf 112163609419970) (lf 1035930175722405946) (lf 112163609419970) (lf 112163609419970)) (node (lf 8121032807) (lf 1071953476592713776) (lf 8121032807) (lf 8121032807))) (node (node (lf 3288473609) (lf 3457393) (lf 1071957877390688292) (lf 3288473609)) (node (lf 130304007577741) (lf 7527046286976412385308) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 1117002666804428872) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 8560009900915381501960) (lf 811059) (lf 811059))) (node (node (lf 972878685320429716) (lf 102263641554984) (lf 1044942878038360132) (lf 972878685320429716)) (node (lf 12819308711) (lf 1116994970222805032) (lf 12819308711) (lf 12819308711)) (node (lf 12618104422856248672278) (lf 1144034160576069722) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884496544902398014) (lf 8781343810401557757964) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1138823) (lf 3326247) (lf 5903651740395191353366) (lf 1138823)) (node (lf 53330676293649) (lf 1008911876090232843) (lf 53330676293649) (lf 53330676293649)) (node (lf 1441187619047604256) (lf 9150503889449974857772) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859779) (lf 1103478676466827296) (lf 1859779) (lf 1859779))) (node (node (lf 81000833945388945089052676) (lf 3244369) (lf 8560172040397571784730) (lf 81000833945388945089052676)) (node (lf 10847144907794660253702) (lf 139646433148939) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127007083520195) (lf 7527172407557188288576) (lf 127007083520195) (lf 127007083520195)) (node (lf 16644907238) (lf 134704671522884) (lf 16644907238) (lf 16644907238))) (node (node (lf 5570207763) (lf 3375485) (lf 999900283486847014) (lf 5570207763)) (node (lf 7449468971) (lf 9371810766343270563868) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 9372062992111659581512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 891813890416492552) (lf 8523817079) (lf 8523817079))) (node (node (lf 120407060603027) (lf 6711214091) (lf 1044953873557291070) (lf 120407060603027)) (node (lf 1107986675349635222) (lf 1035937872303685672) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 121510733439131) (lf 134701583917098) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018049) (lf 828755799320117260) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 8560081966206000955414) (lf 1409392645)) (node (lf 106113677893777) (lf 981894675969933323) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595480224) (lf 1144008871808630828) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 65428391780423) (lf 134704671260708) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 139275) (lf 3473755) (lf 882806692772347936) (lf 139275)) (node (lf 10920940892388331929636) (lf 1035951066443415563) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 4899512329) (lf 1116998268757901376) (lf 4899512329) (lf 4899512329)) (node (lf 129757540335786) (lf 127557845344360) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5704425477) (lf 102263641554955) (lf 909828291207708714) (lf 5704425477)) (node (lf 35737416622121) (lf 85768618557468) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 6711590996) (lf 14966972615) (lf 14966972615)) (node (lf 25233924200) (lf 8560289124092278980616) (lf 25233924200) (lf 25233924200))) (node (node (lf 1279039888305635340) (lf 981879285827190828) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103916399648923) (lf 139646433132584) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832738461) (lf 1103489669972656136) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 118759604977676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3244351) (lf 1071975468637208598) (lf 7231862348606289805445)) (node (lf 11208532131) (lf 1008918476045942860) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 9150485882748046737466) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 909820591472197674) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 3375461) (lf 828753601907441700) (lf 1302667)) (node (lf 26941055131685) (lf 1117019160754192486) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044945627757707400) (lf 8043699260418551283784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773452495) (lf 972858892499451912) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12416458903) (lf 918820090991050763) (lf 7453376415266868084784) (lf 12416458903)) (node (lf 105564995944592) (lf 900814488306286632) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107603027) (lf 1008926169741606998) (lf 6107603027) (lf 6107603027)) (node (lf 3113082) (lf 8559955859918876213260) (lf 3113082) (lf 3113082))) (node (node (lf 6936696433977169445004) (lf 102260219002891) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564735) (lf 126450683117608) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 1103478675124649996) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326223) (lf 1071975467966119948) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155659) (lf 3211553) (lf 855785094202769428) (lf 155659)) (node (lf 14966595743) (lf 918839882200645639) (lf 14966595743) (lf 14966595743)) (node (lf 12819325087) (lf 9371810775139363586092) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 134702523662358) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1138699) (lf 3457353) (lf 7305703371390492999706) (lf 1138699)) (node (lf 88255274378863047984037892) (lf 119855827861590) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112163408068740) (lf 981886980059775034) (lf 112163408068740) (lf 112163408068740)) (node (lf 8121032805) (lf 111063023444042) (lf 8121032805) (lf 8121032805))) (node (node (lf 401425) (lf 3424627) (lf 999917875538673700) (lf 401425)) (node (lf 8707709976289488486564) (lf 7379535384781250838556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167947789) (lf 8486484168583169130568) (lf 5167947789) (lf 5167947789)) (node (lf 2007267) (lf 8191093033839028895752) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 105557411561483) (lf 999907981276201030) (lf 1269787)) (node (lf 16577405095) (lf 105558888153128) (lf 16577405095) (lf 16577405095)) (node (lf 16711950553) (lf 1117015860944076896) (lf 16711950553) (lf 16711950553)) (node (lf 140204310388927) (lf 828750301761896460) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1204363) (lf 3522857) (lf 8191048005539336503318) (lf 1204363)) (node (lf 87046201075363972919820304) (lf 1035933474257109003) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389089) (lf 1116987273641623596) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603338648727339076) (lf 1103486373048336416) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 95118293082253) (lf 3391829) (lf 8781559990880253329434) (lf 95118293082253)) (node (lf 15503581351) (lf 119853479051275) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 8265042170506912530496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16644907208) (lf 1103512763743715396) (lf 16644907208) (lf 16644907208))) (node (node (lf 12013707411) (lf 3473789) (lf 7305793449980110340134) (lf 12013707411)) (node (lf 11879702699) (lf 8043681221830785957916) (lf 11879702699) (lf 11879702699)) (node (lf 647239) (lf 1117004865827668044) (lf 647239) (lf 647239)) (node (lf 8523800663) (lf 1044936277747367944) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868947) (lf 126453166161960) (lf 1044953873959944260) (lf 120409073868947)) (node (lf 16711688377) (lf 981896874993221672) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 134705744666728) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 8191120057635816423436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 118759605059606) (lf 4630683653)) (node (lf 15100813457) (lf 1008916274136809483) (lf 15100813457) (lf 15100813457)) (node (lf 5033730115) (lf 7527136375461634375738) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 1103512761596231716) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 90119) (lf 3244383) (lf 999900283084193824) (lf 90119)) (node (lf 90067113590792198824411146) (lf 1144037459715145824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 1035933474257289280) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906480301) (lf 1103512766159634536) (lf 15906480301) (lf 15906480301))) (node (node (lf 85771907383428) (lf 136348502523915) (lf 8560172049193664806954) (lf 85771907383428)) (node (lf 3288703017) (lf 981870487385358364) (lf 3288703017) (lf 3288703017)) (node (lf 647241) (lf 1035947767908483156) (lf 647241) (lf 647241)) (node (lf 141303956185305) (lf 5903624713299868942348) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521223397517) (lf 94564711235595) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 126450683002920) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 134704671031304) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 8191210129628363997196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3375425) (lf 6272613645666841002010) (lf 319495)) (node (lf 11476983971) (lf 1144026463994478603) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 8265060181606887161914) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 101166881923120) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 3506533) (lf 8560054952304818077732) (lf 1433735)) (node (lf 11068262641749675245580) (lf 1144050653250650123) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 50033081294923) (lf 9371864833728054919240) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449944113) (lf 972859992011096072) (lf 7449944113) (lf 7449944113))) (node (node (lf 14564139159) (lf 981870486713761803) (lf 999917876343980080) (lf 14564139159)) (node (lf 417811) (lf 981879282806915112) (lf 417811) (lf 417811)) (node (lf 14698569923) (lf 1035951066443415638) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 7453160222693544607756) (lf 2105533) (lf 2105533))) (node (node (lf 8117414155484147122316) (lf 981886979388424203) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823350956079) (lf 1144050653250650152) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008928926708908190) (lf 909804098797781004) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 6051225691885624573972) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 1044936278552674324) (lf 548883)) (node (lf 12819095703) (lf 105562176651328) (lf 12819095703) (lf 12819095703)) (node (lf 17114325167) (lf 8043681230626878980140) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 1103475377529241626) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3342667) (lf 891813891624452122) (lf 614411)) (node (lf 11074289796) (lf 6711590919) (lf 11074289796) (lf 11074289796)) (node (lf 56630687883331) (lf 1008908577824047162) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738601) (lf 122058139721822) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715081) (lf 3408249) (lf 828759099599880230) (lf 10805715081)) (node (lf 8707709976289488437388) (lf 837755299309240348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 8486511190180933402696) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 972868788104249352) (lf 2023635) (lf 2023635))) (node (node (lf 85231410240267290920763402) (lf 9060401192) (lf 1044946176573243466) (lf 85231410240267290920763402)) (node (lf 12013854871) (lf 1116998268757737512) (lf 12013854871) (lf 12013854871)) (node (lf 52232909905995) (lf 9372063005305799114848) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153061708850118846) (lf 8781370831999322030092) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1597587) (lf 3260715) (lf 8191075027137100775446) (lf 1597587)) (node (lf 106113677910173) (lf 1144019866924613643) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171377) (lf 1116987273641639980) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603338648727093284) (lf 1103473179177041956) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 112710479093893) (lf 3539285) (lf 8560027928508030550048) (lf 112710479093893)) (node (lf 57727112241189) (lf 1117012562409111563) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 8486421113790339317824) (lf 1646665) (lf 1646665)) (node (lf 15906463915) (lf 1103509465343000646) (lf 15906463915) (lf 15906463915))) (node (node (lf 14161207443) (lf 3383707) (lf 999917875672891430) (lf 14161207443)) (node (lf 11745452199) (lf 9150485866255372320796) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 9150566957436944203852) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 972885280778911752) (lf 2040055) (lf 2040055))) (node (node (lf 8043618171440365453450) (lf 136348770959400) (lf 1044953874094161990) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 1117004865827602472) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 1103472077786349576) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293443) (lf 7453277316283856453644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 7305793441184017317910) (lf 11074084997)) (node (lf 1335331) (lf 1035937874518523976) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 9150449853951027707962) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 1103489671985922086) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647199) (lf 3375457) (lf 972886381901168672) (lf 647199)) (node (lf 11745468587) (lf 136348502524004) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 9150566950839874437184) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523735119) (lf 828739306377019400) (lf 8523735119) (lf 8523735119))) (node (node (lf 1252047977422446598) (lf 774704906874748956) (lf 118759605272624) (lf 1252047977422446598)) (node (lf 91880723694654925561987088) (lf 9371954881531346681884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 794701) (lf 1035951066443415636) (lf 794701) (lf 794701)) (node (lf 9445854497302812360920) (lf 6493920523659648335884) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506572230805) (lf 864793392096739386) (lf 121506572230805) (lf 121506572230805)) (node (lf 846779546229620890) (lf 119853479051304) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364451407) (lf 1103512759717183496) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 8560181039900245147660) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3506497) (lf 7453205266386399789082) (lf 1368199)) (node (lf 15235113123) (lf 123151745449991) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 9371864826031473524794) (lf 55531042054213) (lf 55531042054213)) (node (lf 8781695141208057757862) (lf 1103490772168654896) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695919) (lf 3424615) (lf 8191147092427720228900) (lf 1695919)) (node (lf 1351106279510409228) (lf 85767544438812) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12175256455500754599946) (lf 109957874352200) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007735) (lf 828747002958528520) (lf 1007735) (lf 1007735))) (node (node (lf 14563844233) (lf 1035913683047514123) (lf 882809992917844030) (lf 14563844233)) (node (lf 12550824099) (lf 1116987273641295912) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647124) (lf 139646433263702) (lf 186922681647124) (lf 186922681647124)) (node (lf 1941725) (lf 6051225687487578062860) (lf 1941725) (lf 1941725))) (node (node (lf 2214846487) (lf 1008908580441292858) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719620923834398) (lf 8043618180232095678508) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1144036915530023070) (lf 1103512759985618956) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162395) (lf 6125039689778361270292) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 972886381095862292) (lf 1138821)) (node (lf 35736342749213) (lf 981890280943468608) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356162593) (lf 9371846803936382615596) (lf 35738356162593) (lf 35738356162593)) (node (lf 13060754226330580041762) (lf 909811795379175450) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 1663115) (lf 3490125) (lf 1071957876719599642) (lf 1663115)) (node (lf 56628003282983) (lf 126450683002891) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 1116994970223149114) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047028777) (lf 134704671473726) (lf 7047028777) (lf 7047028777))) (node (node (lf 1204243) (lf 3506553) (lf 882806693175001126) (lf 1204243)) (node (lf 4228259887) (lf 7379562406379015110684) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097464516) (lf 1117002666804543560) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1728691) (lf 7305703361494888349704) (lf 1728691) (lf 1728691))) (node (node (lf 87421711769747) (lf 123154362794024) (lf 1044957171689521246) (lf 87421711769747)) (node (lf 16577257623) (lf 109956934729768) (lf 16577257623) (lf 16577257623)) (node (lf 12765696389844702937114) (lf 9372063008604333998182) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249067257) (lf 828753600296828940) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 872488965) (lf 3440941) (lf 828753600967917590) (lf 872488965)) (node (lf 123708011454623) (lf 109956800512011) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 1008900881242652716) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616103) (lf 101166076616740) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7526974222789667537028) (lf 3490135) (lf 828755800662294560) (lf 7526974222789667537028)) (node (lf 26940786647049) (lf 123152013983751) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047028807) (lf 981890277923520576) (lf 7047028807) (lf 7047028807)) (node (lf 15235375275) (lf 1103512764146368586) (lf 15235375275) (lf 15235375275))) (node (node (lf 1220629) (lf 3506559) (lf 828759099868315690) (lf 1220629)) (node (lf 16040452263) (lf 9371864809538799108124) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1117004865827799116) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 8191246156226359771144) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 864785690750451723) (lf 1044953874362597450) (lf 18143888236557)) (node (lf 11585104751532957843482) (lf 123151745450024) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853197) (lf 792708309462679560) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 8781442889593360089100) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 8560181045397803286550) (lf 13221601413)) (node (lf 2886000675) (lf 112155823800331) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 8043681238323460374586) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 1103503965637296166) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 3514795) (lf 1044953871544025120) (lf 1187975)) (node (lf 12550791339) (lf 139647037456484) (lf 12550791339) (lf 12550791339)) (node (lf 128106595131529) (lf 9150620994035402981440) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 5903624711100845686792) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546515) (lf 864776894657298443) (lf 7305766433879904206896) (lf 10671546515)) (node (lf 105564995961004) (lf 9150620974244193681436) (lf 105564995961004) (lf 105564995961004)) (node (lf 794641) (lf 136347495727188) (lf 794641) (lf 794641)) (node (lf 9445854496202495295672) (lf 7305577262904345001996) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 103914654638221) (lf 900822189384204346) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107357) (lf 123152013983784) (lf 12685107357) (lf 12685107357)) (node (lf 105785658228184424664121374) (lf 1103469879031496716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 8560199054298754662412) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740061023700435124228) (lf 3195205) (lf 7305658335394219212826) (lf 9740061023700435124228)) (node (lf 55528088969251) (lf 6711574539) (lf 55528088969251) (lf 55528088969251)) (node (lf 97926090784102505085681668) (lf 1116994970223018042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 118759067967536) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3309935) (lf 909828290805055524) (lf 2214731789)) (node (lf 130304007577771) (lf 1035913683047612444) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980291) (lf 981894675970048072) (lf 13758980291) (lf 13758980291)) (node (lf 1007715) (lf 828750301493461000) (lf 1007715) (lf 1007715))) (node (node (lf 14564139169) (lf 1116978478823964700) (lf 891820490707484740) (lf 14564139169)) (node (lf 169328146415636) (lf 102260219002920) (lf 169328146415636) (lf 169328146415636)) (node (lf 47834326425623) (lf 1008926170010091610) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 7010456379322219577356) (lf 2089087) (lf 2089087))) (node (node (lf 4228112411) (lf 1035930175722176523) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405471) (lf 7379562415175108132908) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025212121) (lf 1103478675661520916) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326235) (lf 828752501322055700) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 828759098391920660) (lf 548869)) (node (lf 10805829787) (lf 1144016568389681163) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117039) (lf 8265006130714777223212) (lf 140200686117039) (lf 140200686117039)) (node (lf 1153045214564942040) (lf 1103509461987557396) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9731907717) (lf 3260743) (lf 972870988335497242) (lf 9731907717)) (node (lf 6778331173) (lf 136348770959444) (lf 6778331173) (lf 6778331173)) (node (lf 918844288368394372) (lf 1116994970223034426) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274569) (lf 134703329247300) (lf 7047274569) (lf 7047274569))) (node (node (lf 139273) (lf 3482023) (lf 972886382169604132) (lf 139273)) (node (lf 103915460010125) (lf 774704904525938716) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1144024264971305032) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 6125057697579801018376) (lf 679987) (lf 679987))) (node (node (lf 972878684649324680) (lf 102258474024971) (lf 1071964475802632260) (lf 972878684649324680)) (node (lf 12819308695) (lf 1144016568389681192) (lf 12819308695) (lf 12819308695)) (node (lf 12618104419007622332438) (lf 9150621008329054142554) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544365527102) (lf 6051252709085342334988) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204359) (lf 3408169) (lf 6272586621870053474326) (lf 1204359)) (node (lf 10625612834976808796176) (lf 105562176782400) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 175926222913568) (lf 9371864818334892130348) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859747) (lf 792721503602212896) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017446539126980612) (lf 3260753) (lf 7453376403172240179226) (lf 81000834017446539126980612)) (node (lf 10847144907794593103878) (lf 1008926169741606919) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486189767) (lf 900825484228100160) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638249672) (lf 118760410144836) (lf 15638249672) (lf 15638249672))) (node (node (lf 1812127763) (lf 3391869) (lf 1044936279760633894) (lf 1812127763)) (node (lf 4228243495) (lf 7527172387765978988572) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097415308) (lf 112155958083660) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147495) (lf 909828288926007304) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073885339) (lf 9328951336) (lf 972886384317087812) (lf 120409073885339)) (node (lf 1107989974287171734) (lf 1117002666804314152) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 121510733373595) (lf 134703328747588) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248821441) (lf 7010528436916257636364) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483134469) (lf 3260721) (lf 8781442895090918227990) (lf 2483134469)) (node (lf 123705863938193) (lf 981894679258415176) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933327044768) (lf 9150620983040286703660) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808136231) (lf 1103503965503078436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 3490139) (lf 891813892027105312) (lf 253969)) (node (lf 89464347790445215167578120) (lf 1117015860944044039) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 57729259970569) (lf 1144019866924777536) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857051963562) (lf 134706148081774) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10182981046450943836164) (lf 105562176487435) (lf 118759605223466) (lf 10182981046450943836164)) (node (lf 3288719401) (lf 1035913683047989276) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 126450683002964) (lf 16040714439) (lf 16040714439)) (node (lf 141303956300009) (lf 8781650052977196253192) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1279038238836817932) (lf 981879282806915083) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276715) (lf 119852807929896) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 1103490769484300296) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 1044936278015803404) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3277119) (lf 8560289131788860375062) (lf 1105927)) (node (lf 11476967587) (lf 112156897542155) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 9371846811632964010042) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 1103503965905731626) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 3391845) (lf 8191102056431446442020) (lf 1433739)) (node (lf 26941055131661) (lf 1144040758250029158) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 918844281857867848) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773452463) (lf 8191020976244990836744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14563942551) (lf 85767544340491) (lf 972886382974910512) (lf 14563942551)) (node (lf 1466419) (lf 918828887084204072) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 119853479051350) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 8781316788803793485836) (lf 2105589) (lf 2105589))) (node (node (lf 8117288054694580748428) (lf 102263641784378) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356244527) (lf 136347495727144) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202699612367) (lf 134702523580428) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195157) (lf 8781650055176219508748) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3244321) (lf 882806691967041556) (lf 286731)) (node (lf 10671579287) (lf 918839886160166976) (lf 10671579287) (lf 10671579287)) (node (lf 17114325179) (lf 7527172396562072010796) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564909216) (lf 1103486372377247766) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 106507) (lf 3162443) (lf 7453277323980437848090) (lf 106507)) (node (lf 94569074278532) (lf 119852807929867) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163609419908) (lf 8486484160886587736122) (lf 112163609419908) (lf 112163609419908)) (node (lf 7047258185) (lf 16443441336) (lf 7047258185) (lf 7047258185))) (node (node (lf 9731940489) (lf 3506547) (lf 1044953871812460580) (lf 9731940489)) (node (lf 8707655931444491223180) (lf 7527109337371195686940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1495237412451287052) (lf 9150566955237920948296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 8560027915313891016712) (lf 2007251) (lf 2007251))) (node (node (lf 50031738724379) (lf 109960223064104) (lf 1044943977549987910) (lf 50031738724379)) (node (lf 16577405079) (lf 981890277923356712) (lf 16577405079) (lf 16577405079)) (node (lf 16711885001) (lf 1144037459110953056) (lf 16711885001) (lf 16711885001)) (node (lf 140204310257855) (lf 7010483400919983849484) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335435) (lf 3162411) (lf 8559982887014198624278) (lf 1335435)) (node (lf 10625756967207516225552) (lf 1116998269764829248) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691323553) (lf 1144008871808499756) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603338648727339044) (lf 1103489671583268896) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112710479126669) (lf 3424597) (lf 8781650062872800903194) (lf 112710479126669)) (node (lf 1035923583015338118) (lf 119856096378970) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035937878814244998) (lf 900825485301841984) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960227) (lf 134704671539270) (lf 16040960227) (lf 16040960227))) (node (node (lf 14161191059) (lf 3506557) (lf 972886382303821862) (lf 14161191059)) (node (lf 11879702695) (lf 8265042150715703230492) (lf 11879702695) (lf 11879702695)) (node (lf 778319) (lf 1144026463994544204) (lf 778319) (lf 778319)) (node (lf 7986798679) (lf 1071957875511640072) (lf 7986798679) (lf 7986798679))) (node (node (lf 6862900449933387776138) (lf 136347495235591) (lf 8560289157077627813956) (lf 6862900449933387776138)) (node (lf 2039993) (lf 1008918473160097832) (lf 2039993) (lf 2039993)) (node (lf 120410684874907) (lf 1103458883646619656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 8560054939110678544396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 999900282413105174) (lf 4630814725)) (node (lf 15101075617) (lf 109960223293512) (lf 15101075617) (lf 15101075617)) (node (lf 6644342851) (lf 864793388674187322) (lf 6644342851) (lf 6644342851)) (node (lf 108203214755541699262988326) (lf 1103478676869480486) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 253963) (lf 3277151) (lf 1044936279357980704) (lf 253963)) (node (lf 10994466657705893576714) (lf 1144037459110920203) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128106595147973) (lf 8265123235300205346880) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 5460866824533992112136) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 139647037456395) (lf 882806693846089776) (lf 1237015)) (node (lf 4362477613) (lf 9150566931048665137180) (lf 4362477613) (lf 4362477613)) (node (lf 794703) (lf 1117012562409111636) (lf 794703) (lf 794703)) (node (lf 141303956185273) (lf 6051198665889813790732) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914654638235) (lf 1035922479140667403) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221098) (lf 136347495612456) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690001951) (lf 118756383612936) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326217) (lf 7453376395475658784780) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3408193) (lf 828750302701420570) (lf 581639)) (node (lf 12013854883) (lf 9060401236) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 918836585276473402) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805189808295) (lf 1103486374122078256) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 3539301) (lf 828759099465662500) (lf 1695879)) (node (lf 1351106279510458404) (lf 774704900767809564) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99739700883462732043010058) (lf 109956934828104) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909361) (lf 8191029983444245594120) (lf 909361) (lf 909361))) (node (node (lf 12416458901) (lf 1008892084880637959) (lf 1044953872617766960) (lf 12416458901)) (node (lf 1532083) (lf 1008900880973791272) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 1117015860944044118) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 8191029985643268849676) (lf 2007277) (lf 2007277))) (node (node (lf 8117414157133615890572) (lf 1008908577555300359) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823350956063) (lf 7379535393577343860780) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621479582) (lf 134704671064076) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277079) (lf 6125012668180596998164) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 1071957876316946452) (lf 548899)) (node (lf 14966579351) (lf 105558753935371) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 8265042159511796252716) (lf 17114325151) (lf 17114325151)) (node (lf 6778806339) (lf 765696607303057434) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155211) (lf 3391821) (lf 909828290133966874) (lf 1155211)) (node (lf 94569074278532) (lf 9060515926) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630687948871) (lf 8486511182484352008250) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139051561) (lf 134705745166440) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11879456905) (lf 3424633) (lf 972874287675736102) (lf 11879456905)) (node (lf 1433647) (lf 8486340029205837201436) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 9150593976835685220424) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 8191102041038283653128) (lf 2023603) (lf 2023603))) (node (node (lf 85232590831888008332066826) (lf 5771689995) (lf 122060287705182) (lf 85232590831888008332066826)) (node (lf 12819161239) (lf 1144019866924613672) (lf 12819161239) (lf 12819161239)) (node (lf 52232909840411) (lf 1117019159478976612) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061708849987774) (lf 828752500785184780) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1597603) (lf 3309867) (lf 8560009908611962896406) (lf 1597603)) (node (lf 123705863954589) (lf 918844280247222283) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557105825) (lf 8265123224305089069100) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 1103478676735262756) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3359063) (lf 828753601639006240) (lf 112711552835717)) (node (lf 26940786663433) (lf 1117012563684425818) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899528773) (lf 9150503900445091135552) (lf 4899528773) (lf 4899528773)) (node (lf 16040878283) (lf 1103512763877933126) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013756563) (lf 3408255) (lf 1071975469710950438) (lf 12013756563)) (node (lf 12819226795) (lf 9371846795140289593372) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 1008918473428697164) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 8560172030501967134728) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043618172539877081226) (lf 139647037456424) (lf 1071975471858434118) (lf 8043618172539877081226)) (node (lf 32439015923739) (lf 1144026463994478632) (lf 32439015923739) (lf 32439015923739)) (node (lf 990912328639266970) (lf 1103473177297993736) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3318163) (lf 972874285930905612) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 8560172038198548529174) (lf 13221568645)) (node (lf 2617548835) (lf 1117002667811340360) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 7527172404258653405242) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 1103490771497566246) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647215) (lf 3408225) (lf 8191246169420499304480) (lf 647215)) (node (lf 102815948431523) (lf 136347495727115) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147913) (lf 8486511185782886891584) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735087) (lf 7305541231908302716936) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777031044682629126) (lf 774704900767711243) (lf 999900284157935664) (lf 10256777031044682629126)) (node (lf 106114751783085) (lf 1035913683048103964) (lf 106114751783085) (lf 106114751783085)) (node (lf 630801) (lf 1117015860944044116) (lf 630801) (lf 630801)) (node (lf 9445854497302812360888) (lf 828743704692031500) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186381) (lf 864793387331960843) (lf 103914386186381) (lf 103914386186381)) (node (lf 855786745484361882) (lf 1035947767908483112) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418639) (lf 1103463281961631756) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 8781541968785162420236) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3522881) (lf 7453223280784909303834) (lf 1630343)) (node (lf 8338730055520019054755) (lf 123154362794068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 981886979388637242) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 891809491497566256) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7600842271574581133446) (lf 3457383) (lf 8560081973902582349860) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 981870486713860124) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 1035937872303784008) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 7305604282303086018568) (lf 974947) (lf 974947))) (node (node (lf 14564139157) (lf 1116978477548142599) (lf 891817192172601406) (lf 14564139157)) (node (lf 12550824083) (lf 1144008871808172072) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 1117019159478976598) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941693) (lf 6125012663782550487052) (lf 1941693) (lf 1941693))) (node (node (lf 4228128799) (lf 102263641899066) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070832476190) (lf 8264979109117012951084) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1843297) (lf 1103472078591655956) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 7010483405318030360596) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 8191246162823429537812) (lf 1204357)) (node (lf 53330676293663) (lf 981890277923356683) (lf 53330676293663) (lf 53330676293663)) (node (lf 175926223028272) (lf 918828887621337132) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 134704671178778) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3539277) (lf 7453340374375221149722) (lf 1155085)) (node (lf 10846892702916925472774) (lf 136348502523990) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821735768226848774) (lf 1144016568390025274) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500509225) (lf 118760007491646) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1543675923) (lf 3539321) (lf 891813892429758502) (lf 1543675923)) (node (lf 7449485359) (lf 8043645193033766928412) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 1144024264971419720) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1108019663920054450) (lf 972874285662470152) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102815008792731) (lf 123151745089547) (lf 1071984267011932264) (lf 102815008792731)) (node (lf 855785096216887446) (lf 981894675969933352) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696388194831515674) (lf 134699302215688) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067233) (lf 7453232280287582666764) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 8191102048734865047574) (lf 1409359877)) (node (lf 10805813393) (lf 109956934729735) (lf 10805813393) (lf 10805813393)) (node (lf 7121298999747529801888) (lf 9150593961442522431532) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273252903) (lf 1103486373316771876) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 972874287273082912) (lf 7527046280383705464964)) (node (lf 57727649128485) (lf 123154362826848) (lf 57727649128485) (lf 57727649128485)) (node (lf 4899528713) (lf 1008911876090396736) (lf 4899528713) (lf 4899528713)) (node (lf 130857723248842) (lf 134705074339934) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1946329107) (lf 3539327) (lf 7305703380186586021930) (lf 1946329107)) (node (lf 16040583343) (lf 85768618541084) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 1144026463994675276) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161192) (lf 8560181037701221892104) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 15944730714125) (lf 918828887084204043) (lf 1044957173837004894) (lf 15944730714125)) (node (lf 11585104749883086422042) (lf 6711574568) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853149) (lf 134702523547656) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 882806691430170636) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 8560199059796312801302) (lf 11074183301)) (node (lf 3422871587) (lf 112155958018059) (lf 3422871587) (lf 3422871587)) (node (lf 15235342531) (lf 8265042167208377647162) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288167) (lf 1103509463195516966) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1302673) (lf 3539297) (lf 1071975469308297248) (lf 1302673)) (node (lf 12550758563) (lf 139646433263627) (lf 12550758563) (lf 12550758563)) (node (lf 128107668906121) (lf 9372062987713613070400) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911023) (lf 828743704423596040) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805764245) (lf 900805696441352220) (lf 7305793455477668479024) (lf 10805764245)) (node (lf 97318457409680) (lf 9372062967922403770396) (lf 97318457409680) (lf 97318457409680)) (node (lf 12396644405983100600336) (lf 139646433263700) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1040507) (lf 7453151215494289850380) (lf 1040507) (lf 1040507))) (node (node (lf 121506840682637) (lf 918836583665713159) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559213) (lf 1035951066443415592) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862875) (lf 1103472078054785036) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 8781559983183671934988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205138888510980100) (lf 3227973) (lf 7453232287984164061210) (lf 9740205138888510980100)) (node (lf 6778298403) (lf 126452897726548) (lf 6778298403) (lf 6778298403)) (node (lf 97926681079912863791333380) (lf 1144016568389894202) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274597) (lf 1103509463866605616) (lf 7047274597) (lf 7047274597))) (node (node (lf 3288473613) (lf 3375473) (lf 118759605174308) (lf 3288473613)) (node (lf 95119232770189) (lf 1116978477548240924) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 1008916274136924232) (lf 14698520779) (lf 14698520779)) (node (lf 1007699) (lf 7305631303900850290696) (lf 1007699) (lf 1007699))) (node (node (lf 14564139145) (lf 1144000076319801372) (lf 909834889216999492) (lf 14564139145)) (node (lf 20669825044) (lf 981886979388424232) (lf 20669825044) (lf 20669825044)) (node (lf 52232641372183) (lf 8486511200076538052698) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 7305604284502109274124) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596059) (lf 1116994971229945914) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117051) (lf 7527136367765052981292) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345490649) (lf 134702523645972) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375389) (lf 8560027921910960783380) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p38470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x221403f800709314d8e089936180ea0cbc07b535f898a157a979c1fd01224bca9aec0e301ea0d7a9adc41d16394d6601e80a6a5834b0406c535781c60d8a9a9c52b00d211449a9535580d24d4e25f849aa6a303643ef87c901010a4e132830105251f963f280d8a69f01a40a9534d81be03c41af534b8f922292433c0d90fc223ec43383f6a6931f6c06c5347876a0fda9a2c2990541242e494890b0e114d0e1f283a8a683114c243533f80d20acc020807ca67b040c15b831b10454cee0348043098e01fa99cc1f101be03c43bf83f5254f106c1b1482380d24b244688823053e004c00292a6a59301a43e687f125914b0696082a4a66f23ec43352a981b24aa411752af8032036495787ae906f234441b487f922221fa99ac2670621222e435888aa66710ac1b1481b90360362998c05b265f0bfc996c267051d1f763ee80d8a5630ed406c92b103294cae9838426a653044c1ad5327a5ce089a977c05f25dd4c9603480fb014601fc991c7c90fa94c862b385c90b354c7e2e48d8ea63b084498dc33108314c460789310859b024c166531987d6107a98bc93710b324a442c531580d2040c0fa822702a24c4e3f6880ea623037c1b1530f82264c12986c11906c51f66454886b0fb14c2e1978362a5b7025c089830125b54c261278610a60f245c438530586020d7a3a0c74126071d9448a8929124d4c06428882b920e20aa3e0c7c111654bfe92185faa5fb1c943a052fb926e230649488c0a5f30d4420f49179232245a3f1c7e301b149b645e88dd127922b649488aca4730da41bd482f905e48e41aa4857a4da215a3c2c72d0b9a1e1297bc36906f14bd634091e2926724d4499927ea5e7049c0ab52f18a9217c23ddc10f0f754bbe132828ea5db0b3c418c0d9255e20c2975c921105d4ba612e8647054d207e488881ea5cf203c3e4c9110f914b8603682b725c14b0e035815082af01ac06c92c302ad4b9649a8856a5c70de493e8740a5c300fc03e47d392461f4a8f3c7090eca479c48452df8f861e1296ed1d111c94a8638492a111c94b6e02d80baa5b3207496bc92310614b06960881ea59f01b496752bd83e606f406c80a510371f6c49087d08f77025c02880ba8f6f222c06c87bb0fc91eb640d88230f5a1edc3e2888925794b563ef80d8a57b4af404052d381b2126c3ef92d192222212967c25d05414b36228857f09414b2e09392c4a59301f40018150a58f4b0c06c52c5a57e03623f6c9110fd94b0e3f692c192221f7a95fc7e1245a0542424c7b710914af6003849a8fd324843f452bb80d6010408192b980fa4a5606c92950f891fee47d87faa56f220440552a3a546206a95ac1fb02a14ace490881a8fef248c3fb488192422202958c7f7255f248c3ee52ad885e1062955c80b04514aa694a880a836702640d947ef8fde23ec41052a782a201f4952c7e9254724843e247e792461f9a950c93512114a7e3db8822a53b042c113529b86624a66089835e8533208c06c87b70fc50a461488021053106de04c81b6a52f097414f41b7826206da422c35501b2211494ac9210fb54a4e49d89058de61efe3df8904a3ab1c948ea5291a3a61cfa947c07708a612ba946c7830f8724cc3e18925924a1d92945c11706bd4a2604c81b6a50f03cc20c5261a4c2215a942c26f04e21c7a924c3e10b8a49223e0c7c112394a0e0578526a503063c0e1527f8e4a498a93ec915109b24a442647bd922e1ef4438841ea4f70d0420f52798ac615d293bc219083249d607a85f2a4e71cd4938c7210f4a0eb43ac526f84d600e2936c7c310d949ae2fd856311b249a645785748527016c149526786a247da932c8ad1252235a931c75f0f09213e42784210f7a21c2930c9351095497e1bd92218eca4884427490d921a1c2292ec803115f246445748bf917e24d43ff525b8e621e5292cc8c711ba217a92bc8ab24ab24d445f52538e12230c48c890ca4a3160c45588b7926a22da927c803249b2464427524b8b8a02bc12381eaa493091405781eaa3df1c348f75247866e0b82922c6c90b7a13fc28e5243922e246446c52418f3a1d5a91fc5630ae548f61ff83d08bdf116c2f7523b897a3cea91cc921108948de1ed83d4a46b037c07185ec90c7248443152338f4248c61ef877a895701dc255522f910e48b647d87eea45712b4914c6530cba1c7a913c0e901de00e2912c63524471d944749221923224aa135c26904d61c7a90fc0770a7e12aa90ec7310bd5486e2a480f6a43304bc2b852178b82148a90ac20d0bd91d763d2875ca4271ccc3ad5211806a0532465c9211195483e2e08526a41b1c843988758a4170d8c904c0f104a5481e35686a70e661c7a902c071022e022a901c07109ba022a900c11906c147fe08c91fd88720d8a8fdc55f1102248445051f986661ba22f7c09d0a7e14122f5c5ef01e617aa8fbc765083e249c494886ea3eb1b3438791f38b8a0f8c3bd51f18e1e47be1f091ed8b8a1dea8f5c59923d31d9445f91e7926a24928f2c26d05c1478e3a0862f23c32454473c92911cd477e17791dd8eca20fc483892ca3b702d43b6876b0ed2091c293806103dd4766097813903d1475e392875f0cee19ec33e86cf23ab1d043c191d39226474649a8932a39f1ca43a151cd827206c28e5c6fb06f147263b085c90ace16628e3c34f05dd47162a985591a71) (ReplayFast.packedGroup 6 0xcc41af542181464f741145203822e015c901541f84024b0aa0ec10100921434053541b835e06cc09c85b0a833015426f808aa82f010404053918c4e4e42a0ac5930bd9198e33186690e3d504e181877a88bf117c22e871ea563024c19192b09063024c19183b5106110f695182a0886f10f421b877aa8230cc408c842f06b5503e2b28598a81b095c9d1933ea81704649f95409899e12b2a03c52f111d5016039821501ed10d621a877aa80700f4262850d00fe500699180a4a7ff1b2436253fd8dc21e4a9fdc41907ba4fba9fcc33306bd4fde26f8184a6f301cc9bc53f5864a4b529f9c42f06c54fc61da83230fea4bac9f8801305a14fc61da81fd03294fbe1b783d4a7db10ac198836287fb0ff407b53eb8432486a40bc259059e205c14653e98dd24f9e30f86c4a7cb112c24c53e38d960c4a9f0c063090d4f7e11480a527bb1f4c40653dba5e6122a9e6c54927994f661cd83930e3d4f5e2a284b2a4370cfc90d53d58a8a12c29e9c61f0ced4f469738228a79f151425553cd8f224ed29e5c36907714f26114880f0fda05429e3c50d01494f1601b8294a787133c25553c18cb212ca9dfc7ef054d1ece91687b2a77b1d4c35653bb8fda4ad29dcc45309554ede2bf8152a557223c95553b5867e1ba29d9c1b902994ec622984b2a75f18dc25953ad876606529d5c26b052d4ea63e48080a74f151c9d2c45309594e8e3e292b3053d4e86225849aa73f1b2c186539d90ee1d92187c54701ed0c2e187877706154e6e22984cf09154da6450855ea6cb1b243bd535fa44618ca98ac41b26294d6645e8708a6ab1fa495a534f824e07cc9a4c7d50fda4b0a9a2c45309154cf63658310905f024c1728259105d4c963b2887708414bce22c84570e3d0c2602d83090a3602fa974c1ff111d4b7e03e92cda54a4ad2906c79d2419205e40b8832a5831f0c3c052bd913a249a1d3c7530d550e7e1cf8717074d20be18c882ea423008c908481b811e206a95dc06d268948ae03692c0a4171d7c96f51d581fa4af249ac077245524c629993688f5b01bc3d6492f83ea4aea496c10726bd24ae04a936492530c9c979492380de4ba2490c53525992466047932492230464905415183ea0542487c1f5269d24360fa933c920f14b49aa48fd811e4d6247bc75f23a90206034808080fb01a403e408380d2020a03fc06900fd021603480848b431d842d0459d8ec216722ccc7610b3106560488194853f01b414f40a7811e029a167c093059d065e0488196833702440cd449d80de127224dc06f0935028e04780a289e30254278449980de1262250c06f0941127e037849e833302440cc42a380da0a8a153c06d054d0a8603682a0854b01b4152415380d6054a0aac06b02a913be04a84ee89e7025427940a5811e0292168c09305a113d604a84f48f031d7c3c043b98ec60ee22cfc7610b3d166e3b0859a877f1d8c1df43bd8ec60ef21ddc76307751e0e3af87828f0f1d7c3c348f592322432478c91911e922ee48c88ba9053246441448e9923223a246ec929121d225e4948896907724a441d4801925220023d8c9110f61205e4888816911f24849a447ab92421eaa43cc921111d21de43c887690c321e4430485590f22152421c879108520b643c882c901321e440448db91ba236a463c8dd118d22f646e88bc91672374459489d91ba2272403c8dd100d23ae48388f69137241c44d488d920e2232470c90711d5234e49a88e090d724d4478461d90d61872468c86b11a522a643588a88f7323443dc48fb91a223f240cc8d11031233e47d88ce902323ec40847af92461eba43ec92310f9205649188148ecb24c43b24927925e1d92487c9270ec92426496876491c724ac3b24709921e1c22470c9090e111876471861c8f73238430e40198f7200623dac7b500311ece3d980188f631ec400c47af8f5e00623d5c7ab00314c9e0818069264d4e661da81fd06460fc294bc06d252d4ad6093806b25694e4e0f99392a6431d8499047858ebe1e12923c09b248d49063909240a4271c84909475d8e421d72282c09d0a09030e04b80c2817f025c05f42af80ea0aba170c09b05c1479604d91e48eab1c843aa44ad80ee12b205ec097017902ee04b80ba8183025c060408b80e2022a3abc7210ead1d6e390875a8eb31c843ac51cd813247320d8c099036106be04c81ae836b02640da44af80ee12ba258c0770961487e22d921ea72f015490253958f3e1dea417c82f059d4c9e993807ca727024409081bb03294e463128038a71f214441fc907107d4b8608292e083cf1c3436241e583ce1de40f2538d863a042420e8354a7171b3428e44b380ee12ca9c4c601041a17ca9c3d2c910d3234443444478ed61de4220443f888e1db421f489590d622529c2c7d10feb24843fa5383811e03fc17580470145054608f8150a7030c4c9bfc11306c54df61d58362a6f713543385379841203da9bbc26505294dd606f80e30be920c641882d0a6e701c402a808a8fc3151433d40d98fc203629b8c58b0c21206e40d80a6a6df0ccc1b152bf80d2036403492bea6db107411345958b2a479a9b5c8810f894da603480950f6e4d4a9b3c16507514c4e989822ea6cb114427a529786424a5a448c9231121221604d832d01ed1f6e03480d90fb624843e28081000a4d123efc0d90fb61f7c49089110f8a)) (q (ReplayFast.packedGroup 6 0x1e142fd88db1279273e3c28575115e24e24bac7a50ef5201609581ae87870f0c403808f100a25d40488e149357200446b4805900a0f0e1e18ae90ebe249a402c9ab100a2ac24d5d47b15c616fc4e7872114d21dec3d28a2d07862ba43af8091012626ac4fe8ad187d62b163b28861077926aea3d8ae30b7e273c3908a690ef61e9451683c315d21d7c0478093121226ac41f946e9357069ca3d8ae30b7e273c3908a690ef61e8c56289ab0122023c04994b905b63de24e7c09101260f744fe8369077e217441f9470935716fca3d8ae30e420f0c5748091012629a43bd87a5139e28b40f681ef034e086c4fe83eb077a216443789ab084529a6a338095011e1b245348ad0939f51ec57187a3158a52f44e780b928e952f6a3d8ae30f4a28b41e18ae90ebe52ee0478093069e477417854b98b7e074c1e18091012a024ca3a84ff0d9216dc2da90850e321afc19c94b78a921ba2a5ac3b10eb152ce22d84aca96320240e3448f8d961dea242c4850046123a4d5c351135552be02e8513295b115424354ab9166249aa54c5cb0bf551eea3d83c315d2529e3af88dc950322b4473862d0e0615ca534ca691502529623b850ea947174c2d054a18ac622b42b9549f88ce4912a4ec3eb0779526e047809328d152662de80b9034e07b2a4bc85b249a48e2a4ac2db246d387e70f8574a9270924221549187ca0f42a3bc5bd28ed51f62df81a70b6551e63758780a8ab172c2ce4e1f916624743a14e1981220254a29856524d2230a6d4c707077d36963928742953b0cdc20c4805918e387a1e1c3c30f4228b43cf8ac5100a217c403946112ea4b940488095124a15543b0876314d22ac44fe84ff034e3872402cad107861e7c5628a9d122a239c48b879d15c62014558868d11c6155437e8a69248a119c3164a9d87861e746d28ae2900b20142e39478900b20145588a9d122a36a254ec3c30f3e2b1404888c126422a726d4c805156238641e1879d15c61db43b387391b521c7ca2a89fd081e1e6c35c83cea8ab024404983bf0df61d0a6d4c09101260d9c1b78da89c331d8404880950ac251f24a5c57308ce149a402c3c30f3a2b8c3cf8ac50f4228b43b58769129602344028719153a1ca470c8a6909fe16d436286bf06721b84a2a880328c225d40d080f7291f02bc291545587861e74a2a8ae29c330f0c3cf8555158920161e1879f158a1dac2d884ff28e90f0e4028ac51c322ac42dd83c29c331d848f48e18a91b0f6c3bd548b8e521d0ca44d3070841521e123823701ed51c6047809307c20f8c516946f939e51a61a782f0a8b320fc42e4e19900a2b1470c8e1f15620f0e2ef83c30b6a16c438787150e321e5c3c98211067e2014562894b012a023c04986e128b21acc7d5944f0c1951661f28805158a1b143bd83c113fa1d8ca3843c3a8de29a45408805158a177ca2c87970f260f9435886bb07862b8c390877b28d251c2a42c143038d51a604880930ec651a470b54718122023c4938765100e2184a3889750c1a086c0e243c3878651ee48a8da59b4a1cfc3948a9c9b4b1a6c4d543c387ca0244049885911ba0ef46d28e1713fa0f0c3bd5459812a023c391873115c61d0c48a889728b2143aa37c805158a177ca37947789fe16c2a37c4ff100a2b142ef894b011a16d438a879704221e4c19f870f0d921b843bd80f70786506c123860ca8d30f0c4fe4e1f81220254a3b4e19812202542dd9477156138560e381431501376e16d86c09b530efc4fe4805a8d2252c048808f012651bca3d8ab11b5228b4a3f89fd100a1dec38787210e222b8ca41946112ea069c6ed85b31c2a0f4470c8e1f0bd2179c19b944f02ee07a2a41c8031012245ca2fc7650dea1d0a402c08f0126517c1ed8805139e20fc1798281135551fe3b18091012651fa6d4c091012636a44fe94818ec651fe492836925ca0efa6d4d46928de51ec5588739012a0f641ff877b0f2e1c843888ae3247a2b4454e85ad0e521a346d48740a8fb47a42cf547b8ec2024404a91e928ef514c540547385b60f3aa38c09101260f741de89fca8df51bca3b8974a8df51c45169461101251bc55887610ec951c639c947313fa0ffc3cb85c728e251e604880950ec247a42ce54778b8a51d62aa8a68a8e71d8c39c8091012a024ca3683bd07ca1e5c49285c724aa1674a38cab128df15542de8a68a8db21843b2546b86d20efaa34c5550d9229a2a33cad1113e210c04780930d96273c1798283135551969818742a8c71e3c1e854618122023ca2e545f8122023c1ee897528bb088c0e2545ba6425154461545988ee2b42a2bc21b0885515648b8742a8a715942cf545180da2224968929f25aa003c150544f812e044407b544d8eee1de428e544b8b7a16daa24c453099a12aa9eec22727ba028aa23c05d0179428602f8294a05b40b40fd9446a05b40b48148203214140b610081fd040a40b2a23c1ff03fa414aa22c4510982510e24d9441a6d60202490c06b0afe2484917d22f02a550fe022806b01fa50f40a887e90fa150f60e080a2a8770c7420e83f0898f010c08282c3098e0202a1cc61f0d7d50de2e181eea86b010c25d849b28674dac03f54319fbe191c7e7542f8b7617040d8801f017950b602880bca857083c09881aea8531b3429254278b564732a12c0e30c3e4ed2307c58b0c13183c3b58608a847) (q (ReplayFast.packedGroup 6 0x292c51d8a412bb6214c43a807300e20dec8dc8420a887005c0029442abc70ebcaf192418e624902aedc07300e222cc46d92790bf646e609e821b030144ee1ee95da9dc70eb43d291bb1dc61d5c399913b237257dcaf280752bde4492afbc58f14a957c6021807f08fe21f43e34ee38056006c8dd8ee30b1e122c09e867d00e257c45258a77157e11d454885630aee22c445588e1116e18b4a8684bf1e4557c62c7813d0cfa156451d8a4f148249e445888af11c257c4143862f0dfa238a771d1bb0b1e3b8c015801b2bee3b862458ee0abef3b8c0398071149628ec0c08a41043649aa771d1bb2bee01c403981810482163c03b8ee32bf24632771c0ef01d63b8aafcc4bf12bf257c51d55f781de03ac0388f2b1dc7572c2f94ee180ee3b8425f84c520313b8603b80711dc612dc77055f5897e13148be55f38056006c24555ef8c7e4672ab8c735075a55c28dcc07700e257bc8dc84c91e7957be25f84bd1e8946eeaf783af237557c62ac898eabdf0ebc8cb4f1d86c63c72af6c86f2bd70d442135435889650d2af4c287144d579e571954b06f144ee07780eb2275470e0388f40a37703bc07591bb0f3a17ca8ddc0ef01d61d6489dc7310be51fbe15387ef02a544c68dd9139226218ec89d51bba38646e431e91baa38718fc32391c292bf050c4af55e580ee4632af1c0ed01d601d4039839f0e6a0e94ab8836f083157863688780abbf21dc49f55dd85623c8270ac3e31c29576e2df81a703d1576608f8156abaf03b406e8362abab16fc3bd55d3aa6a48e2ae8c07500e6103c1b783a8ab9f0adc15990eeab9b01dc0388f25056e4542ae5c07500e610141cf552d8ee654b2ae4c7cb110e12fc24c800700fd571e35d86bd0ce150ee0fb943aab670c6c95d47ad8f5a0a8213bc7190e3a09da9c2c10103fe06fc2cb93c7270a56caae2c5bf03dd570e12b832905414ea62af93a91149570643f8892ab7f151c25655bd8cc2541aaddc6dd0c3e19c2adcc33505fa0d7aadbc5132b6b115428255b3824206fc0cb55b18e721e52ad7c5ab251147b61ee91ec8337165c0cd55ad80d6080c3f155ab88c61c7aad4c0dd01b611540308038ab4f16b42f755a586420a9a402c1d31009568e087808aa91352243a255a1915e21c2acfc2510c1956761f181eb286e566e0959288a8af0f64a2b559980ea0abc01780f6ab2f2454473862cab2b22fc0e2559387b21deaac8c7370f25563e393873eab1b1a3497e52318f4e48c2ac5c6f90df654daac4c5c30c1954ce39c84052a65561e10594ceab0b1a3c23a8a80ab0713fc2925581913a23b2abfc76b0ed213e4291557d8b961662abdc3e30d9a02e4188557985060d2c17a53e7813a026c9f3557788820d04379557591d2240aab9c7332ae31e943ab443d887a02028a5d14b1f8e0b9c8ac556f916e1612ab6c3e50f2955ae0a1897caad30bac7d2555f8b7a557aab3c61523cd559604e80990b7e16d2ab1c321111d55869fc8448aabf027404b955f09b2147aaafc09d012e00c400e848b0a3d534ea6985faaabb1ecc0a8555b849e0612aacc09d012e1b242915557916615caaaac5c50a45554e3678782aa8716ecaa1555186f6553e42a891f0e855536317954b91c22142a9ec3e1012e0264a9e554985123dd2aa3cff3037a3d3a4d3c69b0d1a269aa58d4b10ec9488691092f6aa8b245442692f6aa87027404c85df0b695506981953f8d361cfaa9ec5c3049207aaa9dc6910c5d54e62b28574aa6f15d41bd953590aa22d24dac691136954ce3d087968ca3194438f553187be54be04b801d013600bca96c295062524164828908aa2f2424a22c8e10c593fde29994449fe3007401782949f1f1d8c46e47b99f1e3fc23dac7b90f693e3ea8b8ff7037e3e3a7f8cff120e154ae1b4925eaa53172c2cd5527807a01fc99188fcaa4b09042215523812e02642e1824303d51f063e08574aa43025c04c816102ce0792a8fc0e701b60d7a934d26911c55476a558572aa371cfc48a951991ce237437e862e9fe33fc40e08f7caa2f06ec0de8f58aa2b0cd413682aeaa274ceca88d2a52585543e197950697572efc5d584731735543637b87030b05542e3b3950984e609d438f550784ca0abaa04c4532811541604a8535111d540e1619126aa030c9c10292d4a9ff044c17d80bea9fb08441e581aea9f71cac3c154f9823253de10580f6a9eb0464a79c20d01ed53c62a384b0a9df0cb41af54ed865a0bdca75c26705c124ce4998912a9d315942cd54e78d1a18d4a72d1e10e7d538ea6780f701320f52a70c50b0a123d6aa6fc34f23ed537637987bf123550cea198498a5f74bec2cd54db8d8e1b2428254418a5a12fca20849ea9b300f428580a4a9af165c277419583f6049c0ca54d5a646028aa69c8db124d5346083852b02ad533e04d833701ed533636486c0a997047c0938f4aa99304dc94454c788a6017428d848ca98b018c14a54c380c600e2a60c79f0f2552fe310873b0e3d52f61ac83df0d9a02c418854b98632096417282cea96714ec31d849aa8f703d407182af0042022aa3ac53f29654b1e0fa92c702a951c61e59246a8df0f9416583ce86cb044c05f435d86ca03841ae5467a49a21c2a2bc3f906de0f3a70ac5c5017207ba574c3e528ad2b8e30a862e9563193443588e494d3185446949cf8ac6273a516c5cd13fb) (ReplayFast.packedGroup 6 0x2a7a7eac14314dd3f4625a807104c212dcaf98f349def1c5438e83a89daf011408f81f526923ce22c0c4bf04c110d622884f0884b080c9db42618b0201dc77b82610992463a130c0771dee160403a911f003600a408382610f8a4cfc14a90fa84c33bdc130807300ee412c08f84351fa21094300918d040657f2212c5811dee01dc13080732096041c03a911f00ce10948c682030a5e3f548a88ed706364b84afd87c49fab3bdc21a8fd501da03749f94fd580e601d41cf44259dee10d4039867d00ea171c3a5855915923f54212905587ca0e7a212c07722a2086c8bb842f14461094815d3070e893f562c080771dee156403a9603223d3f4603b8ef723153dfe28384889def581477b4f3b85d6028a78ec20325853bde2c08077086a05f4b044eed869e109a70dc4c5099246a20eec1dd0ef510d62c0843500ee12d4015801b098a122c86944358b0212d403b8073086a386c77681f5098a57cc82a4eed8b02098408184b500ee01d426285590452203c3e48eed25c257cc8964eed80ee57cc8af4ed780ee01d4ae6911e9c373bdc25a82610b0210d42648ed700ee01cc70d4ed7823e4c54aeb44358b0201dc25a8073099210d48258e1ba0b24ef482e44358b02132403b84b500ea10d4897911f277a44ca21ac2610372160426284c91c36070403b84b5086a3b5c7e0454d8b7a148a21ac0eb004e06c42c0807104c204f406e8073003602f405d86cd0a9a06042de84b52be601dcb0e84348a9b153406e801b017a131403b8513121a457a2a6cf3b03ea040c03b8eed0a9a3c72776c0951dda459279dc077004e0c6c193832122ba53f489f4f1d83ea047c08180672589386e0dd81b9020601dc06e807500e6019c00d8e1b1efe41f484a902b214602f40fa85190a26146c8538435012a14ac84692e106364a5277bc261027a3bae039807103013b5e7e893bd1fa9160603b807104c23c942c08f3b1e3a3bfcb0585f700e201dc0398eeb03ea047c0a987ed101e1fcc4688dc701d60374013801b021608a4b0881b9038206ec76b8ef7017a02ec0d8942f0d9a164c3bd85ff1e7a14bc2ed4f39838203f40524f1d80ee01c40be8f3a8b0301c403b8f3b00e201dcb058f2504c212d407780eb01ba00ac013801b02fa16049e485fd0b7617042e18f3d0362121c28280bd1dee3ccc79c8ed71b9301349c2458180e201dc792960b02fa3bfc0398eeb0b1a17fc79e85812c161e7c3d3807100ee372407680dd1e3a1bbca3288dd145e2bac49b841d0f054f26130807100ee582c2fb8eff021658446e380dd00361dec9e481b903823b5c05e86cd01754f26130807100ee042c0398eeb03ea582c2fb806727915846038807700e63bac0fa8067279201dc03881c11dae03ac06e807700e2009c00d81b90376584405d560f83824f7ab05c07100ee3c941d7807100ee582c79d517d80ee01c48be8f3309863cfa8bec4bd1e6f12dc79b426184c2583a80cc4b71e453bb615b882284c313141304ee585d6029a130c0772c0a12fc8be826102ee406221dc89109e110d6aeb843b0869192e368864a8c0721541bf42618c06171c03b80292c263b94b10816f1dda586489790d50bf20982776c5c72c4205bc776562182de1822b0fc25705620a7a93ec73f24fa0dea80ec105056e0c6c44781570f8a000c03e4ee580ee3b9425f901c9dcb01c4772561380ee584c25f918aac3b13147514eed897e01cc0388f011dda17e4548c57f1521586603b80711e75180eb0784bf0c05585612e92baabb70dfc770d54b0c6929de12b829e8c073b8453b95db2c1e180c03b84b5231613148d396152c314b3e19092cea81b0acca06561b804e006c0a646038f4e180c25f80772bae459a301c4bf225e586c03b890d0c05586e03b807320b1180e8d9860321a958660b78610ac2f24cc97e56158056006c2e08486ac2701c4794560fabb601c4b078f28ac233bdc1ed81aeac1f576cb0284b500ee01c479d8f3509723d0c1d786acab670ac4ad955e58e621d52aedcee12bb657940bb84b700e25814791560d834e0dbc1e855e5abb63b8403b807102ee3c92ae8c7392ba1576e77084b500ee00ac00d81772bb5553eaa79238a1a712fc86953d1a7a24cfa53bd5e514ed582e25a859094ef582c038960d14ee12dc79a4a778ab21d2c5648a7700e258340398eed2c1601dc233923b0e8a245445685770afa2a42b06c4bf2c1701dc03896052bca3cecb04c4c5234d441e37d837a84c342841309106a25f01dc03a912eac0f13248da5605896a57cab01c2b713390986159899c84bf098412f88d2ac03234c4894ee1896a00ac00d8ee0abbb1cec33d51d5910e4b4491692d5001a054a78cd5dd1e3141ce04891d49f230c9c4114679909a0dfa33ac6790e2619d27bfcf7f20e606fc7c84f7f838206ec7bf55ff8e0e1bec2c155fd8fd24b0aa09c519282557ee4a1888eabf31c943c055f789fe1afaaf7c6cd0172149aaf2c4b50e961642af1c3dd08313bc622884ee9dbb245476dc84d06f13b4e14392f69da33b4476e8ecf037a3b6a768ced11da606fc7784ed1838206ec76851bb851218d23a5d1bb2bc61d4c3a591b9896a01dc038802b003646e479295db891657d28dcc4b500e200ac00d84bf096e122c7914ee3abea3c923a5d1bb0b1e01cc8dd95e30ea61d2c03a83a506ce0e7c1f28ee31412)))) (q (q (ReplayFast.packedGroup 6 0x387a80bc0630a4d403680690170efe404ab2bd24d06f5595636894faaca7081c07b5651850e1a4491252c780d64b1ab27c63f2521593634286d12521592e1d5839eac8f1d7c46e891525f959161968362ac8354d41bf4a3b84c228eab1fc6bb0f3158ee3988796ac7304ac0a65637a62e1e0a7fccff90bf24082b1ac5750e0e0deab19c143296158c63af872528c958ae9818744abdf1ca4a3255e79c6217e475f55e58cfe579a9d4c107275156762e1959cab93018c246542181fa5082958c1fd256120c60fe8830956319fc558515f8d02457a79dc1091e75428e07e90a2aa5b1dbca96464b8e56192aad1c1072b9154060369500a883041ca204921840624829a3c323268d24c608389308b0f1ca42c3521b812e486a99fc6cb267d3b960238ee4833707fc0cd55838b7a560a9e3c101278d53e619894f8a87b0114a1e54a38ace528aa4cc3dd2931500e080940292470c944914919807a24626f6c5bf1bd9565e03194d4a7e714ac9f9534984264d22aacc2130b0146e608991b89e73011479c54838b8a57baa2cc5c12ab1509e33f8ae282a301ac0a848fd81f623f291ec3d924794b863d0962aa57b084cacb525b8caa4b828f2c79d2bc942b602895a29f47084ca134e658f3a496a70ec33523c9385e32387ac9bdb069c2da4adf834e16cc38e83d4913f0244049946a913b152419c80f691331514a2441c5ac62025404780930d962b7c3b081c5138e2ab4539828908ee0bcc44f850e838b071456f8e170ec61d7c36588992c62141c3bb8769012a023c04985ad1c3a39946f6889d01823e8c08881130796111244fc843113d3876b188e1d2c9d2b7e95e889d8ed21dd4b1881c51132023c04a850f0aaa22742a9824f0c2242b42c58a3c913358c404a808f11321b2c56f87651212210c44d949b0a1e520cb1f4adfac6222643658555113a0254047875f0ec258d4287945915be11dc54554598bbe5164b195635913e226c421964d293658e2a41c4771381516623b8a729c3b177c0d38a069c2f024404a80931c3a1ad470b48998b8e58c404880950d96590441c883f24aa16742aa8a1f113a177c51a82478ebe24220e2d63b038a091c04880931132275c36583692c8251641df48999f461b2c44c4fa3913e226c4219644913358c43ba8769012a023c2aa850f113a181c85689e51382592c41f949a838b58c43ba8769012202540478fa31132143c2a9860d0c0e086c856963512ce2a14a4181c491331b2c3b480950126226444f889b122e210cb2089092c9a526cb1b87930d621acc7325641811e024c4de958dac7a28a27d1d64f2c61091e3bb8775048e069c2d985b50e3a1ad41ea4247aca2227436582472b1a3e8c484558d8ebe1d8455d4fa3913a1dd43b486072c62154c04a808f107e226c2879635215a591c3af88e3122e3e8a856c4772c813e8e53e958d1509091e3ba87690122025404780930c1a091c35886b31f56073484242478eea1da430682470d961ddc04780930f261e6438b841106c242b41ea96531f621bbc7d150ad812202541e586b5215a1bbc84756538eea1da40e6860caca31554b18563bac6258ecb27c55511395936484875f2c8d59163659644ac971d8c484564592121d8cb2256498e2e0f3ab23c08f0126274cb1e8adeac8b023c04989f92c7a26eab21c341088958ee3ba87692c76093c305563d85120bcab1dd6312c7658f4b20c58b0aa62942b1fc6cb139958f6b188095011e11dc2878899113622bc2b986ff121158ee3ba87690122023c04986cb138229f414482f31082201c306821b049207144b3489dac62025404780930d962724560828905e6210444e850f08ee29e2b1cc5df138d58de39187370e620f0c4e886850e7d58ceb198ac0ac6b16245288477147958c6b1886c914cd58ce2ef8aacac6358cc3659630ac67024c047828905e620f4926884306f21c043b256318d9226fab17c36f074154ee143953aac5b1ca439f562b880a56c2b14c68305062b8ab13c033003e0a523efc7df00020044a195443a8860a8aa6dd4db0d81589608287acac471c741d25621a54a01fab0ec2e527191eb6a2187acac33152410c87910be1569612e95a4ac271e7c3cb561180be05322c3c5630b0d583e39787290e5a3672afec68f2bf91a6634786870d32365ab02c4bf1c3548eeb02923aac17045c1b15609ac0a3d0ab03ccf502862cc2b02c4bf2c0d580eafe8d1d0d362e8aafec69d0d322f9aafdc47708ea2e62af9cd6108ee3502ae6c67f0d1e1a3469055b39a3a1a1468d53c9807a4f22ad7d5750de5565e09c95aea43701c4087921aa85b043ca1654d585ee4cb2a17c1010a62206a948c72525221e029f9c44d0a1213ba9eec6592b7d4f2607d94d500f94ede09c85af25114e1602784c30c5611fa9a4c5410b5a17c2583c6c90c4a13f435f4aef95de0a041438b0695df2bbc1448afaa67f0b6c1864ab18c2a2b8c3688ab0a62b09041f087a108854b86389870d0e324a1494ac32f055d46e617d917d80ba02ea8b2c0230955457e39386152b2e1cfa8aec5c503dd44fe3e8913390f213c279dc1c11e7544be0e680bca25b15942b950d38f02474c3a150a3808a583a846c2572b6541f63de874484c3581413045818b5a06c2130c58104c246e425a93bd22f9417607e93dc9fa315c438f426184c212fc7e85059875e) (q (ReplayFast.packedGroup 6 0x1cb494657dd87ba104c0cf83d0afb711dc23a8ce4ae0b1594b82575f88225d7c1e744e788ce139abecc3ab08855f5e0d383d0a92315942e99490a4db49b42c25491922a244c46091d12922166a499c725126555beab78912afab1a445ec57d3834e5b3abe8c83b10dd5f3e3ec855eaf9b517c46e973b0c565a12be5d79510955d5ebab80f6adcf159cb73859aaf9323bc47388771202107cbce86f2af8f1cb42b385d325f6498abe2c79d2c765ea42f657c3816a4572be0c8e9284d5b8e14496e2ae370a1cb8d57bf831a07a2bded54b2a755eee1d78756af730d4434886f2af6f2374bdac86f1dd95ece1d7875885e70a248dd82f32f63210c47757af869e537cb9bc8dd07ca2404b9b8e64af5b1a3c3488b64af57519c1bd57a98f3a39942a4963aadcf5b9c2c257a78a8217b2187c077061d5e962e485faaf47117c259574bad2e18d28e9c3dd2e951e0e3a191d30f0521ce3df8872a8b71ca4a2d57a18d9e171cb6a579f8e6e1e52bcec6cf07ca3992bcdc34f069a2e2abccc34d0de55e5e1a78904af2b49542cd57938b9a5782bc8c35116d15e3e2e383e52d5130a61a78c28af1b11c4a8e578b869e1bcabc4c033006e15c2bc3c6d10de52e465c88c0706a22dba5c8c34f069a2e42bc2c0e30be55e0e238923eaf03246c475864cae930634ba4577f8b8e1e5aa74d1e929d15df60f481ed022202faa2fd45f10aa0de438086fb28c954a62b29528aef71c041bc5779869a5d4abbbc34d05dd5dd61a5841eaee7158ca8e402581320094bb55771a1ba17e48df576f86ee0f3abb6c5410a865b52bb5c3d107a6026c1bb57698132026c1e950d1a1a217e48d1437786ea0ddc01c57678132025c0f654d1812a5342bb2c32728195d8e1ff8442a8bf247ca2f5761869e107abafc3390f295d763b48794aeb71ae438f57598f420ffc3cb52cb80d64b2ababc24508895c261fc9708aeab0a041bc56f1ade20de2ba9d4dd25f95d4633b86732e9f151c255574d831a167aa9ad53506f95d2e0d39744ae93086c0f45747831a5d161b7840f07a15d0e8e382cb2e830dbc20783ceae7f1a34b89c2892a375c4ca8d573d8b1e484ab9dc7612de95ce646e886f084d5cde36786f2ae6b050c934573385d60dfab98c7251db55cbe3ce96beadcf22ec46156d58f3a5b52b1fc3d92c7e1e84b735657acae1bd438095509db74bf48f189150e0a3b6ab96c059017559d6b3a8744ae57200c404924d0eca1c041bd5729aa962b8ab93c5670b315ab62e596acae4b0a241438b6eae47188c38f572185120a1c5ba571f8ace35dab8ec5d30b9635bab8dc28916d94c1e1119306ae331c6c1e752ffa5fe1d0a244c0610911595ea3288e30df6595ab8bd21f0ce95c561408bdcae271bec76e571186de102c1e75491a4fe0634a48570f869647dab86c72106de5c2e39a871eae130eacb1747bd8f7a1cfab83c36f07ad5b5e1a096d6ae0b159c6a45557aaae23b25b1c289050e2d8ab81c7790a4d4a0e2e29282ae0311dcb3956ff83b20c4ab7ec8fb1111472e42a91caadf711dca8e56f988ea15cab7bc06309155bd62b2951c950311dc54056f38ba635aab78c367079d5bbe23b94aaaddb044405d56eb8e161c3433856e98afe3d8ab73c3ff2c915b961659456adc70a1c5bb56e18b9a1e02b6fc5632a6921ae4358912a5eb185439392f4a4f70f9493d56ddaa960dfab04c8bd11661cb42b185cd2c115b6e1b7873b07495b662d7871eada70f740d396d2ad174934457968b06f95b5e10d8426adab1cc43c955818a1e56043194adf8b7e0f7456f55ab88c256aa301c6030ec95b4e2d996d18e1e1deab67c3d906de0fe41e856cd82865a32b65c05b01795b26340958ead1b562cb46545d901221dc11183db246e0f3c0c683e528ba108c04f834106215b1e3838576ad8b15bc0d685b2ad870a1c57156c190a6215445987650dfe15dab5fc40f0e721e5a935c5cd24d55af62b19268ad770dbca5f56b98b9a534a9f7c1b127dd5926b248796ad6f0dbcb5ac40d079d5ace1e7821103613fa605b83109c33050c70c4fbd9f7a1bc47f456b1a4ba49e2b57c7330cf5490e2fd92430e7d5ab62e68d66ad570f7c4ba56a98f3a58eab53c26114ad28261308a08ad4b0cdcb51c21108315a8639791e6a8d70634a35494b92961d12b4fc7210f461dea995d32b0e8508ce11980f6ad3b067c0f5494b8b8a2454456894aa4c349849e5569b8ec654aab4cc5772d2f22cc47656958e6e19eab49c6852b1d5a461d1968f841e04c40d8568d8e8658d648a884d115a58d2b45c7070ae954d6a9a8574a4af472492b92789dbb3b743a2563f87fe58fab44c68d0de55a1e346962aad0b24543a2510791ba238c48a924d220e1cfab41c6150cfe545ab20d6410ae95a060a1837ea95752ac2bb567f8ea63bf2af0c72b2bc159f6a1386f305621932b3dc40d074559e63998670acef163c27056758cf22452b04c573096e160a91dd23b2c1159ce2b2945324ae15cab38d467084d4c1e21393070e7d387e2b18e1eacdf008c14a566d8e161deab35c207088959a61ac8314ac7f1e84b1f49758e4225d2b33d39d08455996a35926125ed24ce4998742acc71cbc469566187d632724fec5cd07d6088c4fe565f828649e2b2ec475247d596e33d86730d4212aa70fc1431c3d29a63978a68acb31a843394e1f8e52) (ReplayFast.packedGroup 6 0x5de493c8a88aef3050c54449f1875627c44bc899d239e245445687390b9a412e0398071151249e409e8143030209044bf49f192f21ce439d8a9b15460eac03b807500e6412c81e863f13e1593e36790cca5cf191cb2749798e7225e2773c103044e4b9c03f4a578ac601dc03a8071226a46cc7738937127a22b4b04857314ae5cc623384e292f3267439a8aeb29b603bc07585f315062a7c03b807512f244d48d997f51dcf1c8c3c086470e762b824bcc99d0e6a2baca6d80ef01d617cc54f8a830ac6253420d872300e601c4033802700361644b9884d92fea498c3c08ee711ae22b493c813d028625e480dc2412ef13b9e19585fb0a62042c0fb80d9111e20443e282270372050c0a68ee72866406abfac07300e224dc49e88ad11b649e42fd813d04365de61d58180ae6301dc0389731126e22b4bfa8572ae631c8c03a80732ef2498a546c99d304217342e58a8cacfb0984a9fca410b9a2962a6dcaeb0b9a2a7aa39c0eb004e564c3bd83e1035d271610d92fe805703bc01589eb138a0b6ca6d4acd80ea01cc564c71b0e260e92561c76306d2234a4f8c07700ea01cc825839f0c8e61524cec9f113391f063e0873e957f15fc4874a4ba9422452511c07700ea01cc39d98710e360ea24f8c9f1157e0a1c5258ac90d36288c36d973115992a461ed94729497098452589f100ee01cc00d80290e961a8455f82950d220a1c81d8a91221127c651180ef01da1ba45618abf0c2a0a1ca9d88ef10aa4bdcae889f09447288c1308a4b2a7e2b24c018ac30d122afc3a585c72daa2b341308a4b30062b0c39586d1127659541f2807500e60eb41cf493b8c2a24dc49c893b11ce23c43df967cb00701dc03a86a10ce954fe511916b158654fc9708accaa7f1c9ca9f891323a201d403996552ef30f94b2555dd9bb60b6cb8c51738d365de26edc6cb1bb5288e511916b80ea01dc823c61f2bb9288e511835101ba03b41b18ac30d1245cc352835100ee01cc3a585c72daa2b34368916b1522411aaf8c44b2be145ce03b807522e645a43239118afeb119c27257638cda434a558c72b15613cee0228f3aa68f07f49a3563b8f425d8aa14c0b928514cfe2df97f4a437086490d4ee587b64cfa07fc0ff1dc9560e3649582a87b03f4a1e55a38f3a58ea9e8c5bf3005324e3af8c928fef1cd43d183af0fed4ce61959338a58b01ac96251d582064f42290c06b23a9147e29087750a3d50ce262804300fd243ead184bf245a243c00a8003286559c6b389238ae672374471886f249a5ccc213435786b20d5c07b58858f3e16ecc4246218c4212aab1dc7310f260cfcb1d46e78e6e1b9c3ca588f828648e23fbc58d0eb106563fb8194a49f493c91c4423869e108ac46c6850e81622e27b85b0b1131104c43c33329e9101e204840701ed62162ef860caec70f64bb157abaf5660fac41c2230bf559a60569668b103017403081e4b0ff61641af587d813202742db587b82b20e92012c3dd0132026c07280e727f60092c3cc10f017d61de38d8713074561d63fb87c6ac1f1c94b0758738cd61c7aa1bc3e1049250dac38c73b0ced61be54e820b042207aac36c03903465daa9a1d3430f7961ae0458182b0d30da4c2e4285850a4bda649c7610ec6324ac33c2cb2795619604c809b07a9618e3b681eeaad30facbba513d82960192875d13d2ad243aac27c09d309d61862f8934930bf08641e8585d87d60eeac01c1a53005616e2f985b4b0b30cb419986c0b0af0cb4170585587ca23dac29c5f9217d4f1e02493c6b0a308449444f419e8244d415b916cb09f115401c584d801a223ac25c4610a0935a6b8e8d690b9a3602427c84f06f15fbe7949155056e448ab07d60f2fdd61261d0984782da0ea2c22c33b055d610e0e681d3031561062a284acb07f0fac21051a3a1b6468c20e916ca2f745ecc1ed1970efe466ac1dc1a10b6560e613095cf131d60de39d98270e3d60d601f807eb02b0a04b3255cfb02a3c2cae790e4b0670a0497b5831998a0fac63e582f874a04d438f582d81c2037c20c582b897a1324792582786e2609ac11c07501da601ac0ad823302960a68e091a50efe46fac13c3730071434e19e82ae8f071c943c150cd8e4a434a80ec06d2039413e8928f2b22ae413c48690ccb04b448c87f82b31e514c5e1f59263262e0ef2c11c2bd05623c4ac10cacd15721724551581f9e5a456415b9126b03b171c948581b82ea0792c0cc0b92aa9605e38e83a0ac6f0facb1b83bc87730fac1dc5815a22a573c78d47df80de1f7ac09c5c32d3d08fe096812f0e3d08ce11f8232b023082c20c57ffaffe445415d8f1aa8531714a14580f8b7e16c2c06c3af0741602e57589b70d162b9ac04c9f10b9a279aaa2d54525f920c612e8830b00f01cc0758419073d601605681eaab3b521c07b80ad2b39600e2b785b2b00319e448057ff85720b0c78957fd8ab2155467243fd85b6515a1fdc3fb07f95fee36585c324615fe61f180ad06b20c42bfbc72914813b8677083789db70a2476d519fa33e1bbc8ac57f5834e16dabf9c2eb27915fc68aa86ef23355fbe3958d76afdb0a2462357eb8c0e18442f19486afd3171cac457e78e521d02bf2c5650ac63322bcad795124949b6396926d0f015f8e44888a2afc31ccc3d185890d421d5297dc72d0ba6159c97d8780a96b1e8c2c694b4afbf))) (q (ReplayFast.packedGroup 6 0x5bc4ce807500e604a409e8177044a1d2c575839f07ca2562112c16f133a15eca6d412982de03bc07585f30056267446a826102521d2c2c7953e825305f403b807500e601c40338aeb29b6253454187b312f20eac0fa8a2f044a28bc54185630e5a25344d889990f0a24dc49c893f115a22ec43b841f068a04a42c189e78a5a4b124ccca2f00ea0f941f5984706de27fa4bcc5630e5a01dc03a807300e216149368eef207e416c45c853b0c8e040c4569435247d1ece7818ffb2172435c81a803f02821eca46ac99d00e601c40c0821b1266536c46a496986de0e9246acaeb00ea01cc2fd88d523a2250682a8784926705bc4ce874b0af7163cb3e416f82de15ec47ac07300e2061a2bdc16f01de03ac2f9899d00ee01d4039857b0ebe23d43928da51226474449985cd0f0a46cc89a906120420c9c2be92e7023e0804961825f277d24ce47a857b02de03bc07585f312662a3453782611482369448f8877122a22b403b807300e2060c10d968d1faa138c4b48467048215cc50c8561307e2502499c26100ee01d403991b3226a418481090cd12664b9c29d849f023e080491748f58af605bc07780eb0be641644ce807700ea01cc03880670b9a1d2c8e191b3226a4184810894d007e047c0c1821b15061ece2be872d0b9a1d7c2fd88d711aa22b48e8825f247e1e1422587b3283d15ee01580ed01ba01dc0398aa30af62bac3a5927114660d8c4db8351208615fc8b3457b84c22964551807700e2473c48a88ad12aa2a220b7c16f154604f44ce807300e22a2493c88b3115a247446b857b0312086c47a85fa8af72a8c8e783af15d50a3e0d3871d07a105be09e80ef01d617cc4ce807500e6009c00d8029029a06e42bd85cd23861d2c89a9061232e05bc13090db020625e4193890d281a45b4886828f05c60c0448c8fe092f317344998959939e2a0a2bdc027003605344ce813d01de03ac2f9802b14de25642bd968d29b60ebc2df807500e601c40c481cb2c4616ca4acca8d0af71d2cb468a9e892f577cc1f402b8e7200aa0cac7170e2a069ca3e83dd28c500ae4bc802b12b21d2c3918aeb0ebe065454185630b06237445c419592f225643a5802b0af6065407780eb0be6279c39d8ae1092e01d4039903f13322bac4a6899d00e22a0c4f583e507da0fbc1cf817d02ee42e4801822502824b124f5ca2d139e44ac10d813d071206024f3c97912b21d2c0158aeb133a2a0c2b1875f129a1c8c033873b15c2125432386430f0249b449b893d115a242c46d927902520dac2fd81452ab9266607780eb0be61d2c575899d14ae2a0a4bcc02b12b21d2c54f49598e6a00ac4ce873929b523d603b8073231615fc8264195933a28bc3a587311466173450c402b8af60654015899d1432173439c8a32832b00ac0ca88f492ab5cc491f48f58e722a320cac02b133a06542df87230e86245442688f52d9a29bc2e68739151123d62e3895512d106564ce802b0b8e1c542d9818d032a088c4ce85c70e461d0c48a8859109a23d44aac5cd0e7225544bf48f58e2a23d43148940832b065401548f58e2a23d41f5894092ab25544db494192d251f44f341958e4626743a1891f10ee1084213831d040a1c542e38915100221640ca826100e2019c297810d111e1f141a8945f28ca595c02580811b6637040be8dce832b51844a0402b933a15ec39180ef01d61d0c48991d112f21cec39c85f3005628acaf08a3280571c8c3a1891f10ee01d4039807100560654210841f04360d04827838922563cc44869052832b1ce43918743123a236cc41897f15ce244c45b8915109a26dc4aa8ab90ace516c2c281fb256a3cf43f583e70329255638a947d12a3281497b828715b900ae391874315ce247446d98830e76244c8e8871301da037400d8029126643341f783eb07da1b3c79e802b133225644a88ddb259625524ccc71528fa49fa015c0ed01ba006c014899913d600ac6ed92cb86960a041ad828f21e93cf63a18913116e2454460856728b647242c280910a564b2a573c91f10ee2a6e112810d084d15ae08f856b0b0925e639d88f52c9a2a6a47ac739154522ae0d3870987ba0f4231cc4eb0d7d15ee47a87390af625e4391873b07563cf41f283f9192624cc5518a8915ce28142b1904b06d222ac4598709116e2474a8686390e7d4ade1308a40a4ff57844fd4f4790b218a247acf47031a03ac39c857b133a25e4391807300e2009c47a83ab1e7a0f941fc9263035e24dc1208859030218a409e89e7139e278a80dc563122a244c48e88ad23a222dc46d960924f248fc93f95f90b0617ec0a1844b03ee14ec80d48f595462a2447a8f3ca037042c11392b7093523d62b1872307ca1cec1fc8ae7140a1d8c1b4862910b6245c45d88f50e7e18e42c14f4792f215ec07780eb0e7217cc38a85b30b7e009c00d814d133a01cc0388f3d07ca0eac0c0821b0bf6235c46a88ad23a249fc8258aa29e7b01d4039964a93e301dc0388f3d0c8e3d1a2bdc7390af52516b1f85b09283250444f947d128904a6094811f0ae918a61b483ba8af725e42bd8aa30c5260241b4872300e601c4aa8813d1faa406c4b4462980ea01cc1fc964a8af727c42bd899d0b9a25e439191cf122a21344569779140a1d8c1b492f712162a2491f862915b95de64bc899d239e245445685cd151a171c38a947d12fe) (q (ReplayFast.packedGroup 6 0x5eae91b9103224e0acc7965237a46e0aec15a8f0aa46f43941608f12a16348dc10883ce847708ec3054f19affe607a77cd0b105763be277dc2c1056a3bea2f8c5f12f5603da783c137035d0afe78c82bf315e3c1c78c82bf315e3c22788cb6317250afe78c82bf05820ad47884f0785723c1a633c75f0ec6319abddc7352f7562f6b148b9ab1770ebc1cf53bba7761f5279bc4bf1e6d62e602b808ab16f16342f54aeb891600dc57558b5804200dc24556c782865b1c92f49a787d6572a3abc9a70ead62ce0a1925eb0cb170c9ca585b8b8e54cabd5c0e901ca027404c985aaa8f15c4b8651f387b26192834c6cb27cd3fce36691f29c370da4bd549b58cfa130470d47578eae26d27f6d5471fd93e1e7c39069037e3fca3abc7350cfa0ebc3ab867d248203a4073809d01361da4c58d3e90d8562be15d82c30582438ac56c5670b355ce63b182232e7162ae1b79864b153026c04c836f246d3e260df8f88b14f17cc2dd85b6b14b06f411458a381360264b9158a1813602641ed83d2ae470f641e949b5936a2b62aa8c7370c3e5542a9fc7372e451a5634a953eaeaf0f8cbab589f87b6627c16b976eb13f00e40d6976ab12f0c4c08980bcaf63625c6e9463385ea5ec4319589d8a864ed2c23c4bf098a611ac4dc29b0c9947868f09426b1330994a6284e4b08f611c75a5897897e3ad2c4ac1670745624e0839434b12316b490a572584ae0acc15153c580c64f142455715ae4a5c5461e5889850e2bfac43c70506f161f639086acb0f30704577587580aa0a5413382910ee61dbc85693970621617e31a88ef10aa5dec912575786ae5d5ac2ad3032d914a86950862cb08f3aac0319344b043095cc0bc31b0541602e0fc90a2891b144c24658098c2a545ac03c10728652cd60a18b3496a72d4c0a18d56aad7015c9a24a87827a1dc43b987212ece55ac543580382862be2bfac11303dd5ea63b887672eff093430857798ee21c3c074987d0bd95cc639d83a8adbf1b2cb6cc61f0d8159f61ff97a92d5239941ec87a1311258eab27c61f2c4b1b6c36055cb8ec647daae0c3ff088155de20f956d8d9e55b2aaec71f072219eaaa8c6db0ce154fe143951aa9b71b6c97054798ec2238aa31c6cf25c151462a49886a8971b6cb6a53d389fe37b29dfc5490a8250e29c2c21330bd446639b86db0ce53c6688c8f191e1d446688c82b7056643da88cd0e9057a4462116c5f904594d46034810506320362989c7750eee07aa850c26521413b6e3928edaa617172cafc52dd8b76170c0d852cb889a13c4ae0847ea5530144c3c4b6197f20a1c5b05251a47e158c928506fadb20f527c6c6cb05b60f4c1e7871b026e55643624815a55241bc7c6446d85d6005c003881d0fa6205407f828d0c2e11b4a8b52ad8ee61dc40f452a983823e327bbc1c103763dda93fc327054949b638a98169c2f14ec70b522f81f602028e1c7a1080e1e5a7f7cfef1ea13fd69e986e89fdf3fbc0de8ff49f1b3e340dd8f7aa0df06fc83751b3a38646cc5f3867f17d5470e34d868d0d0a2f928d9c6910d12365a81ac041206945b61618084a26b010403f48479022211a895c03d0145443613590a0a1b7049c0cb50d787c207aa85cd50905c141862a085ad2b69416e10883cb283541662c981b0a0a75424923504b8e7a1ab281fc31d255140a60fb9028a06b0af403e501f88a214cc24d501b807a01fa801c397071610fa7fdc09301223de2417cf551e9e20bc7a94fe183ea4c4c9614fd580aa0a527a3c3e30d96604a79ec7a30c213cc608b930a9e0714fc22d84b29ddf514424d8011002e4aea6e7c33326ae47e26e0c53d0db136ce27f944a95d7018c14b4ae78e6a1d5a570c68d2a352ae62a0850492eb1b244ba4a898da22b8c54488e707ca2404abb4aa38472100c21f4a8d8a0616c2544d65525ba509a53fc3ab048210fa422c10d0a5e211252bc063309d292e49b9478945b292c6d24a05863658924fdc6c923d9077e10381ae83bb077c0ee49f184164ab24f5c1d303612666034935092ff1984a044979807e04840dd8103032e61d403f49698a124e124acc383071a5e8a4a8c53308a212624a7c12103e6065a13ac2e104ea1afa4a6c3ab2b9525067a3886e9267163c90648d5adbe48e22c1c3e52efd15ee0828080892b1ca4aa7421f850e57920b7c3e7083d04a6015816f025215ec46a899d239e247c43b8915109a1ca403a8073092a05dc0be8583136e0eac5198a892d9a25fc4a8836f22760ea45468ab907ca2b9c97f841f043e0d1479e4583a39e244c8e8807700ea17343c290cd07ca1b3c49983eb308e1c6c1b7867b13f51256015816f025215ec46a80ef01d617cc4ce817702fa12542e6964f1281125646a817d02ee18dc4ce91cf122a213439e8067129e26dcc0583ab14662a24b66897f092a2a3489d8950892b473c48a88ad24f205140a08563122622dc48d882b0e522b9c97f85850b06087c2968151092a4b143f5829d068a1ebc13d82c49283098403a807300e217348668941207e42e478b89392005250603b80730c8e27c486b905b203e24e60818151007e5882499c5cd0e52406c03b807514fe187c33d48d591aa26748e78915115a412c8e7891323a201d4039894091ab03b403a807312d2601a3d9c61f1bb515ee0949631154508961d583a4825304a44998a9e8253) (ReplayFast.packedGroup 6 0x13047b3849d04ca09b47a78f53008201f43e287cd0fd221240698f5907ea587499d40d383e2084406994cb02a51306767810303e214c42608001000601049628f4f063e0c943ef8f5529da3d4a260c011020607c4260807d001a5442260c069002207c408192df25723d2c19582111eb1128607980df09aa45940454011b1ce00420aec7f31116127a008c1f101e23b3c00895072a2a3d3c9c38f53320e3d9c04983251e923d5c1c285211e9a647c083820729964b12008c4c11eca3b3c31b865b0cc2197c7b38f5d0a7600447a482091e9a040ca1a8f5b01d603946eb82ab320e0e540ae94c31e9d00462608f650cb63d9c3308f5d0a763b3c0088f63043208342908f4c80233d742bf8f670c6e07c40aa87f311164d1c250807b00220054962832b3271130676780df01e20b0c7ab8f5507160e147a483f523fa3d3224ec0f1055e196cbb18f5d1ec23d940ad8f49093a15fc7b18219041a3d34c7283f4893b03c40ad8f491eca0abc31b81f102aa1fcc916888b0f96639476784c10106001c24e53879e9e0b0415e933b9eca4cec7aa5339a6723d529a3c57f093d25669a38f528a430fd47b28ecf02063d640798dd70fbe3d3c15e8f551eae4cec7b385211eba19844ac533b81be03c432d93f906c654541ef93e28a4307c4195853b0a4215fc7b182131e96532c963c0912589148629092c7012625a60088f53094218dca8a47df87ea3d94767810301e20994ade95071eba18dc32d8f670a7650d4a628f5a87eb3b3c0818f5926763d9c1fa896905823d3ca8799450c6e3d7426087df1ec6084c7a592b50fe648b444587cb00fe001c4834969a6763d9c767810303e203cc9c38f4f00824b7c03e8f4b0f8a1f1c10987e910fa3d8c0aa92c30afe00547ae8f610cda51247818f5b12d23d7a9c3d33b1ece3b3c0818f59328a3d7426087df010a3d8c3e282130fd220be95a8f4a87eb4cec7b38ecf02063d640f880f301e23d5418e841d05860fd4964877d10d22124a1d938d07660b8c70e86e91ea619b41da8f5d105e3d2c3ef82131ec54ceec968ecf020665047a582131ec614f4c9e8f5903e203ac07280691bae4e1c1608f4f1eae09943ef950f071a0e0c7ae86670e3e04e4a618f5b2676544cc2687c4a70f3d647b1810303e24b24434933887eb040c20e82c3270e0fd2ca2c0f10cda541a3efc10303e2037c07884c10afe14e43ef831d06463d547a9994385ee0d7aca0d93d1d9e14c4c9fc127012207c495f593d9d9e0324192832b063e3d4c7ac8f55042a08447a48f4b29da3d3c02082c125bd53b620694ecb23701dc3ab80f7066264b2b74c1071331034e1368f5304ca3d3c0178029323619b406996e91eb9646e1368f5304ca3d3c01b802f005262fc7ae857f1ec63d842a493eb0f22646c9c4811ab27719b4c5f5939b1d63d62a21c4c1057618fca215937a5863d840fa817d1e9964d608b832f26fb4df47ab593382324de2c98c52b089a13c2c97c6bb1ea564b63768f54b25711344b447ef801a003c3f75929883a223c40587e310d20e2ca1d93991e920ecc7a592c531a20474c87592583ea64aa497d9291e91034e32d8f6501c6037c07080db01a63b3cc8a98de81a719b47ae865b1eca03e402084c1058202043e292eb01a652e47aa40d381a614b42988f5d0cda3d9a069c1191e9a03e43f488810c6e024cc928f5d120e005449780d306463d641cb92c31e9124be034892f111e64ae7a481f732530e5c7ac5925808219847b284c9010618dc3e292b3324a3d4433686611ece649e3758f64b24b096419082b3054164869518080b237647c07c81171d9e646c7a880e1324a3d74c9082aeb24b04647a681171d9e07d4049806901f212fc487857f226a3d8c3e287c9111e642c1928f5932474f347b35921806e038c259591f8a5614b4c8ecf5f1e063d72c8dc321281964661c38f56b22f08643c886bb314e17d2c8ac071022e03dac89cf5332230bdc1ae590f837206bac86c1f7063a223ac85c09306464b52c84c29f25460212c83c2b31eae0e2c7a854c3a5e6530a81ac0751bae40d403e8f4f00760994021803925e63d6a953d2a7045d6416a0a93f2b20763647a45901b1e63d5408682bd008202043e2888131fa3d9c2a485431ec63d7c4a8857f1e9263fe0b38f60b1fb1bbc7aa58fb822a3b3cc7982bd0082020ac7cc42b1ead63de25580e301155ba69f596e8b1eb1bbc7b358f3897e63c676798ef82f63d82c76c38b1ead63ae1c28f56b1d31344c5c401780da1f9495d8895002e13d2b0ac0932c29639e7b098e582fe3d5ac71c10d06520adcc70c4bf1c2d49fe31b831b087a1d5c03c83410fb614b4298852f1eba3d9c7b1807731c2046c9f5927f1eb110f6000800f087949fe15c863724fe4acc3e2916cb1c301dc32c8f650eae5144c6fc6f11ea96376a8a8f52b1b73d5c0b68f60b1b305a47ab58d7a92e18a21e0c3c107c6491a328c6570ca1635626793dcb1a70f8c05681eea17b17e485e5661acc2336ac68c103044d42c61ed90b0b19f33140a18b22b07716fcc1d58cd8b8a1472c65c50d0a123d7aa59c44b2965372e6e2848d1b9563262a397630cda00dc25958c7823e4b12c62c1db3185549e07d9526b18701640a6448d80ba1232c60c0610299123622a848cb17f151c25958afaa2a543c189581f80ba4d12bffc0150931))))) (q (q (q (ReplayFast.packedGroup 6 0x165c4954017833609bc0988f4b03fa63b47a88091026a04cc064802d0022375c27a86370cc619447ae8f6512423f847a988310d763d8c7af85390b2e005a7f0c0c904ba0ed496789f1903a0b4696b82d09243004415c82bb1eaa645476748318d721aec36d871f314e4c9a27ac19b04de04c47a598ed1ea204d40998035124213d47f08f5e89eb00d40cd89f1317e3d7413781311e96024406481fd31da3d440368133026a24843f2889508a201b40088dd709ea164c993871f0d7220c2993c78b0be927c60cd826f02623d2c04880c903fa63b47a8806d006a04cc09a89210fca22547b193271ebe165c27a845113e14c9e7a58fe180da1aec418c8311ea524864908f630a7227c6c5f8f5c9243375cc5f8f5d124214cc7af49218dd21adc3c5871e833709bc7b3819b02623d2c04880c903fa63b47a8806d10921f9444a87e311f600d44908f6313e2191c31e8f5d1eca3c0c2578f5f099e165c9f98f5a93e31dfc0648dc09243212401a93d71eba63b47a8864700da04c47a58091019207f43f1929f003e56941538f5304ae1bbc7a794d51ea9212629d85373239066e39d81350266375c30f871e81af199c337871e819321247b389211eba032406b811d0022375c1b989f10c6e196c36d86dd03363d9409a856f1e9217d47b184250fe6222c25e934693e3032418b8033055d212619588491eb124860649939019200d4195993b1ecd2126c7580c88ffb12fc424466592423d220cdc66530e503267a883211ea60c9c7ac80c9079627c41948f670022066c7b18791322e15bc2fa419b9ea20c847a983291ece1aec7af83271eb203241e58f4b076627c406b811d0b2e066c3fe889509ea13cc22894e1157f3d74a248f6081933d4418d8f55002200b418b89f1322a3b3c1938f59004e53e47a680f706423d4c1948f6701ae032401a80331bae491c1ac8a9d06e61e443c686db1ec604d4c5f8f49157e3d724f8cf5106423d4c18d8f55064e3d641948f6701920c5c08e80111bae15247b19327266e27c420c83731e9a106c21586b90bf260bc1cd8fe11e914cde1948f670a863d7c2a38f5d08a215247b183211ea60c9c7ac80d7023a0ecc1e58f4b0b2e066c3fe889509e94c9e19486e11ecd1e363c6975aa58f08141c38f58a54b080c0fc8f4923fb63fc7a64959806e62fc25789591ecd24be1018205125d2566c93892989a63d823efc6a523663d923edc1f5023a000ca65990f264d0056100806b04de1f6c3ef87c50f9222043f492c3001a00542908f6731923d742968907321618dcc6e47df84de375ca198f5b25e601fc25a84bf09923d747b28661095d1f6e100806b04de0004003800300824b0c7a787f30fda543c4458637120e3d743368f670a4314c419592d489433d641008f4903ee05960b28f4c893b0adc2bd43a78cb23c0a10ad7ff0849082619282ce82a74a7cad240118412004410a8f5d01e613142908f60802309bc10a8f5d00223d440a985310a5e14ac7b38f631ebe085c109845b1e923d2c1d38ecf093a4ad415d922d1eca1f2cc6a94331eb50e9e0a9852b1ebe08547ae8f610417135490f415382a6082676782151eba12847b0415384de054c0488001001a3d2c10782111e923d64b10941e82a708247a6826f02a600447a881f11bb2082c7b282bb093a1f6c7b18327063617e404287cb102247dc117429d9152157a105c2151eba082c7b386591eae3d8426983a6841709bc10a8f5d00223d4403681f101e60ca496a87c928663d6c22993c2841309bc0088f5103e20824103820b23fa3d22137c107021609ba0a9c637042a3d740a98ecf053a0fd626a8f60853b08547ae80f30961054e31b82151eba00447a881f101e6054c1fa84ad28ea114c7af8f5b012a010c7b093391331054e0088f51064e0a747ac87df02a50fd631b8f61042a3d740088f5103e2134c2668f651eb60aec0218999012a0fd210ac0111ea201b40f880f301e214b44948f49042a083c10b82091eb23d2c7b18f4d064e02442fc810b25aa036444792d1266e22849528ecf097e157c9638f61270e3d9c9c686370c7e1ba47b2877d09b23d6cc6586bb12b14e363d6849b0576112c7b284d91eb54e1e9528ecf097e00447a8806d12523d241048f4d021614b41078f4b012207c410a8f59064e4b543e492d10c8e4cee03f800709354b1e0088f5112523d2410a8f59064e08247a6810b254a3b3c25f852d1ec24cec32392c71ecd4cee3d6933985763d5c9de8f64a58f24a47a480111ea2085410b80f301e218dc31f86e91eca5aa435552a59252640a8b2c4b727c924a629680111ea207c44948f4d021645942bf8f630432084c8fecf591e96532c19392c6a2cb24a47a6852d0216243c42449298a5a00447a898ef040e08341058ecf1e963d8c7ac81070afe24a2417c539105e3d72424d8e71d9d20be29e85351ece3d7c22d93dc8fbf4a940424521a8923d6a260c61f0d7619ca24ec0111ea207c410b82191e923e447ac43f59e063d7a1ebc109020a09bec788f4c82a70854108882f1e910046c7698e70021034e33082ae80233d2476780d31e9a082c7ac820d1ec6081c7a5801102a612747b392b50a7a0cac3f8993f10d2041499c41539e9a082c7ac82071e96004407980f101d603946ec826f04da3d4c1eb83b504662bc40e488090ec9034e76780110206) (ReplayFast.packedGroup 6 0x639c767826f31c1288e25f808293131314c65844d0106206689987c48fbf26247ac47cd8f9a18dc3ef858f1ec11f3618786370d4e3d92146c2b304ae0104041828d10321f32187d8e71d9e0c3c4f84665b1ce4c9c767430f8cca1d5c008863d0c7e3d9c7ae8333061d1996c738ecf0cca01d47a882bb144626a2777d72500826482511cf570cca288c0769332944719f451149f1a64e3d42335d285055d199633286eb1ecd19963ab98e71d9e004419980f704de14a42a385431eba3d7c9a98889253e19943358ff700823d3ca8789f11ea119aec738ecf05760b047a8950f1e9d19963ab98e71d9e150c7af85471eba4d4c44587cf11124a7c2a48f630a52132413789f11ea219ac03f98e71d9e005c6eb8003008601047ad8f4f04ca530c1ca866493e3639ca218ece931310bc7a6497f9eaa3d3c196c32d3285256618f92d484130d7c1718208925f09947ea482f89ae1984a3d84b08ffb14b425b93a08fb73d747a887fd1e9e1f6cc7a47fd863601bc137852901c61bbc7b385430a923d7c7b180950ffa4a9477787e3111e18fc94f87c51eca3d844f894191d9d1f6e18d83410a863d7c2a48f630ffa0254137852931ce3b3c0209901133207e47a644bb9ece150c7af85491ec60254037826f0a5209941368f4f1ea60c6449787e3106e52e2069c95901a50e7699385451eaa12cc01b90d331e900567ab839d002a3d521cec3230596024cc92810300ea01a400b801106820e7416182bd1eae3d947a7992904ca14a43ed897f00fe12ec7ad8063105d25fe2948075002e00ec0218f5b105f613c4bf8f5f0a663d723edc41d0f8a1f6c43183b3287512ee25a84bb105e3d747b1866127a91f6e00b80110f8a1f2c431881127326344c878f4a873b64947aa83d7002e0044c758f59083a26241ce8f5707160e341c18f49206a1f6ca8849899eb23d4c04c8f4b2e0e0ed44c4439db24a0f5c00b83b306de50ec43288690f924b2481a839d1e914c9e7ab801587160e141c683831e9200547ac493586361f2440f8934a4ff0adc18d83d700d218dc21e888f24fe14c48fecf650cb23d9a7f0c33d0cb656624f3c45331a91fc6366835e8fdf3d341cccf6102fa3d5a065c6cb062903260fc9504802f032c7ae852d04de032c7ae80171e923d843f78f5107323d8c4f38f4b023a03240fa82011e9a3d64c77860123fa3b3c4b48f671ebe191c2288907110e48b4c9b8f568193005c7a480c9023a3f843f880171e92032408e92c501963d743f78f510c8e1b3c1cc8f6313ce3d2c013802d0022024c04a83c31ea63d7c2a085ad01ee4dd435e96948fe31fbc7a883991ec6279c7a580cb1eba004407a87f1012602547a98f5f067216b47b385f50d7a191cb4a83c28fe3005c3f88f48a57f024c14cc2992b491fbe13780171e92032408e87ef1d9e63bc7a681f5257e3f867b38fe125894afec9a98fc8fdf005c7a4826f019204743f792bf040264e28fec5490f224e224b4c54131211fbe0658f5d097e0e647b189e71e9600d4008809500023d7c03f85410b5a14143e785ed0a0e22a42fb855e87331fbc7a88969002e3d2410180cb1eba15fc4f38f4b027204dc064811d1bae09bc0ab8093012a3d4c7af86bd07321c7a4b4cf5901963d7408e80171e9210943f9888b0fda1fbc7a882030afe01ac064826f02ae642c4b447ef81963d748fe8f670c8e005c7a482030afe032408e826f0fde055a8fec0171e92080c0658f5d0afe032408e826f02ae3f8604980951ea61aec7af49e7802e3d240fd809101963d74064811d04de279a494d3cd1ec521263c893748fe3047406492c487eb038c25542d18dde648a0b2c3cb1ea5032e06585451ec6005c7a48529040609bc08e80c90a7e3d7c04a92c4819700d42558849245a1f2c1fa8ecf01963d441688f551ec2133426981651eb513d64bf8f6485a300cc168832f09e9032e1fa8ecf109248b43e587f1253e12d4064893512523d5406582d0925312d406489f1057624a47b249f19256020249ac2b7093a24ae002829e9093005c7a4884901aa07ec7a5813702720b447aa80351bae12cc33198f49093005c7a48831823a4b0a168c0171e9201ac064803510620cbc198832d1ea23d647a9820101260b4413792d49063005c7a480c9023a00d4013802d0022375c07b991501f204647678f4d03ea4b0c962922d012200043e58f4b00fe04dc09c84b5099224d47b244f58a623d9c33682ae85a3207c9d795a482cb131c7b24017802e05947b3833d1ea20b4419c8f5306663d5494b82b731b23b3a168c01702ca3d9c19e8f5102623d2c19f8f5906723d4c1da825d019227c20b2c4f5002e04c47a58091026a04cc0648dd70dde3d54196832f1ea63d44168881d02ca18dc96798d91d9e0aec7b2883124523d72418cf5100da14ec3ee810323f9059616880170dde3d541978f5100da04c47a584f50122032442487dd31b23d5c767810302c90b460988f4b002e1bbc7aa83311eb20cb47a983b5065e3d4412e80c905a113d600b80f501c204c47a58135026600d4013802d03fe07cc0fe8f631e9a3d649f598ef29f20cec7b38ecf1eaa3d4427a98e31eb913d60088dd732363d9491484b283373d7c31b8f02802f005cc8c8f58802f63b47a8806d02623d2c04880c903fa066c13780170a52151c2a485430fca3d747b18f5f112a)) (q (ReplayFast.packedGroup 6 0x636c7a498e71d9e0e6400a80f901aa3d3c0208003064e3d6418d8f5508560c847a98013002e00441ae82f925be3d2c1e594fd2b8a4a2206ac003064e3d6418d8f5508560c84c8940138006639c76780131ea20c6c193832105663d547ac8f531e9e3d5c21599108027000cc738ecf31d63d6418e93271ea900167aa8003063a3d6418d98eb1ea1000e001852d1eba0354c6d8f49002a03e407180e101b6639c76780051ea214c42958f671ebe116c411892127823d92002c52d1eba639c767852f0a623d8c7b3866d0739000e0018f5131d6004a001c01331b63d2400a80f931ce3b3c0348dd902ca106c00187c50f9608244088f4d03ea634444780912961000e001801501f2639c767807d054200040024209885a3d5a0b2c2091eaa000c00998db1e92005407098e71d9e0044137800503f6080c7a58f6305421f1495982d11eba638c7b3879108324a5c0b242d1b1b63d241018f6300261bc437791fd05a10a8600a98db1e9207d47a682031ec603e4c738ecf286602147ad98f31eba22647b0400584123d5400198db1e92005407c80e331ce3b3c034888f25aa4ae480e87c5103e001404282a1096a124c31b84b11eb909bec6d8f49002a03e4c738ecf019e208a104c00331b63d2400a80f931ce3b3c08c8f4d03ea208a001d8db1e92005407c98e71d9e01a415b82b31eaa3d3c08c8f4d03ea082444787c504de000c9624209b1b63d2400a81191e9a07d4104426f802a03e407198e71d9e50cc03f8f5b097e2afa009cf5900263d4413783351eb6005c0498f5304da02547af801501ba295c7a780911e96003400098db1e92038cc7386651eaa046c7b0830f0f8a1fa4a248f5d084a3d8c1c6c60112d10c3ec738ecf057a005407c80e3010263ec187433584de003400098db1e92080400a80f931ce3b3c262951100fd09bec6d8f490402005407c80e131ce3b3c034888f25aa1f14968866504de3d547ad832d098e0af47b28f4f2b7a541c7ae86370ff909bec6d8f490402639c7678069002a03e444787c501c6037406d80171bae19947aa811b1eae0e0c1c6826f1e9e010415e98fb13320c3e7ae84c909e909be13294c28027636c7a48f590402005407c80e331ce3b3c0348f91281a0aec15b8f4f1eca3d54104888f25aa4b143e2881f0006004ca19807f054e3d6c25f863728123d72104c01531b63d2407c98e71d9e024c0068f532586565c9168f5b0f9650ca0cdc3af241900561378f5d033600542a292a51ec50056187826f1eba082400a8f510636639c76782b7066a1f14959829f054a001431b8f0327623d7c4c48f5a866b09bc7ae98e71d9e082400a8f51056e0f5c19680851eb612d49dc419b861e09bc7ae8209002a3d4418d98e71d9e0adc1eb83351eb6010c2628999087a02540cd433589423d4c04d830f04de3d7403b8209002a3d4418d98e71d9e0adc1eb80690022114c19a92d5012a3d7c29f80f706723d9c25d8637087a12d490f44bb84de3d7404a8f5f0a7e00547a89409078618f47b2433584de3d7419a84ab04de3d74104854731e91286187826f1eba082400a8f510636639c76782b707ae01a4049961525aa18dc3e4832d1eb6114c19a95bf31e90cd6c738ecf041200547a884b512690cb602184c501050c3e7b0830f0a5e3d8a187c26f1eba22647ad98e71d9e010c06a826f1eba082400a8f51056e14ac26280831ebe1f1493f8f0284df124410480151ea20c6cc738ecf056e0f5c00898e30fb612fc2968f670f5a18dc1378f5301360ce407b80731e920c3c4a1806925aa266440f892a861f08047ac820312510a662d181b084df00547a8825d31ce3b3c25f8209002a3d4418d82b707ae6422069d2d10ff90056c738ecf01a60cd47a9833b1eb200543f740d384120d0406998df1ec9034e10480d30cb663d2069c0d31eba08241a0801131fa0abc25d959881a719840694209b1ce3b3c7aa89f11eaa1f7c03b8011041209bc298852b1ece3d7c199809d01ed09be196830f1ea60c8404998e71d9e09bc7aa87cd00d20a62196cf571eaa4fb42504209861e3d4c12e832131ce3b3c7ab826f1eaa1f7c03480f50a5215142a38f631ece082496382031e91082604987e3106e0822187d8e71d9e0c3c159897e861f09bc7aa87df00ee1f340088f57061e221419685290a8a14fc2a38f4f1ec63d7c7b38257012a570c194929f135a4aea187cf5704de3d543ef80770f9a0c3c7b298e71d9e01a40088f5301260c84967881f253e3f8449180f70a5215143f18f63135b4b1cad68f489247027449189ac9fc33d4c049826f31ce3b3c034833306623d9c7ac84a10a41248e32986590d8d0cb61968f548fbf4b247ae87cd0022248c7af8fe11ea6026c44293611ea24cdc0398f4931ce3b3c3ef8931064e44ca3efc1f504021f7a7f0cf5d0f9a639c76789231ebe4d4c444929f1fc256947a84fe18596248c964830f1eca004492d8fe10d8d248e7ae852d31ce3b3c13792c900d2004404e93611ea240d499b8f5306c64dbc7ab83311ece3d642508922a66f0044aeb8884a06b4b24008809d26c23d447ae87cd206a3d9cc97852d31ce3b3c13780691eae10ac7ac84a132164cce40f95a4a06b14b4c738ecf04de01a4194903505663d3c7ab843908563d347ac81f7065a3d4c491d90b103e248a964c0f526f944cec7c8f58a06b) (q (ReplayFast.packedGroup 6 0x211c11754cb8a1614ac40d54c587d61d7c492920b25ca1becc2e54c38ec658aa861c695170d42065f6835119bd41e682890390c564122813c6f10dd6430a80ec71b20393bce0a1952a921b42048369079204e24347794b3d967a5b3469754b3964a3694c67524fa49e070aa58c6bd0e3d524e1938323222551ce0dd983ea8e3357cb668b5aa887142ca93543b826e06d2a19cd691b114ec60f993b0a287187c8a1499986e626624bcc1f312f14d4639696e09e6f12f479b4f8d87b63e328b6c09326a10416082916ca84b0f84b34541f856e540a778c5331de1506628499308107132404153758e1a4dd24c4c3af131145962969164a6c7025c9b151198c3e446280dc0fb203503960729778a45f00f4917540d8b165ea24a7c1bb129d2a8e1d58aa2a80f1df4b074025806200929e0c5c1278137660e58dd89ff7023c7fd41b7841e06da9fdc54130c14fe61ee986ca7db1d84be653e98e66596a012c01d00494f762e09370a78716fcb6953c18f4e567a9ded21f0a4544be088912e904716b4411526f80be49ba9d8c0fd31494ebe29a85090bf24fccbf1892ca2570b9c89553a186d25802041c0410582020a218c211299d0a66109812b03aa0a62214c42908621dea9ccc7152c454dd6389871b17c91a0630a868126e94e562848598a71b1c9cc4653878c2a13d433f969712d14e0e38e87152eb216ac91e537d901e1fb40a84f538f423d4a7f4c6cd079a3fa41bb5375a50248fa9b0c329054d4d1e35095729e930f847a45339875a59f299bc6d112765782993c72d07d64c64aef9262a5e31e9c2e18610a5db55bc39f52df8b824e52964c18f2f294b1ea6e873ea5771594a9c859b254b04f4bdf52938d9a5232940d6970c5949fe350973ca4b7050c2bc41c38286070a8fec4850916017490b50bb85125792236c62f2a9642ea0efc36f026e077a09fc2b104ae01b4023808f103a11b43e987af27060db409f925e964b331c0a18b24a3bb02848ee82f493d70d344f551438db650e436391398d963872899c6c50d7e444619c86e8a217024c97650ed80c2122a85dc36906f92b8eb6e8ae2a16b5b74a135035850e5b74a9d501d87460e9419d866a93574a044d597a49fff1d343bd4f539ea61e5a7f0c7632cce5e3ca694faf87fe3d4cbac4f91850e3d727b2c7a107b257027b1c35116c93d76484876511c221547ae4f61851254627aed8870c5d3d6e30986f72aa61b027acc28716d51ede03787b69913085c2f9490387d61e1247fcfff216a3e6481d910b0a163b5a32bc4db0909089632b87670f223d6c2a4822526e212ea112c6570e1a1c2c3b387210ede08947ac8f5b1ec20cfc10c87911eba4f341f080990f22086419f854926ea16b40d393e9075611241ab86ad1c3a51c401b97508f0f1a3c3468d248caf08947ac833f04321e447ad8f5d1ec20f840c6809907ca152436785c707f24af425d87a7279a1ceca12871f06ce0e441c084490682045c1ab86110cae0d041fc83e50fee19f447f92930f0d23fe37989011206216448b83bb191258b46514657aae20a4432b97ab0de6240447f885923a21e1c1dd8b868caf0a44bd595fd0b16580c3468ba6844b08643c885490be64f347b08f6300ea01cc32b8f650e2208927b2cf610f4e0cfc10c87911eb63d741f080dd28e61b2c7b295609ecf158c39487c09ecb0cfc10c87911eb63d747b185490bea16ac1c086509ec74f3403b80750f220cfc2a4873b1fe93d8619f82190f223d6c7ae85490832069c2fa490f8a5a243a7afc1f504513d760f590d72bc53d6e2df85c32c313d663c88219067e15249f594cf01324fec86b953d0b7e4bc2770c3691dc13d4e3d08443088251443ca4bab9ea62eac5d84f57813e0b9c8754f5588be12aa5d5cbab1ea611c45d14f53abf62eaa7a8c11101813d3e27f8be3248a153438d8f4d80ba4f6a7a5c7a72b253d261d595249e8b14d4a6b4f1783d601640f44efb91c61bf43164ef98d965aaa767c12b0361376609582070361375e02c80bc97cb117c25746999ad23652343c6990cfe1a1c5d14699974a1a3c5f2426f8d3209ba5f1c6c92bed2f1e01b82e106722c1a55fc62708791edea59853b0f6d27c61e592bc93d71a4436895af2c5126b636582db07b60c4a15ac9ad056a3be42fc90e705763c3215acefb05820ad42fc8f16935b26b485a85f9222126b64d682b3217617e489c49ad9e0a17e47a24999ad9e515c1fc81312a2a0ea24c4c58f0e6a1d6a4bfc15b06de59ea4b4c4770c59256637e91e292871dac29349298e52359c34a8928926b0f8c0f4492b8dea58aa494c729178d248e04e854129e50be617c8fbb1f320b947d749218ed21ddc220483787b2110a411c2132f4d1fbe38a871d07451f7e86986c08fb71e9c1f094928f9b151425d47ad8286574c2bc466585da4e3c1bc44f58ac611dc2b944c7850e2f8a25dc2190be5128636582db0d8910f627f93fe885b1b34c0c442b8e361c4c1d043d78a5e0814447439d867e53da1ccc12b13d50cd60848958861f0f8422242f985f2450c17490f685f30bac17390ec85a31dacc3142a18216501a137d5cd2b65082602e984e82cb1ba42a186c481ab005c0014015812e0f7400a401782260beca774015816a61b2009c4f9000b1b24a1c4003800a000c3328f5080230f2ca7e9471251216fcc6940039eae) (ReplayFast.packedGroup 6 0x234e4698eeb027a1d2cb53968d1475234e0398075073e0f9410d80ef0e965a9c130948b14811e0612194d48e9701d40399399159a5c34c11920d0b1e01cc03a9399159a5c34c1180dd0fee1d2c2e396d526de01d4038801b00520a54c1c47558c2a5e02077c98b0eaa1e04517869b01de28bc50c899d0e521cfc48988b7122a23044568a1511a6158c97f9279143a166c2c281f5021606ec9be40ef81de03b406e83630eaa282403a80710b163d02077c781145e1a6c50c87290e7e24544568a0901de419c50a807700e22552077c781145e1a6c07780eb0bda234e4ce8a2f14321ca439f8555141e245445690468f0328643c08a3314121d543a58a272fc228ac07680dd06c61cbc47785df143a1d842b386152a7623944698369128d23be03a8071003600a414a95e921ea3c3415b90e68eab262c5138755145618543c08a332bd254ec477885525ee251eae889d48eab28244a38a2f0f0228cc3ce87310d42163c3aa49478f0228cc4a38a2b21bb01dc03a90658c3e1b6cb4a505d97c61c64a3b494794321c9c342873f122a22b482e8947133941762aa85c9141e2874823ca151e2b527c91f494780ee282450c87270d0a1cfc48a88ad00e2162c78a84e28f03417450c8a090b164374517877d01de03b403b80730f02251c31b86d10dd246dc2bf9064928f175c2ec87251456251c367916a9e2b119c91f8a14928f1d0c48d87bf1412251c03b807500e2289c4c5968906a6138c23394e7211a0af478a4781a1ba28bc39287431226474403b80752bc2411c3c050dd8efa282407780ed00ee01d403997e10b1228ac374872b0da228648db9065226e15fc31f90dca08f1b3c8238a2aa1bb289c99b898aa1a3185433f862ca0cf162c504505d8efa04a2819c245300940b616f83d4a0470dbca4a5021ae1250aa1e6c71f079a42e27d7c3d907fe5da47d74ff9880e3d4a79fc6bf0d8a0ce485c4f37ac0a3cdc79f4fed8ab2155462b4fe3aa2a58ba7c3d79d083d3dd6877875321e53b06b60837b0e021c1ca5544cb8c2a1a5c2654dc98a1623f247fd15d0b8a1ddc29341df83be3fb23ddd42d0f7617049c5466f831e5202333c0992ca5077e7c381c103763dd206bc0d70cce19b48da882f215a0ab447f81171e620d7c045841b2ae20b8c1ef801f00a60e0c0ef816b02f612ac079853f0a8a19bc1fc95d7035e41746e4466f87be310422141df85c6035c255882f0cde19b48da853f0a8a077c8df81852ee20e5c8d290dd1fc646b4811850d040a428a0efc163085e09041d181df205a3724035906691ff199c336882f243e23fcbdd8c418ed21afa47fc82f0cda035c1c1919e82bb3f1c0e090ce81af05fc0b4817902e60eac1d780d7215a24bc4178f3107060c2c856921f0956151447f86092ee25c5206bc66d01ae1ddc9b440d781ae63dc043815d0cda1dd49b4415d875e0eac1c290ad02fe05a40bc81730cda24bc417815d0ed24da21c1c3830d1a580a1c1d5fd2c061a445d3415d8e1e1dec89c870f0ef656e4336866f0f2a07bc38e83d11f46182c1c1815d2c4256e429781c518825c5437890f2988343448198ff930a6080408f831d021a4b120aec60b02ba1b24620415d85c605721c1cec12b72237448a9021234652ca06bd4cb0706035ab3dc0a10005532e3b7866d26d3487ca1c4f9785ca3e5a8dac05709a2022c1fac45309a20fd2831d1ad096e46d20aed06321ba3f8ca1f902282ab05740aa4f81811e02547c052d38b521504c25509b8bf24da282ed09b230a433c7e381fb20b9273e6c68d731aba273c6cd505d809206f482e51bd976a1a4469e47d98a56142c2af87d9014d419e7f191c1234a408c8de81010656532a82fc44b00de14ec96950578ace32f2819c5f920651b9e3cf86e6a05f1c7c7b8c56f1ee13fae12185c312693dc62b680389b93415c7b8902f1fd6419c6e4905eacd31b3490754cb808a532a8b8c6f10dd645c29bed37d044d22365ba834f1729057629d815c8c9f1d8cb9b95ca8c0f1e7c30344cb91c22234475863109960acc32756678a32511ab2dc4a10a86376ab16c05b0529588e05889aca0e31d7c3b18ca2a063097419082cea0531b2c31382d90d81409681281fb03ea08048385025a04a07cc0fe9030a04b40a4812562187b60b6c99e561d8286180a44ec09b11394ba604892e8a6d314ac08580c926d1585610883c91e0d281625f8a04ab2718541439592ac1f5bcc6c756018b96172468355fb87fe34ee1ec83ce988360a47f1977118822d540508d3aa06f07e41019036abef0a045c255e385124882423c6a9108d577e3ca94510f2d574eae981e4abaf07940f785bf30a1574eae281b6ab9b018c9bb55c381260c6496a4fa98126023c7d45301a6020b228bec52322fa1472ae0cc651a422e9cad9c2871da61a0cb9455af87c60f6c58c876316b2558457f4ee1850e1a44770559f8e72177cb09400589fe0012acbcf550cf5564e3418630aadf06344a055618d223e42aa9c2130365496692c9454aa7b1b6ca1c5525822a4dcaa88c69517155416393868b0e7d540e87f91550562448a4a0c941084153de2a18504a9e70cfc20c54ed855e5454197830aa9ab006c013807129a9493e0c78143249d53860c797cb247153763f7833b27312c6e58d814318fd535e031939aa9ab05340c3484784de46621aac10906aa)))) (q (q (ReplayFast.packedGroup 6 0x2cb4111887293172534be2498586de10224a2c7610db61b3c4a296a9128e343a4a6c7390f3e10244af894d0bc64ff24afc4110dc61e52439ceed10e65e2a4a6c761129a1fdc6874955881e10224a6c79f0ec225343468d0a929b006c3b088f51956291c20486f50e7e247c43b89470d9e1e4c3ca821907ca03dc20f8341069e305436582db2c42376c36180b10c4a2ae24a3c6f50ec223d465592c706a22e7a47ac01b08121bd43b087a107b20ffcc5188f5129a177c2f285e3128e343c39c87950d9e1b6c3718d0d01ee1a1496382512c8525363b0894d1a1223d420489550e2e1c4c3c5923d10461afc36497fc92ab1d844a689471a1e23d420483ff07b21e8437a87950d9e1b6c2a48d0d0d0a4b1c1a092150889253647a84090bce0eac00d83ff31463ebc7b2963b0e2e53d416e95fa928f006c4a384089293006c4a3c3ff31464ce2343c6870d121a4468d4945ad521d8468786851a1923d620487a12d7d21c6bac87150b762512204cc670ec621c4625876118ba102462f88d98bbe54ca3c7c6db2b2110263b1887118961d8462e8701129216f462d84091df225d45f783e1161a31640a19279116a21544a3837c88131d8c633887118961e844a486c90ec2317463288d9081223d43c7879117c61c347a748d98ec6319c4388c4b0f421d8462e88d90f2a1c4c5f148d991b2086c633876310e2312c3d087010d9e1b6c63186852d26245448d884d0f7e1bcc1a0844507be2fbcbaa8b7892931d8c7f648f58b7a13fc36494770b6a47c42b781ae91b31d8c4388c4b18ce54cc4a487630ec231746338c5b0bbe317c2e38871189623d463286ff0dea1bf436786db0f22318c2fd88d9117623c42c2814f2ae20eb41cf867d313525263b18c6710e24b8462548f58ec6318434688711896319ca9987610ec6317463386f50b8e177c9218c5e91df101498a48718ec6316447a8c650e0223bc426837906f6050c5868871128f0a045bc48718ec21d8c62e85bf18ce1e743908871091e2fba477c76311de317c63388f518ca1d8462e89dd10de235c4a385c70bce17a4c418b0d129239941f2841f0ec623bc62f8c6711ea31943ce87211fda0d3c7f98bee9293006c37180f71fda13fc36480af2aa9251e3b188ef18be319c47a8c650f3a1c843b08c5d2d520f94210841f04460d3c586887117de16fc24748ef8ec623d44778c6491eb1d8c62c87630ec2317437f86f52d9a1d0c5868915115a15cc2338c6108ee5cfc62b8bef0172560a477c7610ec631742dd8c6711cb177c2c6860690e30f741f18bee90cf1d8c3b08c1507b6317216bc01b15be51f416b8f708fd7187c36d86c10ed256423edc1f7258e0cac298810b10cd1ef635391e489cf1d848f54129879606ca06ec1192c8901c630f86cb0d8e3874b57401b80e2006c1d6812901ba01c223ec67f15110986225847c81df1bd437f87c081d71e9c127844280e7462c8918647233501c607596a700e203ac00d824f04c229048e78915109a03bc775961b027a1f6c91c83f913b101c6075801b00e601c43de859104c2473c51d89150ac622b42ba813d09ce060a3dec0eb256d139e120895e893342cc2fc910084630ac46db422b9dfa17e479541878d961b02075c0eb0253006c4a6812881d703ac077c3ab0035031e11880c7045503b62c4927281bb16340c3407787ba583203ad2b30f8a1272013c127004d019e29684988053164c28240278b26065a00dc02700ee01c41d7806701de00a400d89b1134626a435284e722bd00a601383af01de019c2c581292ba2006c4d889a3135226444ca89852d921c9c30a85630ec64e8200dc0290036009c14a80ef075e03b406e807500e20d8c35282be81df009c3f583af01de21c456a89a30d360d443de8729152d21c6077887106a221c43f580ef050e107c43788d391ce2134c43953a90e3009c1d789b10fd61cec03b807521ba26dc30f91d68fd703bc03a807307ca5cc41b787eb130a0fac86e89b68fd703bc1a8807500e60f94b9880290036019c14a80ed01ba0d8c1b780ef21ba04a42c587eb050e43ca3f5c9f707d62b72033c261131e019c1438a4e80cf009c1d796a704c2263c43888d314aa541448a88e7109a0de497b836b06da2764ae88a5904c2263c345894900ee01d4039807100ce006c0148a4f052a564c8848f0f21d240ec021844b25ce1ebc3f5842491a701dc03a861f30e121c633e80ef004e0ebcb538261131e1aac1a8873b10e20de442a891f2fee1cfa438c07500e60d9c37d9342909f0f8c05c86cd06291d2e458867f10e100ae3cf979e804f009c07788d3109e29bc394807300e200ac0c0813d0252553cae889e28057086c015874a91a7009c47248718c2a5112427c8d301d7162c0c3402791a603bc0398071004e04f447a802b0302086c075874b80ea01cc038839f074a0f941b38421109e52244388279246e245c8e7899481d703bc3a588d3004e23d44ce807300e204f40c0821b11de171c09480eb01ba094c03a8a9f0b922acc2df839f273257441f285b32ade27fa477c07500e617ec47788de91eb04f42c588f48f0307e4114418780e601c43c0402781de1d2c4698947096a01cc03880270312061ca6a821b318a06e47948e911f8a5ccc48c47818f0206224a3d68d153e162c09488d52ba227fa477c87720aa1082472c74b1505) (q (ReplayFast.packedGroup 6 0x46a432286d9203d18ce23b8c6518c61a0462d437d99d6278c674428f85960a3c4ff837d0e421e743988e652d52542437186b30d72171c170877b0e3e0f8c1b385ab8b56339462b866f164d16ae06989dd0b562514319856508ee282406992c918c528260699682928b034c5958b29166624942b18a688b5716ac598437d851e27fc069837d19d6339cc2a8ce886fb0a3c1be894513ff1cdc36d975d2a792516069826f10ce25144fbccf919ee278e3938740928b11dc3e046d9adfa1b623e0c0d32d0648941448c1a86fb0b2c4a287c1128a1b2ca9e80d313ba1b2ca9e82cb06f92516365953d04de25143c3cceb0f0e33a24a2c6cb2a7a034c4a289dd9a1633c44eacd0d2fb65a0a4a2c6cb2a7a2754351826f090a251443349d581a656bc1f1938d16652516365953d01a625144afccf90f0e33da4a2c6cb08ee3aac204877b0f121afc309922312d1219e1378d1d1a361e1e393843381a61d02147c2cb07ca0a3c21987210e62414c365953d0f0e1f06672866f18ad1e1e3e08d0b0f0e33c23e0c5ab0c661e1e23b80d3124a5a0c97293cb18c516ae3378c6088670a3c19b83e50596034c2d587c105c209cc43384330f0d219ea9f876f2a7910ce19b82e10c4e09cc13786a310ce1afc3b7843290cf1e443c68e211d76165c76547c187ca16ac06986cb2a7a0df43c3cd0b19e2343423b968286fb0df4319c66f18b10df6069856502865bbc1378d1d1a361c9c1be45ab81a6339462b818f15890a3e19b828f0ede1b2c219c739217110268d791ab0b2e42921bec7c11a390a3e19b8485051e0b8413a82730f221b6c3c6872106f90a3e1f282cb01a60b6414787210f3a1dec1e08b0d28da4f2a1bec26f0d463aec7108ecb1d56165c68597db19e10a3e1f282cb01a6249497293cb18c2316462e93ed18c903be16d97190941034e3af80d301de346467d84330ec23444204895f09fe18cc2e3828f166e0df438e85ab07a20f644338cb086fb1d7c0698cfb01de347c4af8633081210cc3b08d1109fe0a3c7c68c1d166e171c3c387010dfa251430f8d230cfe050c144954d06f925166d9872109fe4ffc5f182dd079a152439986e8851f0f74147933e8f0f1d7c0698d1919f61d8468884090dfe1bd4692878724861f0410d813d028644ec59b46338ebe034c36487611a2213fc2de8a5b08125b14a3b871927fe0b7c4ec924500ba1532077c75f01a61d8468885bb19f610243808d1f0c661b2407787210f463d2c94991ed1962307459b834f02860a241be88512d8220fc23382f5013e560a077c75f0ec2034c68884091a4a1e1c57080ef027a050c1448b3729323072319c0d30ebe347c3b08d110c66341c67d8433081233b424284771b4e25143d189d507ba069c3ed97d707a61ad438e933e93ab034c3af8ced0ec234442dd84091f1a2cdc60e80a11bd23d442c68f3c928b034c37e875f0f0e251247ad859265118ce3af876101a6344468f863309fe1b24a3b856d23fa4912319c0d30ebe33ec3b08d1108121bf4676847713aa1e8c47a89b107b20f6c59b8cb1183a0d3c05082890c652756069875f19da1bd437e8d250f0e53944b4495593ba0f2c6d9443393aa08644aa84330e421d7c06987611a2210244af85bd09fe1b244ee83cb0b6e17cc38a85491e9d277636484ff087a1b0c30f93cc93ab2554204875f0ec2034c688895f138b51dc9e9871913b9257e069875f1a32155467649558fee10ca47ac0d30ebe33ec20487611a221e8c4d88b370b761c84b4f89470d9633b468f8485183a11dc0508de91ea21832219c0d30ebe349447a8d190866171c67d875f0ec2034c68884090dea5a3409e8143166e271489d44338ebe034c67d875f01a623d469287611a221024b46813d02862cdc4d8913b08661ea247cc5490be523d6069875f1a4a33ec3af876101a63444204968d027a050c59b824322751f6e1ee95d481a727543ed85df0b8e034c47a840913c625547328f8d0db623e46538b2919ea33cc6088cf7310619fc144951911ad23e606989551cca1b6c4ea840913c61f6c2f485e70e621e744af88f893532404bc548f98e021bfc4d488f91665219e37f814310cd278e3ed91d3081127762de84ff087a416c2da49d581a65cbc20448f980361024380896316562cc447c80f72bca4e1c58182792c462c9a4d4c1432a6d23e63808b3113525792069c9d50b221f6c3af89dd0c6e1cdc30f86db17c63b242428ea70a6225543ca8e9f0ed20caca1c86d9243e23e40698eb093bb09bc3518ec493b3006c7b88a8d007127563ed879f0bbe5afc20449b78d661e624d8cded27861ad456f49a985122cc24d1c71f133b006c9c849958bbe181a4c8c6ed083d263e59a8cf893170d3c5b249858db61eca4a6c5df2981251e2de9364928b25a4b4b84f490cf15d493298828fb7219c20487db10e7103c73247db8ec2343c43986f50e7e247c43b876111ea32ac5228a430ec61d7c5cf8351083e1f6c21348738ec2219c4398c150dd62512439c76108121ecc4398d0c928b219c3b088f519560b8c1a7835d1d09219e3b08409128a343c2078866928b1d8436d8d0d0d9e1a144a348678ec21b6c686886710e71a245cf4867928a1d8437186cf129a342447a8cab0812262c06f820d0426219c16d8985182a0d84bee834f1c4e088c59648678ec210241e983dd10ce) (ReplayFast.packedGroup 6 0x10240698ceb11c622bc27a8d0492bf347414bc0d3052d251636696aa8c8b16341218f3c88670f8c05c942903da13acba64297abde3402061c0c301a60a5c39884330c8a33c462c94b519de33cc2b385c925922ca4433c3e10b8a25d2322c433052e191439894b5080a5f143cdc0f101be1e1e1af8aa28cdf1b24b12464588660a5c3ce87210186034c7f986450f0e1e743908ff307be1cc40698565076219bcc2d92c88cdf006c4b1846c8c8b1c843ce8ff301a6317458685652e6910ce3de8297086619f41d7924088670a5c06185ab0cde19146858cab182a0a24069979712121b3c36484328c8b1594322879b01a62ff43e0c2891eb91e6e069876510aa1e6c7698b648f37034cbd7478f8d9254f2322c0d3195e30643e09797124a13ac36792e51cca0f9432293ca8cdf1c843ce80d31fe619bc3c3cef3165919be390879d1fe619bc36c818f0aca034c49292c925ca171cb5483e50c511b663908ff30d0f034cab08af28cdf32bcb038b310fee344c68082231355191616586c90d8516ae0698c612ac22de2276c3e529bd0a5e14b83b5876a33d2219c83f11c2471c31782cb0c261b021daccf90d2a2e6a1bec6cd01720c4a14bc0c3052e0df42048d0e86fb15940618297076a1b2406987390eca21841be84091a42187ca9e86db0d8213ac16584e70b8e1e6c1f293ca8813034cb43437d8c6e0df4ae043b581a65a1c63242979a1631841da8d1b00361b24a9e84f909d61b6c30f86c10e721594069829709ce5cec0c785c708ce2cc43cd84172506533a1dacd1d01a64e321bec0d330a90a3e09e92688187030c147837d076a339c674867f01a63e445cc43b58f7a030c147837d081211dc1da8d0d21a223b445984f519f90ed61da84098186063468580d3124a5cec92a850928a50df639887212896187c95e821329921c7a147c37d051d0a5e36d861f124a53a492a85c728a61e3c2758c40851f09bc3c3826f12be219c23b80d314125bd468640c3851e1c3c38a87190e3a0a5c3ce84ed0186512c36d953d228601c422f854527d1030e4a280d3018633d467b867f1f222e6a061c28f052e030c3228561081211dc3228573116223848688ee11749102634385aa81870a5c322828f0f3a13b4387856101a61b642198cf119ea33dc30a84091822275465389dd18221b8c35994eb05c21dec01083e1018619bc59449d58cfe5a0c28487c088670a3c2b0843308ee278c686955721a110ce14b864513aa32bc343843293ab0a3c14b879d09da1b643878ef913aa27767329789248d275637186b305c2008401989dc8c8b31843228c58852f0a5c1bec6ad06f918ce540968486fb554488c85ef22850a5e069826f06fa09bc14b895e89db1c54c2592d327f90a5e147856110ce11dc069951c851f0a3c3ba82970c66187ca9e85ef09d918ce319894599ce193e3278b988c6718cc3deccf51736193e06995608c6718cc23b864f1a1a434447688b3247e33f2327c3b50c65191623b8c5d0c8a318a319c687051e0a5c63085ab886632bc3de85ab076249022d5c01b14a61cc43bc875308db10147a9443397460d443274297851e1dc43b58775052e1cdc30f86db2a7a1e542f7955c852f034c137837d04de0a3c4af86a304de1214069886708ee429421984770c66063c504829688675a0c68642979666170c2aa8d14851f034c14784eb0bde10cc390879d0e625db428284630e3e0d9c276829719ca315c6708ce719d2159433f86150b56303c3e08ca513ee1dec1f08b270512050c23647c1af2e5e8427345ab99ce33a430a8ce519c2159439080d30d961dec1f18b2723ce050cac544ed8e421cc438f86db2d5e0e447324297aeda14142318023006e1e7439085ab09da33c462c8cf519ee19fc30a840918220a5c3588e6507ca1f049708ca68f83034ca6f4297982233d406986c10ef61b3cbcb8ca707c22ca406182970cdf02840c7954888131c84365877b07c61022276c0d309da275468544ed8cde11dc2b2879d0f821c84365877b07c613b2337c5652eda141401180350f3a1c844a28c190cde32bc4ee89f78d624b824eecc190ef60f845989607029a030cb3d49458e42034c365877b07c6581c93445abaeda141401b879d0e420b2c35d86b51cca5b543bd92470b8e0f8c2d54645a1a223b4459912c88670a3c2f7864519d6339c34684330e4e25146744645851e17bc32289458d5a5542322c0d313ba09bc06989f710ce0ed623b973a851f0a3c1db83b50f3a191436c8ce519c2303c674894519ce034c48488e12c522eaa36cc3b70f3a191406989dd076e1b644f18c1119ee034c48488e13179278e23b894581a65bd23e0c6870f811b6639883b719ea30643378caf296a1b1e2aa8d128d031b84b6a466f8d0e034c46e8901124e22cc2b2978b0d9e5b542e38d0109ce142491f46458e42034c36586c50ef6184c1f1840919ca315c6708ce719d2338c2b283690e5e559a204c4091a1633c467e97db0ac613b2204c0d30812191462c8cf719de24941b485672cc519162b2847709db034c5048b33028652aa204c0d318c233d468d8d010aca0da4b5043b5851e0edc069826f06fa0edc24280d3076a27721dbc61f0db61b1a1dac0d304de1a8c43389f70efa034c2b28477229a102485291ab09da18cc1da83b723421e4436391b10c26189419292a13082))) (q (ReplayFast.packedGroup 6 0xeea4d2c3eb1321012e0258acc93430aacc3847b58a92283a24ac40514a9113e2e68b0c80972a8c34d8bcb0d362e0c1b48763134a268434291cf092a245442692f7177e012c8e78915115a1ca42b18141247e242c227825b0f692a8e34d8aa3164e0fe459496ce964f2a8c34d8b930d362cac5938be896570f742079745165301dc0c68bd528b62f2a593c36f0d3626446d283e5122a01dc38488c117aa06345e596ad315926466d2891f10ee26443c14b1d8ec257ba586c8dd14952c0e3af928c95bf056401c4add880603da56ac563028654d2559c5cd21992a8e5518ab2959b1a6c5ee4ac58d362bea559c69b177d2a8e34d96cd15f52a7e1ed95dc952f0fec4f14a8d8b821842544c5030d7d2a0e1f18a81817217140f54a6f8f4e09241874a6984924bc2219c5c50865296e36e86df01ed296636e95bb0a7e50e2110c221287108ee2f2823a94af56542cf4a558e720eac50e4a53aefe03da527c0e1241129360cf83569493508c2214a47948e142c2848fbe948f45fc2868fc29487410481c82bd1dd129063778f1a947f0f741b7840f2fba5f5cbe249ab84f204f4204499985122d924c7c4150dcd1e3e27f878e913b258c1d244099c2a5b5c427437d87c60df21dad3810619070e38c871d2b2d030e1da81c31292030a1dac409076921c643887392d9e54cc4cc85e50361102606181c30812227406989ab1a0a158c4c79268913b0ffc1ec87a113f6090498a8711088a34ec00b86ad070645740bb8ec28813102406181c3049e0eacb1d48718bbe21c21ddc5c30775006e00d889c8ccf006c3334a3b803640ba51cc01b1ee128ce00d8fae945f006c9374a2b8036577a513c01b2cf910c600d8430943b006c7a94a1980363fa2491c01b1245005600d80148413006c1044a158036295a1cec01b0739283e00d97569413006cc4f49ff803660da2f8c01b0be127de00d91c293c7006cbb7435780360d5a203c01b080d275600d94509363006c9fc4233803608ca4cac01b309d0fee00d83fa92c7006cc13495f803656721bbc01b06ed239600d976a9173006cac3488580362212439c01b29e91f6e00d94ce8f7b006ca7146d9803653e2343c01b289d184e00d948685e3006c9f540f7803603da01cc01b0071072693297a483871ef406981c30392070c65782f10f3a1c8406180d313f6329423b96511711070e0e1861305e21e7406186d90d0e1f6c11180d329a6171cb5f47db81a655845d046d9838622e2363c2232bd5184e3fb82f088db0f6c23641c385e21c84061879d0db227ec36383dd01a61f6c49387651166210c0e18613181d070e06984772d06070c36d88728fb70bc439080c30f3a1b644fd86c701a61b2c3ed88e52ac22e62472c4770aaa5cec68446c78e42030c3ce89fb0d8d1b6617880c307ba1b64c0948d98bbe26c236cc40f2e821acc732464f933a376a309c2892e8510264af84090b5733ac2aa8d1688db0b6cba042f185e2257a211c2892c390bc617880d3084655845d344238e52034ca3242f181a60bc21ddc01b0f3e5faa178d6871a090a3e0a188d48443487c33d41c399d213d468140c38f7a030c4b1828f038608842de894501a60bc4920867d0776238c47488af0846491423391ba88472c0cb2f8c128777088445c42f192c60eb40e142218036258c061828f03860f8439883ad241a4904aaf846c8387184c06981c30393249c4598b1d028649e465441c392c61b64920867d0776184c14785ab0a0e030c06981c3124e22cc0e48221069e3f841118f15165508864b1828f0a0e16ac1dd86130db2490433e81c303922c0c1118f631fc107260698765108623744378a49149a305c597834f2f2e1b3c2988e6507ca33fc211856304420874934855f214622841788325111d070e4b183bb0c260a3c2d5850701a60b8c45c8765124e202445988d90c9e2cac51f822329a6050c92d8fe1038615742a781ff039211ec1a4881a8c9f258c3ce828f0c2622e406989271166193c93c48d981a633fc59781432d7922e606996072d7a340236cc3af12c5193e0a186d88c27258c3ce828f0b56030c309864f0e423fcc5fe80d32bc5193e1dd89630b560a3c3ce87211fe6030c30980d31172171c32795e32f59193e06988dd11ae240432783e51cca1b3cbcb86f3182e10742fd464f81a6193a45cc0d32d520f94327d4df1ec6572a309c0d3124e22cc78a8d008777258c061828f0b7a2392147c7bd0c9e0eec4b180c301a623642f386c70762490433e861319c6158c1479735164d0a3e00d8a390e621e7406985bf07c209047fc844902260a3c0f74613950222e423b85c70e621c842aa899519fe22c4470896921a2184ca868d150db6124473296af2aba4b4c8a146c78d8e339a46cd5330775193e1dd88d9018515e6a0d85b48777030c1dd85df0af2275406183bb0bbe034c47188af0c9e265627a855519fd0eee4b180c3132a0eec2bccce10aaa33ca1ddc0c312c626541dd8ca50aaa32b21ddc0c30b56258c4ea899513c6338c069892525ca238c45796a907ca11dca8e85790ac21c1c1dd818d0b6616fc992855503762cba4f1c0d311c622bc27a864e93ab258c0618ce70d8e26562c6899492c7030c4b189ab13a92776366923293ab33e406988e3115e3c5468249ab8812257a4cac5bb1329258e4af80d312c65a1c67c496392be) (q (ReplayFast.packedGroup 6 0xfe4b67962f0e3e196c2d786bea1bb1e9c20292e1134a17941288f3c943b101439c8a1c888f388422350d98286562cb1a873ea173050c88350b38ec62e1a852c763162115e627f8be30b7a1284899854901e615e21aac31d083a0d52835c4ff17c63be48be506789b21642831d51505520ed2544ca5b151141064da84e501852236820888ca0bb1ca497647eb8c3e19bc30f871f0fd64b4c1db505b882e2b32818d29725b240c2110c61f044141061a8904096df2d9c2aa8b6ea0af3c0cc5f86c2a0ab1a446214f3d8dc61b8407b4b7b96fa2e0c79e8b7aa08f2f0c3488d5c86cb016c1b25041869a302a81dcb850d2232723c4c4ff0b7a36cc2da87190f122f8a81cc477301138f671e91dea0674d74c8a502f9b1a2d641118cda97eb1d843b18bf4a0330d349634ff99aae11dc69c4fef8d1e341a7f4d5ab0a493f862b284e69fa35f044714fafacc2366a7c4cd7324f2357211dc58b04751e66c28928904261e627c0c6c10d86189428241b3836608441098796944701045114f77a5e63f427b8c5430af12f1e4ce8bc700712a266f4809b133a2a2401c4f65809658aa7b1c6150c993d5e2a49132936f26dc1e74d898ebe1d846c44f538b8e1b3c82e4f5188ee5a644b44f4f8c3e533470e86728c271ea430981ea9e9b02dc01c46af8c4e2674357809b1bd115b60d385bf0ada140c2db4bc7978e3bca77cc0e101c61ba2357c99d0d721abc0738ef89e971d7c9604d518ebe1d846a84f43a0c6130c25e91a68947116c25191329e83625c18644658e361c7490f8465095d3cf634686329e6f1b249ff8e170d7d16ae8e285aa9e6b1b249074f338f461d6278ac7610ec63242787c7610ec63232786d31f1b093c0619f81649df71b449464ef98c4a37a491386e89de713f49ff4eef8a821b0a270c5ef09c135a63b18c9e8d3335a434c94330b9235ea775c097013a147a050c0a105e93b8e25f90d89d9348ec9a08da69d8b00d42454baf8ab2154c5d74ea79d4e2e826d3cda7098613147a14eb18b8a1212632c2b318c93a9e2e68ba89d0b3a14789463d9d4e18f431f91909d4f447c31d91289d3f46142868fc69d0b12fc88f4e2782ca1b02710c11930fd385e19c82e09bdb37a48fc81650c4a489a6f4c6c10d8602744ce4da7a35a132479a4d258cda53c2691c57f121d347e8728f9d05d2444a32ec65d1ea9346eb238bc49a331434a934d17807e00f40014d15820608ba4dac9b51e6d119623285b89a1f60ac6874d0b9a163b8a688d17123821bbc8b74d0f9e5a12fc8c74d0da7aa53c4b6a4d0babea4062684c4752e965972232d3d508c9341e48488e108ea18b4381951c9a0b3c14b3f8f0090d721ac39f4d03881e567a4a6c739129933fec349473247133f639f8cfb922a245c4738efa99f342b418a4cf78ec61d02219d539225a04f42194cf18136025c1894cefa15a3c4a676c467290533ae856920306293186bf28c60929702e44a54ce989be134c26c8f1b22a2624c8a74c03869a300a06ec84f01ba0df2673d479191906a6a418995085900b601681a8847b16ec11e42d7aaca0b5a672c3df206532b63958cac99c703ec89549598dea2562633c4b518cd08b6085822c921f040c4874129842204a2322c5c30c8903be1ed80ee99c3030c68f45e58f3e179265dc0911f0132c63b192c8943301a495c43c5878a2862008c211002132be2a4991692771a4449d4cad8d224cda655c3411ead32a6084990c854307e41504c7f85663bba633c4c9308d31961948e16845b07e41164c638ec64882504d8a11411278ebb489e283871c540e14065816a01923dec91f10ee246c3df834f2aee5e2a209c41308221ef2630d057197510ce233843298bb0f740f74c5b8ed21db4186436586020d9262cc5670ba64b2262bc58b0f4e4c22625c7a7049e4f72620c24f03152cd6b568b34983b068c01c48e5835623942da871d270923960d585b683530f6c01a801f13c6239416981a901ed17867f78f771f1241aa11ec23d0bc12a5e1ec8a9697df2fbc18649b5936a12f42618f32983705c40bb8442983362fc9eb879298235454608425186ae09441ef8444982f04d41d14c1580b6017c0f74607846607ba11dc23b0bc6181a609ca390b613046157832f061910de21b860c8bc3178430647dfaa2a1f7a607c76318fd2ff610894f297df5b2c1884ba581c603cc12945e58e72105c2f287969747130ca8e4b9f965a45f25b2c5bb0ef52cdea8a9507061919ae3f7866a966b583c6be4b33846a110a13ac2750d852cc6c018bbc965f0f84ae24b2d81be5e12595c05d03dd2ca6a508936964f018c1894b0d8b621dc438f4acd882a03da562c40b081a03da2a6c4532e9d02ae2de854d0b6202ac51c467584364caa310c6750ce615143104aa3861a58b41884a698b9a30c2529c51d1e9a148a34fc69f14a5295600f80b32bad294e3498be8941f428c17a404b8d1a012a4d2d5330a924b824c8c549066603da477c36f07f25a44b674837875623ba1cec24d07391206240851c8477162c3cf823b14a51a6e1fc883680971a6c5e5804b0d362b1470f8bbe86e70dccc3d498fa5ee519c98c404b8e7a46cc025873d0eae1a6c1c1899117d2263c1dd49919322012c39e83830b1629a24c8c69b17962e4c34d8bbf0d3626948e7899117060f941b783dd00ee52445ea43bb8b16) (ReplayFast.packedGroup 6 0x16d2904ca1d0ef2315a900c35d2401480e1438beaa4030e0c35690f6a3fb1a4457f51f597da1a0c6ce51f1927e1e126c4cd6102862d722f0c5e10e7623ba413d0712fa63622163c827069a5ddc17a93c728061f5499982c695ab1d7c3808d7b1ac62b545af51ef82862f0a8f5cc2d02862c2a8f3c5c7196134261438d08a3cb54743819516a3c302c408d51d787be2872859c75f2165471e0e082f4a38b1954564466b8e6a1c84335839ea3871da43bb8448a383501c9314b3387c2100c59951bf9fde11d48dd469b86de0fe4c4a869a9c970f841208e4a981f1d7c6074b2996524d428d2c36f152118b68d2862ca36f1cbc36891b6a3771bf437f80d32df21a3c94051a58dfe469447651b78b9a3d2a8dacd4308ee358a8d8d47717c610f46d98b2d0426006a8d7c5e701ed46b6364947709fe3d5a8d5ca5b299946a61b092012fe9469e16c85b495bf026c04b831092c71cec4b1984907460aac56f51a591665be28d1c3e524d94686b6f86c50dba612a874c0f5067e43a277dc75f1df5467e1fc962ea2fb007c0d281492ef945c602b848aa2d7213442c8628a02f171405a9016a20f011c86ec0fd27bd435e36492170d7e4ffc057801aa187068c1ea50a58e3226740d28db29eaf3d5c35f48f989fa00e206ec0b907c61b242e280dd06fa213c70a81eb05aa0b6409583632aaa56a429347898f1223e27a9c1a31bd123e61ee8e1f0e3223e23c4c6c90b8a0f743c496d11c3d1e260d387888b6b16fc9e885b49e8319ec2698672894b179cc4544a3894a128a3dac5c50d9a54c41f087a12cda277438887b523de47d405c8e1521ae04ac7a0985117c61e44a3b47b58f420f841ff97dd2ebe5d643da87949e8359b43cb8213251216b42914a4d949a5882779cdcd123237ba725c14b2f85387e27f933e91f3171427f8be327a6239447c4d698bf25c52694c0372cdd2fe6bfc83fa8c5348e4952862893632fe44d84d278522094268dd1e12b1d340e47b8f532c2d33f6233863099ef0a248ef44138d920f6c16d89ad016e02c43db809706ee278cb5a84131e7a13e43614c2784f22dba60fc0b709152fe616f89e297eb1d848524bf391ba54641448bf485a70b4c07b4bb3816e120cac14bb18d9e1eca31cd30b0c7255f2495c4ff094203bc38c892a96735c4c5f94b2197c651dc367981c959b11d48964a058f7a28146948b388f7b28143de8acd1642387c2aa8d52964315545a84acd940a2ec45a247bd940a2c84025902b17662ec4394873f0e821d843b18acd0f3e1ce45fc8f0f167a1ef461c4bf98096281468190c29763012c5d84bb38096591c5a28b5b0e521d043b08763169a340c58a4bb193b22e0e0a18d449643012c1288a05164243646604b7b8ebe35a259ec36f16dd2b36b2390d91abd178e3cf85e50e723cf43c995b10bc62b322bbc4770aed28165b4804b2c622cf45bd836f081e2a445024b7b96d22dea502ca052e2627640a18c1e96f7012c5bd89d9028631a43b187410e52349a5bdd4c3161d2dbe548927b1dc92da602597130d2a2dec5b7840f06de1bdc23b8a9116d12dee34a804b0dee11dc02594c316f927fe30f89fe96df1a5402586f708ee346a5a3c5930bdd2c1616583b88def33f437b86f52a2d29563af88e2940b5c4c58249d9a20e1bd4380927c8fd71cdc3f54929856e24a2337c61f0cdd08f63d3823c8f6f1894779444f8e5a113a21bc7a7086d181ebb386068157036c05544b989721eda4e2c3e314a925563b196828b6b16d44ec407180e250e2495c955138924a62968a04878b02641e24251984e012c41b825090e31b2c83493bf06ad0946613887125c2094449483fd168e1d0439386db17be15545d94929984e24a443842518d2a0942494c3df0d96437404d801d1e810946613887104a20ff449587410ec6325437cc55518dd0946a9985c7134a4b8420287a10bca567c1288f0f0e821be43948929190632c45a24251b152515c128801a968f1d8c5bd490585b63e34b244871920a21c434a971316dd21c66138405120a567c4388b472e262dac5fa97e6968f1a54482cc27168e4b845fc890517ba15545d849058d9e2e0c37a890518c65c54140855518452e0e39e8b830db61a925c1ccf717052fe61ec98ab09292e0e7258b82920b2fe41a68904968f309c8b58b469c972fe41408e4b2a812d1e202959f00563c3c5a3516b984e21c61ff887100571b6c01550c3962a436463d4c27809645acb238c27218645be3b19686984f0ff4613516bac8e309c8b7916b28e145bea618c9ea2d71b2c77289ad284a025c0598a4d07f6596c38d899d03465252694d6cd1a51457e3d3824f229b0eac34d4a4d85b603bcb918a9f0a86293289ec6cb05b6376c8588a5b1c4d44de3568e96984f58c489b804b2e26309a89cc1432bb544deb188be9188a0a04a2f4c2f8df624044269754984f309c3198c2e95d32ba4a54512b9c92397c1598dd28b6b026404e85b4a2130f84aea510187ba5d02609c995182542e691a801aa0c702cc89e4fe3a0c630423ecc1010fb12cae0a58b2a8c731b3c31c4d478e720f6c2078fe32e812d1e3a087290e4e2d1c85c8d46a1eb4b4c35f501d81ea4a1a768c3e10756090422447b98e3240722f0d4572d9e545487a41df83be1ee476897650bc143d6b47839ea1d312ac33d42a98552389a873c73b06de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5c2d585a719ba311c1a78d9707ba1e246c397ed0ec233dc8fb876505960f9442a96f08df70f944f145ab8bc232842d587611b0e0f160d39022877758649fd86c285af178465082d707ca0f741dd8d9d06de0f440c686fb1b0e1d8449292552e3e0f142cd43bb85ae1bec6c385e119420f74572879f1aee159c1b797450e725afc0c6975f0b8e166c46188af1ac2365cb2e83bb1a411bee1f285e100ee328216bc5a719ba170c2f08ca107ba1e6c6c381a7104e537c6239325043644ec78b813d05ae497c37d85c70bbe482c6ce48278bc232843af88d91b391e6e3b085a719ba47dc1a88bea8c531d8c49293250eca4b9410d88550c510f162e98d7681df0f7c54882db153e03bc7c687b70e2e0f4ca5e854313ee47e41e2475587be1b2c16d8a9f01de3e34b1f85431df247e45f74689831a54a22f0c7630b57365cab08bea8b4f365c0558ca12406318a2d2c5cd3105138e08192aa88c34f9c52d44478b5a2ae2215c7270eaa5b221fec09327e90fe677184bd09923bfa1f9d21b04490e3e2c985ea86bf164442342c78efe3652075cf570b6102ae075804b01560ff434d86a505220b1c1d59102858f02ac1ec945705be0dbc92183f92c960f6422380eb07fa0a44128869b01561a9416393650f421b24a2b82df06de47ccb6783f902620d7c38a8713071e46b42f084611c9623e21afc0ab07b2515c16f836f24865c22163c0eb04a2012c1ec945705be0dbc055924305ba47cc1fe96cf07f21d9c3858ea11cbe4bfc1d48327058e219440f8a7721ae44ac8198e7e858f012c1fc8ea10e1a1c3c364945705ba5b3c1d9841b07e20fcc10281f70efa2c847658e332d1e3d5c122892281d702ac1fe869b01d646cc352824b852206ac72440eb888e515c16e836f23e60ff41fc83d907561e6c1af877b08c203ac53f843f0bc2092c28080f681d75b3c1ec836f23e612541fc83ab01d60ff4a2b82dd06be11849a480ab05be490c215839f0d36005c71082c72fa60b4434c8161232d0b1ea2b82dd07fa0dbc8f9935d0f3664541af83f907b20b7c0559243075610ac1a0849501d61a6c22382cb0bc241ac2718279104e1a248ef8c49058e30fa271c8270d4a5eaa1afc3ab07f20d7a230c3f907b2515c16f836f0156490c1d5842b24da47cc24a844707fa3d5c89985b126ba29fc2f040ab888e515c16e836f23e60ff4b6783f907b21a6c39d861f01560eac4bf919f11de03ac1d18f49034629fc12087690ece005c9ae99150e3e0b442b88f7702c24bbc230845f0a4a138c12885aa83575c8497840ab8c3e1ceca2b82dd06de47ccb6781ab015614042d780f70e3e1d9c2d240aba8ae0b741fe83f9075602ac1afc769124216941af40aba9b61a6c1ec83f9075603ac39d836f0c3e47cca2b82df0b4e28e4b6781ab2e125f4c7d1870f05960ff4a1c90e70d9e296c336808704960a4421f8341015628142d584e508ce2ca441382811c79209e4138be08b4f5b3c0d5873b06de187c8f9871f0ede1d9ca1c8a5b0b4b092c8a64447ad9e0dbc98485a30b4a169c223873b0c3e2c32223c3fd07b21dac1fc877528ae0b7c1b79243075645342158446a6131dac1fc8f4907f20eac2f052ffa69a59aa978cbe70502310a8e5c6cf0f051d063b291cb0e81498693092388d371cd43d283ad0d3649ca24bc497120534061f291a4973b034c680956117394bb6143898ea5cf1a44bcc49a99ec226a280cc855123e1d12617d019185e5e6296cd4df28de477a874c2872eee20f492688e92eaa1c14a9d433b867643a2870c4bf1a2d30268708b93069a302267fc87710aa218467f4f1d87b60b6c9f74b29986a30fc6168b2918913c1608f8f1c9a2f345c03f4ee39dc63c12964c5cd264d285638f826b026e2852962c10301094b065ca8b8507d62fb295cc06f012a14cc96a50d78636587a14fc7d525a21ff431b86a4827f095c158813f06360a7a4a1c76912853c4612b813f0562605a5b1cb631e220a046044f278eda1da41ae9311110a0c4a4ccc28713313c3604b809d0a453bd67938f2b0b2e3bd259acf0d166a35d2482c3db0f420ffc52689048af316f4364857920d53d6ea4a871b0941263e1a8898e960b1c145828f5a9c3f24fc48148d98f3e2362472c3dd0b7e13fc70f93d311ca1c6486b52b78ac65e32952c4772d8d0bde17b8290a3f714348fd87fca543245448988c123a218e294bc65929e10aa6a8a82a90fbd4a36295850912594a1e087851ea5030f24a64527d8126558a10ac7e9110215fc29c82149e1b2cd47864c1988be306293dc2d5062549be6018b6b069e2e32601c3511805088636d8220a4cb03d49ab4ec5803e3b12799d5ab0a0914f639a8f328a7714f429d918c93474ee48c547e18a921f8209dc13b134548ee54e931b062143861a8834f16e1409e81390e10dde43027a1cf43317248ea92dd84521a63992921d515308a0f3a91ed3f7030148de3af97e6a44b16f44a24ad58e422b5260bcc170e3d2b563ce8ff294974f640c048278aaa2ed2344c82715a90b1e3af89090f7e0b1c61a8d770d124892163c75f11ba501c2e691b7188e358414085632d7a050c52582c6a46716a42f64a1d87c22872913c75f0ec23612163c8dd0eca547442182c6913b01540b5889ca44b0d34bc34b5b96b6050c6af5223932a148a6f6d8591bd9485636585031eae) (ReplayFast.packedGroup 6 0x394407180c90103134c32e93d480d7038c728912500d617e485b912302324454040911f0192134c94b84b1038648a2064c6f1224d020689285550102448406f80e101c617e485b86871f3a046488a80c905ce0e9a064c0df01c2038c2fc90b70d0e3e7408a8f13007a01a408c9115224614bc59080f911fa1f5496887c9158e48bc1a3881b0b9e459424f911d0c6e136435340818bf242dc08c911501be038407186871f3a0454789852f1642114428580811b921f543e892d110f225442e484ee8103142c59084f111261f241a6922e80d744942978b2100d6447c0408f9d087642dc08a81191e26445401e80c92242142c30487d906864ea2064c1151e26046488a80c90a5e2c8407c88330abe228c3e988fd05ce2a02419c119222a04547898b210a0e143435d911d222623344fb8832919b1154a5c95c921c9057e0af903c8877023c037852f164203e40fc843b05424b544508a230abe3c4c283850b0a1a045c890911d222a015c378912709ba52b221dc0c90a5e2c8421d8f13022e445418e83192236444c46688a511464b4444886bb2242114428589511e8a13bc2bf907b0b2640f41e581b6919b2c8407c855f0a161b5e35d9120887707e406486cf0a5e2c8407c80e31ca6288c45288cd0abe141c285850d22424474ada86bb0b26524c2ee97df0bb503262978b2101f2032489084510a16157c21d88a2819344a43779115022e046403780c90dde445408c90b703f2045c789852f164203e407186d30dae47ec88e8a23114a23342af85dd0a0e164cada4a23964227de3e4901a819342dc0478b2105421f144fb408180d6447c8928113222a020406489e38dde44a2064d121021e3c4c89288cf01924472467d28d1146169e44894188193448408890b703f2044c88a810f1e262c840649113063224c431b86f11df2449c89184d90185032602e9121022242dc0899115021e032499783f59e26573c51190e4819307e403780f90f8a1f2c0648811069208ba1d3c6ef07e904a635d91288103044485b81f902264454037852f164203e4040855f0de21bbc283912722521aec88995c3074e4b4409443a788964474891805d09b252b2094cb210226445437791290a5e03e42af85070d6e044485b81f9021e3c4c0718e51120e18dc35d8ef922261df48b688cf0bba164cc2585a68103044485b810f1e262c8407c80010226278a035d125010204a489083a71f3a044c0359114874f4494040812922420e9c789811713c7445418f831907eb2a0489443a78a5e2c8407c80e3074e1f3c4548cf6874f2c8480d41298a5e2c841d388a511461f2444887d302524454089811713ee3e72094cb21063a0c7c18c911b2252444c4f18f9d025244744f38ac707ea3c4a094d3f3278e164c2cb81b9025241ea563d41f245d278e590810f1e26278c082912693c744a44f3941922390e9e59080f90abe142c2848f9d223a044c88a831f158d0206892800b1f3a043c08981111e26445404086ef0de201ac89491272242279c946911c81033c4c85b8b2101f2000603488a511421f24150800100fd01ae37786f122520e9c893400ba24a14bc59080f901c6023c005903d00d6080c4478d208017023c892852f164203e407180e101b6002c85b811532663c4c88a8069007a020497483d720f6446c4f193a90a1a44743778ac78de244a44f3912693c704c4789803d222a2c8407c941f20361f1c3e989e30dde2b1a040c03d164203e43e288a10102157c377941f158f143489489e722391826789803d00d24454047852f164203e4070850b0fb2157c9d482e305ce2284ae7911325d20f5ca75907b0796446a005c08f224a14bc10d8d4110f20a8400586092242142c278460980d23c4c90f8f0309aa135c30491272426012c5634d41964203e40718d21914233de2af850d223a3376a24912296432c848914ca1a00216048904b2181c62c84650912709863372650cb21096a4a5c59080e32252328466ed449223932862628f13022e311e3779114964312d407c8e85223e045c087811500de14b425b91151f3a42dc88e808f16521f4c21a9129063e2faa21ac06f0a5a045485b810f1f3a2ca43e888790fa6015c5908c47086a4482623c117222a045485b810f1f3a023c07c86bb22260c645f5c7dd03ea2d760b5903c9653015c5868b218a0e142ca569120961b3ce40ba900095cb0b8c173932d222516060dc81bd20f604ac2c04a818d76444a53bc0c3165927de80d8f1293c7029c05282e7037253f488949218a5a041c2af88a525a21f2499d48f99c0e1dea477c86f2ad1236627f842c8f6b1b343da89dd2a62091411a870d1e7a2f8a432c1ed059651aa423c70d17c50efe91c884b25ca0da41f1837d109e0b2c1a083bf2ce2063410d8a808adf06942b78db2904f1cd4c06479baf7a0de2344c6cb07c60c549cf80b3234d1786148835d21ed169e39c871e884704dcb8542d785ae2d746b084230bc232846cb85a71b125cac76084672be659a404f81c7031a408a2d3cd971b221a246ce879b0b4e35023cdc6891b3a1d7c16b8b5d1ac2238c45792a48d13108c2f0846d1941169e21186cd1ac20b5c5ae85e11942169c66e82db1256361c1b7945d292a2324344442385ae2d746238d611b1216ac2118d968b571bfc380953685af0b5c6c885ab0aaa35022d5c5e11942)) (q (ReplayFast.packedGroup 6 0x7e4005911b072640f4064911d01b6176c46888130451046e0ba912281b7004489280e30afe337488f40c98a1a5f3c9e3400b802244940fc85f9004e3e7407c8229002244940fc85f9011e14bc59080f91016204c46588a90bba157c3bf850b2252448435d94930016223c037911e804f0044892852f00d62c8407c810f022604447899115216e01a42fc80270726446c21f841d063a08b440584ef07ae183c51240278022449408890b70bf2044c88a810f1e262c8407c80e3207a3d7c407880b0f920854c038435223e1bbc88e94090cb244a2008c06b164203e406d90b70316004488e80271e26601c02187c50f8e1f2c3fa87d31022089483d80c9278e3b9c1148f9d0bee044c91a91150b2610740cb911b024e046a064c0c91f3a036c85b822520f606ec800806b025a0824c614225802244740138f13300e1f1443c820900d6037c09b81b12ab2173a064c011223a036c0138f13300e1f1443c8209216e01ac06f81bd019241ec89081370362164c9f940278412036c85b806b021e3e7401381bd038241ec800813700a60532013c011223a043c7ce8117222a082403580db216e062c9e387d10fea1bbc894822507265854424903d004e41ea112c1170412036c590808904d10826008911d01b642dc590820920f6089408b810f222a3e7498980490a1a4a0c377912907e6446c21f841d063a283465290730a5a448c26a911e844b082483d81b90022447403580db216e062c59080f91e26601c02194030f8a1f2c7738f9d0fea20440898229222a17dc20e92352236164c1c98197024e40f2104c1b90022447403580db216e062c38d87170e3a03e40708e5104123c4c034980728061f247ce8113074e02b40579115079a569c88991210a56570a104c1b90022447403580db216e062c07c8117021e44547ce93c70fae2044377912907e64db488d401180d6036c85b818b164203e40088f13022e043c02b91151f3a023c891889909b6447c037852d04120fd40ba900103ca01142c080a30fa213bc447911b063e089489443f581b642dc0088f1300ae043c7ce91230412136c08b806b164209a41c99615207a41ec9a78b2884d3445485b911b087e4d6a104c1b9037a070483d96392001062e0fb81f50267446c08dc39320790046008912281930704064401181b642dc099903d03ea01e4034806b01f2226488f852d0236044c02e911504d21f24ae1911304e6004404a8091224241ec09b8208802301ac03c80db216e226488f811b022644540348133207a07d429680f900ba09a43e495c3222609cc38e80df0316446c19a9129078e32bc09b8805002109a603c806b07ea06661348294831701e406d90b71132447c08d8113222a14b4099903d03ea01a4590841d19521f1440584351a2a13642fb8a76826701e403480db216e01ac59080f9072604cc88d8371033240040c5803f113201fc88f87c50a5a046c0898209222a448404a8ca88333058489140db8c12447406d80e301c221cc88a80df0d0e3e7408a8f1300d61c5c38e8b211ca2406c3e292eb0332141c285912108aa111c83d8651123206fc800812d00c200e4517827321ca52e4889465180d6038406d82e305d60b9c872911304d2018c1bb82e083332c840cc460981b6038c0708873222a037c3438f9d022a3c4c03587170e3a2c84728850d0c1241eca019527037e0b8c175900121ca017c9d5460981be038407186871f3a143406d8873222a0454789858111fa1f4489188790c0248d441185cf8b26173a2c0c06b0e361c5c38e80e11ca20b8c17385808b9f4fcc8904581879a444a21acf131642406c9628f9d02263c620ccd52705c60bac17390e52226018c99641058a564482064c581200101ae035912281033b3c83d406b80d6020488f81051f3a066408b9115086a44742e784df0191173e2868b210186173a21ac19909b6045c88a8081223e1bbc21a91288b9f045485b852d164203e459685f70abe228c3e98b0c833304147ce8081223e01ac789811b033214b42e38b2101f2394c80d87cf1152534c2af419980d6041406d80e301c2020488f811b216e21cc88a8507020a3e74035850b22424b4c0708e510de21bbc89391290d6e1aec32886b10e3e1e2c0b2411b9f3a3c4c01e852d164203e4729821b1446046c3ea87f9101e224c452834120361f14130911d0332157c9d885070a1613c683d906122410666047852d00de03e42fb92350b2613c428591210b5a41ec0de81f3044e066444783e72b9513c607c80df1e7202947788ca084c3406c3e3887d0f8a220401e850d22ca3ce4b5e8260820b020488f806b1642043c0898f13222a0e9c88e805d09e20fd4082912709b212140588aea89e31f14440806b0102043c08883a7223a42dc08991151e26447c296806f16421bbc3789129224e1364277911b279a18dc9a994af224113be1f2841d195210fc50543a7822242dc0899115021e3c4c88f852d00de2c8407c8043286a01fc31b87c50f9221e43779129279a446c0fb990b28321b5c889408180d6038c7288081224e0e9c7ce811308771bc488a43a79ca2038c0358081224e22641d39115022e3c4c27786eb225210ecbd1878b23f110ee88e850d013e01ac59080f91ca2198c334843b224214ac2af85f7165a1e441d044ef9446229221dc5a925a63cd491a43a780d6) (q (ReplayFast.packedGroup 6 0x169c406412d8a8a487c78185ad09a644642fa41058dd6296c89440fb8a822ae4adb85071f3a04042af4061847a4c4202cd12300b2041407d8061223903ee082805902ea3c4c07d852b0411046e2c5921e80b3002c096805902ea3c4c2fb911f020a3a14296810701f6447408d85071242157c31b88a50f92001c80d91351f3a4394b96851b0b820c1cb4f86a8823703ec88e810700b204b42fb800b288e12247ce8455203644843e7850b053904162c5812c81f7016409685f7035e601c9a5892c80b304b42fb81b901f63e740ed81d3216e41ec0f98059223a042c114880f0f92601c097405981f63e740ed90b703a641ec0f98091037204b42fb810b0452203c40987c91152016488f806f0a5a4aac08d8f131d0a4b1489a80a3068e43941b2911480b3002c02c98e91e25016607d8f9d03b642dc0e9907b03e604b42fb81b9021608a440988a9101e1f240f085c3001601e402c92c5226a4394184969f01460d9478c84cf0d59028e2838513020a157a02cc45301f63e7402c8097096a132489380a3316a00e207dc12d0b8606e42fb809f045a447408d8f1302be42dc01e84b503963a143b48453277a122201ec0fb203600f43e5912510221e02130d11319c644520e5c5c30c22562444c8e8482bf046c0dc81cb20f6057c9aa8f1301f61f443e294d92036448425a921f1d0908b689181750372500c7894225a77602920ded01b01f65002097c11b1e2504b60969122807b042c01e901b0f8e1f2c3e98811014a53649d8850709e100060fc810b114a229c00087c91022406c04291351a2a3e741a290e525b64452096c12d02e205d40b090b71e2640f4097911f099a4474c0387c510f208b48928225037a41ea116d8070f9e22a43e58811021617e42978f5f125a06e40d742258a8a208c1099905224106f69669806825f05c485b8161207a07d40ba8f1300d2042c09684b50a5a243c2bf857d224a089426c91270eae08b483d8091000e1f543fc92d504c244540978f9d037a436ca6c84e684c3002c19a831d22520bc488d412f82ea3c4c0348171216e058481e81f5021604b4487857f224a089426c822d20f6024429684b5000e4b5418b812f259a4b12003d12709223c4c96887c9203601fc0428f9d000e3c64bd589070c7a0ccc987422da24e3c4c09684b51046084c890822d0f92406c0428f9d1e325eac0e992da845b1d5c00592b9062e03dc2a48126844b058481e8171216e05d4789890f0afe449409684b50016394c88e98070f8a1f1c3f487d304c23e7495a907b03a60a64411972d2716375a0d7c00b0a0e14346eb8f9c825f4c3cbd5412da24604b40b890b6825b448c0978161207a07d40ba8f13025a44740d798070f8a1fa411288313185089688e98070f8e1f4c3e288791ca63e74130911f243e5064890412fa24605d4789812d223a06e409794031f3904be0d781b903a641ec04881f302ea042c0058f1300d2010cc038ee70f8a1f2c20d88110452153c447831706920d8c88a412da24612140b890b702c240f40ba8f130b22018488f8e85121e15fc89290ed0186115c22c91b1316d01860309344814704bc09684531ca2028a104d21f224106be26281751e2506660528451227d04de0bd912282671b4c89441278dd644a2088c4cd2245036e199854326f1032688a89e713c5028e91484ae81031354891406b82ce40f2008c5310a5e44a44ea9124801702047ce810f1e2601a408991150022449405190b703f217e4005852f00d62c8407c80df01b6444c06482e305fe573c96283550f8a1f2c88d8811250208bc83d834925d1036e03481f90bf214bc8b695c310221f241178351258903260408f9d021e3c4c0348113222a004489280a3216e07e42fc852f00d61c6c38b871d01f20384728827305c20f341e3907b2236024420e903e8103004489280a3216e07e42fc852f164203e406d855f114e204411480c92002028c85b800b01be06e40de808081b7143406d911c8193004489280a3216e17e42978b2101f201140e080c9223a036cbe780a481b7002c07185070a1656d489040a38022449403580e301be038434381191f3a4454051900101b61fe408882e305ce1604889907b03fe09cc17081bf02424eb2088c0db0faa037c07080e30d0e3e7408a8f13007a002c07c941d1b92029c88e91210a0e56d206dc0df01c2038c3438f9d022a288c78940a380160044892806b1bb241ec0ff80a30332037c07080e30d0e3e7404781151e2600f408c9115002244942978b212b9e439491796e905d61f1c18f83190fa644a48898dc90dad028e08c911501be038407186871f3a04547898b2100be0184ae790e5223a48bc1758027a6465072005c01100d61c742c9800b004e41ec2d987750ef216f40518f9d037a06fc85b9001022a046488a80db00be0184ae790e5062a4474175850d16cd036e03585930016009c83d80a31f3a06fc800812d2765028e0358593004e41ec00581b9022242dc0dd9001025a630a013c00b037201ac06f813706de06ba005c011224a14bc59080f9004e3e7400590b7022a046478991152246036c0b3903d0146436c093907a814700f4034808f0ff21fec3e487d701b248bc1a180a2824f046488a81151e262c842c0891881b70044892806b04060814099400b804e3e7400891250a5e01ac59080f90bf2) (ReplayFast.packedGroup 6 0x2fc022850700fa447404e800b1ca6041418b80f70432446c19581292925041625b852d089601bc085804d111e4b54957887b25a211fc3fe827f1fa100b606080450a2e14548918e51005a075c3bd85ff104500b605f800b013a030410980f70b5a5564aa9801f017600b420885f48183011403e911d096e14b400890b70216141c892812703f217e4114855f0372229400092d1023a3c4a05fc04500fa447425b852d002242dc085850700b240042a084f7224a049c0fc85f90452157c0dc81bb114241ec10a968f2079011600890b700fa447402c90010016042c02280f30a5214fc2a08543223e4494093912903f217e411481b9037650b405e907b1e26007cc03943503621f142c988cb0da21772022c0c1002242dc8918059200201ac022911f0bde487cad3859309aa41ec4bc8f12808b03048918e51017e3c4ca1692a907c601142ff85fd091d011605f8f13255250b40dc80510a5a01bc0608011216e042c02c9001104641ec49a81210b7e17b410c911b2562444c35d94ff008902fe296807d223a112c03780c10b8e004485b810b00b2400402684eb1ca6601ca1a87c511021fd48b2872f017e17dc411907b012204840f981bb032e4e4c3d597270ace0da430d9252817f01f488e98070f962044296806f0182004485b810b2246027402c90010016046c07b8317020a41ec41185ad088e17fc2fa80350046118c79e87991bb602fa082c09103e606ec27140c1802242dc085807d223a0164800800b1ca6449429781f90bf2049c11481b9037650b405e80c120f63c4c01184c5300e14143e28593124a220446585dd23a2041488f82150ffa40f4b2a8d012855041603e911d22460414108820f073d049e03e911d2246203c3e498071e26049c105911e824f01f488e880f0f92601c78992d1224a04760af916480d701f488e84b5096e487c88f401180fa4474891809d001604dc7898107020201ac88f853f243e134c8938167207a004407b81f12a25004604e9123026e01ac88f853f243e134c0b3903d00fa447478998070f9203c4789810700d2002c08e911b0402049c00888853216444a093c43b224d0476893833f024d01ae891806b0a5a448c080807d223a04dc78998070f8a1fa43e4810700d2002c21291250c02208c491907b062e02440fd92d482030164800811f00d5036e25b852d084a15fc3f9888b27c901f68918059200212347ce8209223e002408081c1037e42dc83d817b1e263a1468b87c502ce40f410a838d224901164f19114807b151422d85ef0a0e027402c90010016487c9eb84b5007a046c109820d0432202c409907b216e446c45481bb27e2444c35d855f0a6244a201ec61f01ee17b42fa91ab0fb61b9a004c23d00fa018c0cc8f130012445401e8f1915ca4f2201ec009222a0664789823d00fa018c01e8ae5123100f6a6b8e848013066411e814705c6002425a8e8508a64d7425540098332051c1718f13047a01f40318059200200f4090907b0132047c81e8009023a0404022800b037a406c283850b0f92448422a8995088e099c89291130a5e07f485b80db282244a488d820507f9066611e807d00c6066203ec23d00fa015c0ccc00b0116136c891407d83fe01f40a3cf1300b2400401e811f207a048483d823d013e246425a8e8508a6448c25784ab02ce1cec9ae92652e12408407dc3e32ba500f601e912280fb0b8c04f800b03fe53bc68f403d847a040402c9001008a0664789803d2242142ca6c81bd0faa12d474284c90f92114c44c912700fa44944f3806129ae12ac2c890e503fe5b54143935d24ca2cd49128484807b0664789823d020201648008045013e082488f8e8521c206f43e287c70fd21fd43f38147007a42dc2aa80fb224a109403540fb80b2040404f8209223e43843e788a90a5a115404e860101f6208c0f0403d80b2400411e846703fa00f489285f710465cec4a7907a833308f402c900100ae136c0bd90b702d640f4130911f0332448422a822503ea3dfc8514225820217dc2fc9125104641ec2aa80592002011411241998a5a0404022850b0331098611e817b216e05ac81e81f500b2400444c9125041217e4890850b214508f602c9001223a500c9e38f130faa1fb4891817b02d642dc116c151207907862c981e120f50826266921e83ff3c4c87291152b9e5fca0fec059200207042fc803c83c3016480081bf02421f143e387f50fa6065c02c9001037e002c0ff81fd224a446c2a088b90db20982084c10926d9076e81e81cb823e10920d7c51b0909057e2bf8b5d22450186030845302225d3c89484ab0a8a03d40058e510dde44540af84850b821fc49de415f88a60174a6384870b8210dc1b1412f8a0e142c243805d1f39046e02c9001042e0834109903d216e41ec0dd8f5e80c317dc02c9001223a448c08d81f1025e3c4cc038107119e1f2c8908811243e134c030852f224a180410990b720f606ec1144061a24e3c4cc0387cf115217dc4679121125a1bc4283911500c217ba097c1f1223a17dc02c900109aa487c890850902f642dc0b5810b214604bc81e411ba24644742fb811b020a05ec78941058016233c890809d243e3c0c2698105224d046e891911d0bee42dc0af8f13119e046c890415f89aa487c5ae911d2242142408585f700b240040fa90a3025f3e743dd81b91ebe)))) (q (q (ReplayFast.packedGroup 6 0x14c40858e731cee0116a1a8dbc807f3024008803d05220d7471c962a807b012c008c011007a41545ba403d86ba223414881ab002238e43b291df18c6005c43b884310aa0b2c81d94df1dda0bd41bf836f07ca07041e783dd005b47f45ac4011911a0a440d5835d240200442c590f280230d74148888d0356480425a8e390eca005c0168877105a210c42a8c4317ce363477682c905ea0dfc2aa8223002100b61ae8291111a06ac71c8f5c802f2e54ab08cda802300fc0de400b875e24ca004c4050889001e3bb87691492470a000d123000e002c78980090002448426680112239001e0009121000e44740058f13098a601c46787c50f8e17dc43c803d01864fccb009124800f448c0048453005a12acba7928f000e42dc0b380090a8a449489485290c6e40f40228017188d0116101800b1e26041c89480690002448404a80592002444c1fe83250f9256b43ee983511f622446e085d30aa613ca00bc0090a8a449481e912900b2400400b87c50fd23c1200bc0090a8a449481e820300163c4c0838059200200fc0348007216e60d4022911b0656154c9ae801705c650bc7ce404581ea502a016c009005a279c894845300163c4c00390b7000244842558545224a448c0808167207a080ca6880c906564994217911a805b449c0058f1309922e72004c007216e00240b391228013001c85b81371e2600247428059200200fc0009121223e11442998107103201fa008d8070f8a21e4a0c4009801240f2005c007026e42da004c5070002448400390b70a1614247ce911d00ba44bc83d8009020e04dc789400980b2400400390b7224605ec7898e85007e4b3403f400780b24004005800903f200b408585f91f3a004488e804d0a0e511c0dc8229101e1fb4003911f008a076a003c011223a013400380012242114c097404d805a3e74003804d00d233ba026c0090bf2042c00091210a6a07e404a80592002018484d82a125aa1f74955880b0fda4b5c0dc81bb045e41ec033911f008a3a1481e804d2bb1019e0168f9d00224474005966700ba02ec00080090b8e394c2298067207a01ac891912928921bbc079911523ee506c8dc83030df5019e005802d1f3a004488e805d01760b8c04b81312d1e50ac01c8a0907660f2c12a82cd22250186008911d000e018481e8081008a1534894831f00fa4452022d11f00ce011474240678002448422887c925a2042c02c900100ce0134c1a8f12810300b47ce8011223a017404b80090bf2042c0fc85c700020164800800b101e08a411781b903760d2405d966720f6445417d830102625a3c60982770b61018618b80090bf2042c0fc800b00c2445403e912900d61fb440792a680d70164800811f00224474003806b001101f618b802d1f3a004488e805d0016394419583252236444ca7f82fb0a361464214836080c31bbc030912880d710942a6911e80c30164800811f0022447400485f9021607e43788349224e08bc4f3880f223e1fb42124011800e00b47ce80090bf2000489088cf19dd001e00485f900024484003911f0022447446780811e2500460038111223d001e25a8011223a001c89140118002448422880090bf2042c29a8509119e157c78988a5009a4b440334007896a00b47ce80090bf2042c0fc800b09b61364003880f114a0044114404d82be0022022c16b224500460dc80a3288d0026891912500220024022802d1d0a42b47ce404580b24004892804d1e2600fc081807f0f8a1fa41169125008a00b47ce805d012e00245ce8011223e0004890853308a20164800804d1e2600fc081807f0f8a220424d872f00de02540058e511ca6085c03081f3031607dc83d911b02620bc41cd912925e6190401c82550f56048c09293590ad5018604b8001224214cc2288881093601bc04a800b111e0c5c07b8549026501360228009001662e2016c059005a4002022c0012242004488f853308a2002488e8061008a1f1c026849b00de0254c03810b1e262fac31b83170da644a42a480c30dd1018688e80012242004488f853300b240042fb810b0a12233c2af8f131146229c3e988111e723e743dd81b902d63d7c81e404d801200048908011223e14cc44192d1114a01142fb810b0a12157a022c001224200f644893f30b26030c2f54009801212d400091210022447c228853300de0164800800b09b613647899127021600fc03f8757000e1f1444087e9093618f4178911b03ee642c889801b0426085c83d903d02424b0a004d11d00024484008911f08a214cc284800909be00f2004d11d096a447c893800920f6084c3ab800b0de21bac88a89912251002600091210a120164800804d0a6606ec0048f9d008a439431592ca808b002c37886eb222a44a419993048023086c000912111324474226852b0a12004426a803d9e262064c03401180c2151425580231132447402c800b01163c4c0c084c5042e030c2f9400180b2400400890b700023e74016c1c10011000600890b7007a44940fc803d017e06e40228011216e00f489285f90a5e00b488f810b0a0e448c035921f0abe13540008f12807b00b488f8011216e042c89180592002487c03e84b509aa134c781907b1e2625e42c9803d0bee44642f540bf802242dc0859125024e17e4114407d842604b2016c0592002004485b802d20f607cc09080910182) (q (ReplayFast.packedGroup 6 0x1b3401e41e184be07845bc8b9d04c208b40698b9b0ac6030c1128ba91d4e5bec5cc85c5047a2e241f08974847b1cb41f5920a83c30984116864504c62e747538261045a1a6c1d7826917321e242f5823d03c20d748ab423d84c2098c5d48b9d0e5a3a9c1348b99017208f44d642698aaa2e82131c261045a1fdc51f4261973a2bcc5cd814301a65af212fc7f7045908f613c82912416318c1f291a516f108be1f58b04845b030c5d48ba70706591a03ac04100ea435a112c2971a3a33d46708a510fee2e740828d1281df03bc3aa4217875a475a10acac52349083e45688c10145083623680c68417163c93942099fde00fa0ffc7610eca2184a62985d293a1754131910a83fb1db43b591a883f70634c6b41f3869a0d3c5cb41e193162e220ded30125ed031e0638c94829f40d437e9560818f031c64c81bd13121a845c08045192d031e0638c5303c2012c09e81fb007e053c63686331929053e0fe8c94818f106c02581bd13de27cc4fa803f03e60eac0f081450282050c5898a1d0482326c3af872525fa244c6408a2d018e07fc36786d1192e1cec30f814f247a4dec0c0414f8c3e1cec36782411902158c02589f5143a326c97e8913116e0f840a795d30b0e417424885d319161dfc681867b04a20a4c80141ff80964bf448d87bf11ee0f9453f83412d123252063c563116e12d40c290cb029e031c2c3905d101e2034405853908964b443d782a10936186c12f86d300f9078602581e083e7012c09e81e1807e3d9c64041db8ac659020decc95037a326462f86930e8a24540ed81e11929076e64a81f3037a326462f869303b607ee0f88b1283b7076c09e81fb18a607f6b89874517ee245448f88e710ee102413c8edd0e0a33b431841fb848220dc70a8c9b1db62fda0f0c1e10cf1076e0f09674837b07ec39081db037a0ec438a87170e26481c3ae41fb992a314c0fd8c9b0ebe55845c041fb80c22e020f9cc5f192a31b42398b810d2e0a1c31a88ed1166320491f803e83e3050c01f41e1850e2e020edd271037b32041d8858f18be00fc0de81db192e22c439784931702325423a84ca83b700fc2b18575027a076a0decc5f007e06f45c041db990249cc2c78c5f17020ec401f81bd192e124c39781db0b8e494423a8c9483b7076c2028c9b0802100c39a87a5190249cc2c78c5f17020ec401f81bd192e124c39081e104823b440f8918d0ba6322c8848b2f060a4a620f8c4b1095e4dd4071802308ba022c52541e19902317c64b84931626050c8089013251e2f942e98f0708ca322a0edcc8124e6163c62f8b81076200fc0de8c9709261e947a497bb1626050c8088d0d252e4f548068c9a837b55cc64a867d1a1106ee36886852ea506c6c42959f129a177c3cf96bf0bca550c2dd82431ee20e720ccc28717b1065e28387bc83170d444d341838ec25a1a0afc76111b905462e09292828f33fc3b2413782863b02099c471173904be8ad9105057a3cba096cbfb18920fac6054129adc62fa41408c44824f06ac71d412595de5c541118b6282470fec69d41218ef61c441e7411d8ee61c441ea411b99be36541118b5e8223296c3d941058e5a17342b1875f2d725af44938f4b241607dc08588bd0a620cacc638584820316bc8e640c98aca4a82060c3df2a5e125205fc14316a1028e2b284328103012c3a2407f8b8a0f8c05c886506f901f6393886b0c99019e0598310809b1704b4f403f9aa601640268067075a4d1c01f406780b22ef465f806700c31a44030406780ce2ef2035c75f2ac101365de8cf30d2e013465f8059177a0184033d5610ebe3562026cbbd009a30ac02c8a7b075a1a6c8eb8c0f2ac101861a895612f921bf4a9d403f94f601641d6804d1856475c01f8d5280b3355c6a986951779013602c8cbf0156013463c4059977a0d3c02c841b05c60d7403083af1cd90186ab08d5280b3355c02597131aa5013663182811779011614395610e02579201fc41b1aaa356453a8a790da219fc0228c2b007e355c97a87832c9a5d4c215820506360ac4422404593d62ef201fc3df177a0a1c3d28d55075a11f201ec045007e00f4a8d8010808b2d8c0228351069e00fc01e801116d6013458e971a809b473c48a88ad069e0d440268b6709ea5e42026d49f0ded0116022803f002200f4b898f58808b01340088729008a04f4b2b404d802200f401f8729258e1b3c1ae86ad133245642a98d1102ee05b40be817f201641148608f211dae131425f8fbb22c6607c8b44045807a004439f803f122e0d7402286a500b101169638291009a1cfc48b804500b33a04471404596c618dc39f92c7122e01640308067008a19d40c14045a58e14c403086370b165c542ae95ef008a1bda033c531096a019c0b68ce880cf1b3cbf88f1f0716041c632911680c312d403084d31cee57ba030c6371e3e459c083866118fe445a02cc6cf09ba137c26b80591cee238a02cd1610ffa221c9168059208605a48aa4059a0125fc40a88179217d013639f891511ce43bc87b863523c618640268f0902fe43ca026c6370a62041ca1a980721e21f1433092b326c2438a01fcc09002200f41ae803f0d4a016201fcc09007a00441ae803f1cda58aa01fcc09002200f401f8b6306ba013435680599d0258aa026c6370e8a247c43b842712361efcb158e811cfa1bcc26c84d302fe) (ReplayFast.packedGroup 6 0x58da15ac4f50f3a1da404680910126108c15a8a25088f2b3c063875f15a1108e05680b301720f140cf81a305b63b94088845304be37b215ac08d09ea1e749a48769039a074c05980b9056a108c3ce876904c6140c22a81b72cee1d3c91e42b589ea1e749a48769039a074c05680b307c652bc2238037006a1894281845b251206dc28586bb0a2a42b460886a7136a0ad228ad6790e9a61aa285d31118b5111e04684f50f3a4d243b480b30172108e2118c5b088e16d49328504888f02b405c844720520684280846123f1108e0e681d901660f8c39082d90d7a00e48ec8422856b0ad40f044f583b21c8418c44f3838a1dea278ca9913d2297c538847712a913be44f84af90ba20fca3442ed8502264a08ed4692fa23bb206ac0d5023a085e2c69272823b04744e8808f01262a1456b82ed108258f208ec21712f603543d3808f01260f7c3658a8505da217c44f8a0105b612bc5b2811d1bc606b4c6181431bf512be4bd8091012a023c55a8441a8a62324404948485db085c4bd8091011e201ca42421781aa02340488093042e0bb4bfd870d088252045004441acb60ec636582db17f10bb64d989d115ae024c874421781aa085c50082ed2ff61c4454842ed842e280406a8a6f068209243d38091012a023c04989d113660a04176866510721c1c1b3925511562ad4bf485a0842f024c048966513660a1c56b4195a8a62a1206ac08d032a085c06a844114020f6424a8195042e03545768aa1042e065406a83b1012a024455a8a8528a6230446b88c91012106c06280cf011e1cb492b97a52dce52149be4441812a02440ca821701aa2ad454294531192218444f43b1832a085c06a8ab50b922a82099d497113d0356939808d0762163c0e28133151e2914539856301aa289c4f6889f10b622bcb7c8aac81ab49cc539858f148a2a3c1d887a50e42023c0498abb0bd615442e6960914c2217c49e889f0f0a27b41f283d923da110460d896d028603548024133a4e607142c787a50e42024404a808f094623244048861113e12bc2778a712ce6521409991ed12d513be04683b10f4a49cc2c784a31192218444f84af144e0f6446088d7012213bc5458ae92f8d13be2b387a524e6163c25188c910c2227c2578809118622bc048808f290a1c84277896113f6155451b44efadf25e0c4b989fb14cd12be25188c3115e27944ed85652df227e2251c091012a514c8e48a70842f06545658aa91526159c04880950b3e2324430889f0d36031a0cac1950946085a099c13314bd128e34d87a50e4251fc503875f13ca02440479633038a44244ad4217842e25ec56584af05c2128a257c1951402227c9728aed0ebe2492244c7b30785085e0ca8aed0ebe2a14048808f2c650656048808f0912085c0ca8a01113e217c40384af12f6133ea428a84895f0654500889f10ba20fc04780930b7e2b5cb1e89d10f6a128e2aa8a6a832b1e841ec83ff27062a84251897b034e4cfc0ca83d30d761e52251c091011e2a140a196b12909085e10b84a3095d132e32d90d2895f132c048808f129212bc44f836910b6217c9268807290a5d544c944af8122023c4f28143290a497425744cb89961a6c4ad44cb913e0da442d924d2eaa254a10bc1c50e421e8404691090996085c4ab44cb8122023c26781c70996200a267d2730286163c2ac8a3c899722bc926808d06f61c1c2ba8217138112be39883b114662794252d27913d112260468acb0912085c4e44489894625c42448091011e00fc0a194852d16200a251c7210f420f84249c1c52ba91226140899e88fb1cf401e44018d120b5405685e9235d03a62008adc81cf026c04e80e701d262c2232cb3b196e088c69c4463a66a0c52229c037088f1b2c31382d9088d11463ba829519e1113e43981ea888f1b04a7b86c4887f24e4709443ba2a245dc20e90c6886f1d9492f885506d20dfc5c2828117f510d66ff877a88670a7ca0e442584ca58b2210c2870d062b8a208c2870502308a1fed8012f310fd636c8a2a87e71ce4b0943d7875648221e3c73907b65d1420797412d7e084c85c8794874f48e4063439d8cb24f3cb6a4361857a43ea1aac76526be2154c434277a5ee031a130c555236e09840dc835506c227f413b86c90efa1d7c2fb85bd09fe49142bc84670e3251dc5cf92252ee6330a1b0c355071a1d7c1b0855906fb55840f043618ab2089213bc3c304ee04146a6435584c246dc1aa82d70c3e1734396877d0ebe17dc1b085eb294e24dc931837d04ee55845ec437d87ca06e41d98d831f5e063c39d83ab21323a4c0da943b182d0d8600286cf1e9509861b08261041609848db836106fa240c65a838d8d4226221bec75f0f8509860dc875f0ab20984ab0822486c30d5453581051a590d563af844f246d0d161f187752dfd0d0e33f96292aea5e6219fc28118c50cd61488f750bc10c968fb8c630eca0d0413c886130ce0c3218cc3e3091d0c266808420860f159c2e995e1126e239c460939521a1070e38781c2821307dc0844123a3e6048a033c3e300cd0c0e22b848a860301b493e42fb8d9649ea134c71304d10b9e31189a085c323943c442cd8b7a129214ec2112501004e36e80128533137467542978eee26da149c4b51d9109de3b08c5884d31c343dc42638c4a128a12fc61f0d5d08f60a18565031e53842c198d6845b))) (q (ReplayFast.packedGroup 6 0xe1448640c58036003c006809101260314067c3af21050316bb687310e421aec73282192466414a00dc00f0e620034390801b0d765b5473289f120a5006e00780c510461cc4390808f01265aa4b6a8211276e3e941c086b70e3d003e3ce800d0e42003c00d80cf001a024404a8093210a0cdc06881c504e9034604a80910126421400680cf248e09cc70e907f0db6425c85483c30f3a1cc43908091012a30643a990a70c7e42aa067c00d001e1e743908091012a024c73280cf210a427c70e8e170d661ae483f826703ba23d483b9075211e0ac420e898c819f003400780c58f3a1c8400dc1d703b213ca007c7310e42025404780931f5632ec00796a91cca4af435986b91e7d003e3ce8731011e02540498fab19761c84923905304e627c47ed944b1f8630641c38fcf06ba3db42bf8fb51806265a006c721012a023c049801b018a07fc0d280dd1f5632ec00696a92daa614414e81390f190036075801b01ba32ec047809501263eac0ff800d1f9660b4218400d812a0374047801b001a3f7c06281ff034a0abc7ed400d8036023c04a80dd03fe32ec5fe8fcb01d603140db8f6d034a3f6c0c3857f1f9e00340478095012644447d5400d811e0254007800d019e034431b866d1f3e0a9c410922d258503ae06281ff003603740d28681011e025407a8cbb036e3db47ed96a31f9603ac2a382d51f9d03ae04a808f1fb60abc7ef40dd83fe031439080dd01ea03ccbb685430832067407594c9276e1af4b8540dd834a07fc062801b0e4203747fd819d03421cc456a96a9053a3cca0d0c3e31ff60684047809317fa3e9c183957b262207b2183c093011e3fec0db8f691f5a17bc7d482d58afe061a0f6d289006a04ac9868e150a090686199933c833b006c7fd81a503fe0f8cb6a819d263a4cf20cec08f0036024c7d881a52daa3eb40ff80c5055e3e9a06ec735034a07fc06286bb2daa1c8406e8a9d01d653249db94b081d70694b6a81ff018a006c048808f1f063e141578f7c81bb06940ff86bb2daa006c1f18091011e03ac2e2986f01ba3e0c7c281ed1efa1dfc09e81a081bb0f8c583902900360234103819d22ba00e402f80dc81d70694b6a81ff018a006c390808f0bde1414799803505aa06dcc288307030e111c7b78fd30afa124c0758a248927025428a84e71575111e0c3808f055e3f5c2bf8f72860f023c7e68fc91ed615fc5498aa50b962a3a16ac1a52daa07fc062801b0122023c7c18f85055e3df41c08f7a855f1dfc0c38acf0b922aea0d2c0c5003602440478093034a084c10c8cbb1ef21aec73285ea834b03140ff801b2f4e48743908cbb2512532495e80330e3e17b4047809501ea15242a2861f034a0f0a0ffc2db0036023c04983af1f490696a1882af1f3d03161e280c4834304cc50340c591b20f8c39080c50f3a124a062c5bf00360f8c048808f0126114c0d080c51ef261bc2788f7c83430244049844681d72b3c1f580c6818b03ac59680e301c2069400d808d0342603c28186cb0b7e0f8c3908607029616d423182d9205247e4062831283430f8c00d85bf011a025404780930b5e3eac16c8a390296181a0c3ca1b154a0fac4f440eb87c6006c0d086cb247602340ff802101d61c6438e85af0d7e11843ef882681d7023400d85bf03fe008c36581a107c6052c0758307030e1afc16a85010c0d0c1e36583e3011e024c30f83c3060e0c4c18890571f523ec4a8786471f350c1e30f83c30e4216fc18c83e3012a023c16a86bd0c0e16c47ef85451f9e18ec7ee874f1f8503ae3658095011e024c23083071f561ae407543078d96140435d91f9062107fe36581a503420f8c12f81ff0072118c16c902930b2118471341ff8d96069412f81a1006e2a2490a40c58e6628ba00dc3e30e4203143ce84930036024404980cd03fe52044f641ff812202543b08111a3d2514a066c091012652044f240c581720b8c06280cd019e03440488111060e006c28a81ff1449145604880950126155428a8a10860f0c1c567401b8036408a27ac5d31525044608880b9078a114c04880930aaa29b44f0949d10c224fc4818a5e89e3155453683eb13c1114e04880932902275a088c3c5159e1d7c512809101262b44063401b89ea1da43ce811108a606840d280ad0166097c35f86c505b2006c2da445389ea1e7405c82e301220254049845309e215545088a6d0a2b278453092592939142e048809325ca142c50f8abb293a27b2285d2e524aa024404a809328aa167c6d48a0689e3031406680cf01a202445128acf03ff2aa40ff80c688a7044427a879d0ed202cc0d182ff84be128215ac86123e1044615a84f50f3a4d240598721022216bc2da873504d5044622984f50f3a0ad40e681d3015a02cc05c811105fe0c1e2aa8a6c85ff024417f8a2913f22ab454c83eb2f8d0bfe0db85ef05fe1da4390830707861ccc30f91a12dbe285436e86df09e261ac350967689e31e743a8874d1fea24bc0c0430784f21cac048809309e20c1c2e68a11262e2782088c0ad016602340cf81a30222193cc4e91a4860f025404786152b0211dc538830714e5114e27a879d056a0bfc9a48769015a02cc05c82e30e42031406680cf01a202340488a2514c62b3c5608453155207fc063819f02220f0c1838a9288a72894048809327a2069c2d785b51bd2031c13586cf0e46) (q (ReplayFast.packedGroup 6 0x51fc0628a0707b6006c00740dda8fe06c410680f528fe035406e89d713ca51840a18803115e129206ec1c5001e1e7439083db01b903d6a3f80c5001e1c84006898112b61e741ed81c501bb5234ba285a32d7d031600680d5018a03744ae80f51256275c1308a1a81eb037406a811d0189037606280dd28c220243af876481bb031400680dd125615544b240dd801a03d406240d1801a0f6c06880dd01eb256c03b896b10c2387a06ec091012651843ff880925ca237ca4e85a513d1034600680d50122023c068895c818b1b2c0078721001a0354048808f018a257451287a30b765234068c9d7113e217c40380cfa90a285a062c6cb0ebe003c06283db1256033c5318ac1012a023c484889b0a1e11dc01f40cf8b765a7a062c00f018a1fdc06340c5801a02440478093293a217c403808d12e2521401f408d8fee003a03bc00d01aa0244049895b293a257200dc5bb038a5a7a007c00f01aa28c4006897b011e024c00d89d128d2210441f880728c201dc565401b801e006c3ff880925ca1d9444f875f14022bb449581b114d61554565401b801a25ec048808f099d003e55a8a85001a25ec048808f290a024404a87ff24aa0652006c00d012a024400d883924aa003c0ca8ab480ef06c41238aec8037003400d89d101aa526c518401b818a0f14006801b14d602540478ab500ee231444d8ad70a1e11dc542401b818a00340dc95af0036035451880b915ae023455a80771186231447487bf135a09e44d994272f722ec41e1408d817202340d3924b150632ec7fd823709ee0b4a062c00d28fe280203bc00d012202540ca401b801a2b2c0078ab50ec247a404893211541003e006800f13a251fc1e28a00801f00340078ab50ec20354a5d8a30801f00340488093001e2804b3282811365003e00680d51462474c03b8aed07ca1d7cb8789b2801b03543fb80c5001e1c8439a836f01a203d400695ab02750036068800f019e0f2c0e2801b001a0f743908095011e03747e18fcb02223e4c0e8877b0ea23f62088c095011e044206ec0d1001e033c1e581c501ba0b7400d800d07ba1c8404a81d9039a1dec0fe83af22f2432420e9152819f024404a80cf01ea1c84007836f0e6a56ac06280d102771af4aa340f5838a037400780d1001a024404a808f034603d438c83af212e3dec35d909d11ea1bbc84540f5803e02341ee80351362068c1b787350e42024404a970d02761af41c3909681bb003c06280dd075e03d2088c41d06ba3ed207ac091012a023c84b8fc3033e0e6206ec00f01a20dbc39a80c50e4256ac35e970d047e15c2068c00f018a0ebc1b783dd07aa440404a808f012645147d293fb039a452404990bd159e13d455440c5801e1c8439a83af0189006e00787210e6a0ebc062801b143d03161b783dd011a024404a808f0b7e22ac0d3840d0816425c7bd83d50a021a1c16f86bd1e2e28ea00dc091012a1d840888a16801f114c00d800f001a03141d78091012a024c84b91452d4a45e41f580d0818b1cd400d800f001a02540478093137603141f280dd075e3f0c8a281cd1c3a43241d0841d04e6615c8a940dd812202540498cbb210a4cc44c3828120ed03160488095018a033e1d79096818b025404980c5263a5a948a0834b130d031604a83af22f1006e007801b0b8e003422980dd019e024404980c5018e527442c88ef133d0316067800d018a3874007801b0a820614437893701ea55a4481899681eb261c07a9774830b023c049883b28d1033e00680c51c3a003c00d8541146a274c50380cf01eb0f9464498ba819f024404983bd10b221bcbba89b8818b003c00d93490122024c067401b8126031400d80eb875e452206ec091012626f44dd89d3262e1cb44e1401b801e003407580dd003627242e689c28037003400780eb01ba006c06385cd13d1006e007800d0036003400780eb01ba172c07a8a1f09fe04762aa8a1081eb024404983bd10ba20fc047946881bb02440478093146a274c06e8a0681d7003c006818701d6173400d40eb93a6281c0488093302a26e206ec4af077903460478093146a274c2778a06818b031400686bb1c3a1af406880f501d6047406e83c31e0644c208ed717078651d489840eb83ae1ad439081d90ef61aec35e874d0e9e03aa07ac00d0d7603440478fe70dde0d747dc40dd8e665962068c0dd01a21ad400680c506ba0034007801b0e42023c07a85f90dde1bac7c58fbb03a2073c7ff40f5811e1bbc7db40dd81a21af435a800d0d760314007872103ae07643bd801b11ea17e406e40eb839a074cc21818525522f8c0db40dd839a03743a6902681bb1bbcc2940d1818a0034007801b0d6a034435d8721011e17e47f28f9503a2073c103877b276e1d343a4950b30ae3ef2068c00d001e006c35e86b50d761c840eb81d9039a1dec47a85f9204e1d3486f40c5818a1aec062800d0122023c35a86bd01a23e0c85788f50dde4242068c0c50d7a0034007801b0bf2155406e80d1146a28442e58be3143d03764df89d317c6172c4e340d1811e024c08e40c58122024c84480d1018a421a068c00f001a1c8400d8ffb0122024c2fc906d038a0772062c09101261d44841401b8122023c0498a25159e031c4e484af2939003e007976d00360314b5496d52b461aec20b808d01ee02440498ffb21061a1c0878113070e) (ReplayFast.packedGroup 6 0x341a13ec7410dea1c04971400d801a631a082c00d020909d600684e284e700349554247801a417a11fc00d097108de0068ca8844f0034150420d801a2862103c00d0a4107fe00696e883fb003495741f3801a21120f6c00d21190776006950082af00340ab4019801a00620e9c00d0f5d074600687aa839f00343f240d9801a03620e6c00d25a9072e00687e2838b00343d841b7801a48aa0d2c5490f2212ea0d0cfed018d06760f98c0d06a22dda0cac847128d061eab082872ef50616b6c82d682bb593c3b787ea82771a9410586a682670f2cae9411d856a4f2a08ac77d01dd04462a98d3281eb11d437e862c81df018402284750d1e12d48dd91e481bb3d844d4886f1f0d03466a596cd1699011606680d101ba0112075c0e101c6257a06ec0dd08da3c3c7b240dd81ba1a348b7846d18a2546c81589d904f204f463b86332d9a31acb43840917e903761ef80ab01ba012c07580ef050e266c24a40ef87be2abc24a40eba0324bda06ecc8d0d1a2dfc1438d1b29b6323a046c3ff011a261407740d59dc22f62022c0cd001603445ec8d83008a558416b89851e2901fe03f88570811034606680d1001600f2068c0cd001603340688c3b17b2360c87482cb28ae32441b4821f29b60b5a068c0d12e362b82068cbd51872012ca318c2e8017002c06140cd819a3612067c271055103365ed95610dfa1c045ed82870f35031611197b6810f43ac65582e921dd014e8cc8053010e04548678117215a3f1c0b5817520a24054a1f91591f8e0b8c175914b265a440a029c00d215a3f1c045937300a6440c80a80cd233a03148c78539019e1f54407919902d605ec8289037219e057408f857f01fa3ceca1e822702ae4564171841b062e0d6a062d1990116014c80a98b9004642b40bd815d018a12aa066d0ad0116014c066901501a20572066c08b0046035406684ab231d03562a280cd231d03460bd9198819f1fb48cc816b03964142066c00d31724614225806f0116014c80a9373220600ec8568fc70a1a4f1c25b87d503c221fc8cc847f02d641e413e811f0f61031629491851f8e14fc8ca8e9f089a44fc9e340bb88c63f5204ac14303b5024e6608cc7195a330a048c091198101865dd8d4b00c2024463b40619a960a1c34880612a36353a030cd4b0d3632f40308d512ac102463b19560811f366c0d88d8c811b0ffc1f087a1120a0b6cb248a9f015a0f4c1098f3c80ef1a0cb61404db1661c1cb9a401b827a01fa007d6ed017651340898444801b003400789150101003e026800f001a01dc2368da500361d0a03bc00f10b200343a18729113e27a2026c0cd009a0bb44e0404d912e20ec068808d019d006e3948aa4801f216406280d10036297444f89e51256006c06280d1123e21dc53988c1109a024404a800f04f20de4383859e80370314068891f10ee2304426880101220254047809328a6035413c80dd00360134a42837f05b60f6c4b6813d2e2202e4abd8e1523fe3e9200dc279125613fc42c884d11ce00341bc801b00ee1c14a14804b19f9037604a80911182514c42c8801011e298444f948513c20f144b240d5812a0244460945310b2003406a8a0514c20f1444f89e081ab0354007c00f167a013206ac4ff125610b400d40d19076003c04780d101aa2704abc899281ab034441d808f012658f44df809501222304a2989c710b22004047889f290a26ec170895681a320ec067c00f011e024c06840c59076003c0478093018a033c068d4691399033e04a8091118229f4a29850710b2033c13c80cc819f00345028aad078a01da066c00d009621341bc87010e81031644b808d001a012c0628a8b2e26033423689c0818b58c4006400f801a003c040408d812a023ca52401b90b22004048808f113e006a03bc89f13f1013646088590122025403b889f009901de42c889f13c90136a2989ec803752144ad400f801e245400d88590156003444f8695130d006e48a8859113e02ac4fc400f803626f40478093001e245441d958c8037114c006846d234a28d41f287830d9e1b44244400f801a012c39f872914350036007807701aa003c0068803115e285cb2f8a1a801f006c0078983001a006c007808d1392518440388750d8d003e006800f011e024ca348841100e51840628281009903163fb899e809b0d3c04780930189003600d800d01aa023c049895712ba01344a98281018b199438094ba809b003406a895d0036255c1a589528037033c046800f009a006c06a80c501a2050c70c813313d90346539803f142e128c45f9460819f0134046800f00360034048809512da259ca2988c910c2227c4ad80c58f3a0f1a03bc00d01aa024404780cf12b9013600d800d01220254047804d157626042208a8a809b0314046804d003600fc70c8aa8809b00340628971003600344b68077118e013203bc091012a528c4b5404d801a003c365801b12da024404a885f00ee0f6c026896512ce5c044b940c58036003c0068091012a024c2fb80c5130225b406894550b962324430807706de071416d8a91077603aa062c0d50036024404a808f018a2aec51a822314ae159c55240c58036035406294610ffe201c43a850b04460c22062c01b01aa024404a808f143e51544648809019d006e06280dd01aa28d407a801b159e51844018a8b115e050c93c8aa48037))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc3b782e326fe62bc15581a9044a05dc77984b530fa0a4a112c70b0e220e8c0b08e8e83e70fac992415f87d60c9203fc13d00fd034e9ce95ea81a31b443958a55160623747a588f1120208147b186f3064e07ca061c22501a60df2056c0ad016646941b78ac5292a596c0d1899c812300ec6ae87f7007635743ce873905aa030c2c797b28077057c048803b001208ec068803f01262efc59f8d5b0d161c9c1a8930681a308ec04880d1049a5b3458a424d81022454426823b0122057c3b1988f271a2d5a11dc081122a3e3c11d80d101022454426818716f90346004873d01a108ee0488081122a2134b9f815f2d9a08ec57e8b091da611b458b423b8c2a0244040891511ce1cf4004803d08da54ec7c78af083bf491c70e8ef682bf057c06180910096020448a88e7115a077c11d8475159a43642b987030c6209e41438a050f1e2bda0efc15f0186077c11dc03b05a9077e0af80c32d1a050c048803b0ab22d420afc09102be077c502415f8102245425a877d0f1e057a119c09b013a4ffa107c375205906ce7c780c681d74f2c063409180121cf404880d188da00f2048c1b30012020448f8877122a012c068809301d6083c0488c7a841f213497b89ab247103ae040891500963e3c14e40d1801206cc364945f04f2020448f8877122a1df4b46813d01a20f8c05c820f1c2a102411d8cf105f608cc0758561059908ee025894a836706cc0efc27928bd06ce0ef803b036607f63b18f6483670024063823b07c61b2c678824d03660d042aa81fd15c231ba126c081122e012c126863319cd093663793ed18d507f6040891f10ee246c3df804b0aaa31344ef8c6f0de62a6c83e842713b209fc14586f708de14c419581f7028207f211dc0c70102245446e86fd0df2020448a88e700965cfc4b48bf083bf00ec01f8f650ec6155463441b387c64e7c20080ca81d70114ac28cd0807700ec06880e587c6548c23685e5036203ac2f140d1801211f201dc081122a06c401d88dd0ec2034201dc03b0096020448a879f0362039436795b1081e2fca072c009122a246c3df877d11ba33ec3b0804508ea1bcc61480928077012c01d8a0504f209f201dd4590d96178c07080b1242e483c22a80f90b820024236879f03621ce40d98081123e21dc48a88ad00960b8c2fb873d060e0f943ca802b317e0934546823b0d56030c24596f721da0394010803b00ae53b40b681df07f24094a108f991f42475476c424da8b209342f1430788ce0c2410d9489060d0c262338a8d060e107c1a091e109b645c2183c09318c215ca176c5c306310bae2ac804485c31d2c91f41e1975e0782043d0eb010e3e5c7d941eb83d6566c0f7428387c2091492480af2b364572060cd7d041e00fa004c83701022454060877d001212d40afc15f0089003eb8a827680134b84a6d904b0012003c50295251a5256fc9f09040801f0024a6d873d04de003c1ef904b0d9a0a0c21c8e9725be0d7a141c00f07be1b3456f849480130a0c00786e105c228140048ff106ad002600783df0f420022170c6e1001e1b2c14187a107be0b841ab800885c30f7c017801d08a23c32141d4db2096030c39e80df29e217942c88f42832b4bcc7f4400f880a269402594db20961e8469382830046065422d93a5001e147a0cac19501850a0e061904b29b6269402584ad032b0eac072c0531a1d03060ca80e50d9a0302072c19507be03945028ff1092906560558d27248a119c0408915115a012c46e8cfb0ec61bfc2b98c7a81cb16fc1f095330bd2179c0ca80e50f421b2ca98966d1e7a101c3ca40e5aa6603946934195aa6603940ca86cb1a4d0656a9987a1048a03940ca830f0f2216fc0d891090e1a1afc4118ce51a4d06561ac8d2681cb16fc1f085e90bce06c43d0819509fe1b249b286e301ca523c07b42218e6e0882129ca0f0c05055e1018156839705fc44e41bb87b6293c5d2866704a610341e840dd9ae2037416b8695179903765e680dd075e06ec6bc8d472482321433e87631f2106ee0358bcc81bb35c461980dd1af21d7c0e587c081bb35c461981bb199a5cfc16b834f01ba072e6b88691179906ee0dd8d7105ae020448a884d179a0a1c97b80ab190906ee10b8d6d041615645ce4093998201dca888cc4812333b437b407780ee330c1c68093037611b404841bb998e1d7c5c58ca70d3a06ea048c091171506ee7c88cc08127024c6608c0117160d74bcd828305220ebc877409399823004b9f8cc480ef330403b8cc701263314b9f8c01010224542368f8f189d024e03b8cc701261b3c732840f189e0da410f8b8a812701dc6638b8b06860b842368c0080ef18dc3be81bb00ee024c5c541bb8e561b44a7d893b171501de368867f03761bcc48088e700ee2e2a0ddc52f040a1cac368867f14260c7408681cb10d24a7c1f881bb10a20bac5588f6311e6239c144807703e50bae86b92f683771cac368867f0c2a2384475942721ae193203ec6d10cfe1854040807d2c9a06ec97a87831236435c475881f0c9614b408681dc85d30f744d842e1ab66313a048c091189d066e2fb819b0b1e329c16ac559007d0b4ea9d954b030d042692f870724d103660fb831d0212204406c42b5a5460a9a158cc6921b22c3a157c081122a012c46e96470ec20332154cb2b20c50a8643481ca853b2ce463d40f581ea) (ReplayFast.packedGroup 6 0x7675a8dd3215a007204ac07900221c8404a86a904de374c06bcec302fe3a5a04ac04700f20044386870b0e4219ccb7580950706374a04ac1170116008c06b40798022040c90f87710ede01e404a93bc80f3011c0088103243e01e40618721090a369c2c885f707063aec4678eaa820700440618721020613243568eb48207004407cc4bf0185029e02180411c810256c0f851c808f0044c3e402f80221c841c1401d81861dc43b78dd3096e3aac2428ec5316a015c91140118022007404d802f012e54b4a8f40118ee21dcc3b387210022025402380a7092a0eac2218e29072e0f9491e813d2142040c07c825126e2273a07cc3ab096a141c07c84d309be13640858e8b1b7e57c47434103808e0eac0538011012a1dcc3b38443229a0e5c91e90a1027a100c71484b50ee21dbc081808104a22454625884d01f25cfc1d384df09b217e4090851d1d2615049b14103812a011c1d58e29014e1dcc3b38443072e38340fa8011080612d4093813b0c6e196c3308e9b1d1605542bf88711d25029e05380470276004207cc3ab1d1d029e008810301d2040c31b8047096a029c06f80e301f2095c0008dbf18fe38ea053c0950206029c0348773008e1d9c22180110c6e0464a028529094e3a3c39090671c5236fc7438e8b021650d208cc7730ece110c386870b0312134c7a081a51c5236fc7458e0d1a463a4a081c3ab008d00367088e311cb63a747578e0502160c9c296800c814f011c04a87730ece0cc4bec40698ee21d9c9b84047812a1dc43b393710022040c1978721012a12d4386876f2c161a941b1937f0cb603e4023806905ee1b02023c7210d4a00f4197937f05c6196c93283632c16011c0539067023604646f3411b870a0e2c0bb8e031c5a370c49c8e0e823336fc68c8e86814f3a741c28e8e808f0b8c090827901f21c84385876707ca1e54596811902ba06a402380a720ce38c4763811b1d7d029e39080a70faa1f2480d8db11b8a143423240a7832e029a0d4c70b0ece0f943ca87211bba37c46fa811b8efe046a0cbc70b0ece0f943ca8721283a155475482c71d5904863b887210ede141c090415d8ee21c843b78197140a048629390671bde549c6e64119865e1dc43b981a90c0d01a67118e3b1b6a377c726838b070a01a480d8e091c7e1f240fa8206820712d4008811902060574390960b0d4a0d8c31b80f903d6048472241eb8206004439086a509a641920aec7210e220bdc0ae86a48207004408c8095096a1c841ae82e32c161a941b1937f0c6e03e4a068b2d02060bdc0f58db11b6e37446dc81f900da14bc19092be83d7589c0f58e5d1cce37c412e8321056a406a0f5c72103d6579c2fc90671bba346471741eb8a5e00fc0f582931bb907ae03481f903d609d448c8de10642378a0f5c1b9028658446fc8dfb1a2e0c043e2410382320d741b1937f2c16025425a89ad020504866e68c7f1cb5040e3858711305a61240818dcc82331c343b79858812b02549868331065e1c2c3889367074103a626f8e8e812b10bc21c870b0e2262547474011896a00440908095022e0464089940d09d2139407481eb0e420a440d581271b6a388c0bb816d044907ae390870b0ee61dbc171829d03d646cc17395c7164e54b20f5c7710ee61d9c3b78dd31c6637cc74b891902ee070447c40e988ce044c08b80e301be1c841ac82570356092c6da8ddf1b46390c82391b3203614b431b87c51102126c24f85692a39025604a82d5012a048400884b50ee21c3438587210e1e46cc31b86772dd603a437285430a92315c2d886991d723acc80f8883111621f43e781eb1c8e24bcc4c41eb810664ac6e88ea909b63afa074c09501d2048625a87710ee61d9c3b7804b1d2e09f40bf817d05990256386876f30b20d8a008c4b50e1a1c843b7985904724c44932991501ee044c008803b007a098c1718095024257240258df30556143475541218e4200f417184b50a0e012c1554095807604640898721007a503459693110e1a1c3c04a8a0523620aba04ac76f0ee60c4c16c89ad0ee207ac15485b480231c343b7985904724c4493280f7281a645425a8113023203e4386876f053a0874781827905ee1b04b2798c9165a00447198dd31be639a472f8ecb00d2406c19082270f890046390801105c6044c090875f1b3e368404a891882431c843b783410ee21dcc3b38017244240ec09083e523ed087639080110e161dcc3b789ad06260b2c16c821d236640ec26086bb04fe1bac74d427f8e161d9cbb1838507161e5413f8dc31c5a383c49c926084ff1d8c3908faf2ac24b0210ec72100221dbc3b9831305c61c2c6d68e331ba609fc6f98e97002e01a480d8f0309821aec48c821d0f920e1476682071d4108e617d876f0e161c8416a91b314b203a63b987670756049c1ac835701d208e422142fb80960b561d58e96859b05dc0b68e331ba610fc47c40958e4235ec04a8d62805b1c8401642ab9ba6549c6f9429d8ee21dbc291872100220b8c13f829d0e4215545f086911b190a7639091bc85272464a93850d026d09fe6e98ebb288637ca13ec04b1d85093644581ce820738c472d8e9d1c8a040c193824c84af3fc41ab8290824f1c84148812684971c84125424d84ae0acc9d194168477374c06197b1274e131475542259c1224e46fb41a9829605241978f310372)) (q (ReplayFast.packedGroup 6 0x7e429795e7007e08a440588131152157c23b8abd1b1e08dc3c14047804600840bf8023004e00ec3678011008639ec7188ebf021a14bcaf3803f028625bc5aa80d90f05010e70281730041010601080111cf63a9426e86f11d8500be0bf8020804f008c01087710ece05fc30540238042008c0618027098612f4743956b1d15009e0118721226d008e01080ff01d23a5a010c02300221c840218637004e00bc0108dbb1cc6393c08392cf25661f1404284b52bfa1ab473f4021805e009c02180230082011c083807901861bc43b780110ee60a44551825500420c4469496270c6e02143e292b3302e01d203cc721096a1ab46334047804e1dbc008877300820a44551825506221c8401780430c6e008c6db86f10dde605c6e98dd5104a1ab432c888b096a01e2017c0270086008c00887730e421dbc04a82910622011c0418db71b7200bc6e986ad096a18dcad2882511161bbc6ea865900f1020e3b780110ee60a445518021062234a4b138721020e0b0c15b8e5f0d5a01d625a8e5f0c6e01d472a98070f8a22043fe8e570cb21bbc7304075a9ae1234ae48e571cb202e49a9814d111601d46fc4047804e004401180430e42398c727802f1cfe1ab4023811b1ce101d63e79834808f18dc00880471cea1ff40a98888808f004404140278046004439080470522099c99882e3052a018c01380751b76393c6f28e71005e50742628e7f053e030c73a808389a639ea03ac027008e099c14a806305220b8c998804300461c8403a82c3056e378472a8e5f283a1ab414f8e570dde19642698ec680eb011c998802704ce0a54031829105c6010c01187211b6e36bc6e2802f0105009e023933104ce0a54031829105c6010c0118721004e01d46d78dc50de2020e377941d1ba6375414f86591b8d01d631b86f10dde01d47558e551d5a24a432c8ea280eb18dc19687c50f8e22043e987fd283a37cc6fa86591bd5009e0088dbb1bca39c4013832c808f010c01180110e1a1c2c39080411b7638dc72780830cee011c73f82e3070657f4146862b00ea39c2041c011008238dc0118e4f1b76041c39080430c6e1ab425a8c7e80831c840118095008618dc00887730ede040c0208db70de21bbcc108dd31baa209435680830cb2222c25a831500f3371c80f87fd1b950106021872100460254081863700221dcc3b7810700821bc43778e5f1cc21ab40418659096a0c5472b94170f8a22049a987fd1cb2123472a404180861c8401180950206010431b9821103a4acc3e987c5093a12d4afe81270d5a01e4196981f1d55040e31b80231b6a38d449486f10dde390c72486591c99025604a81031b6a0adc71a4103857a08c204ac0111b7638dc1598e4e8107010c31b87210d5a12d40118011010636ec71b8e4f020e31fa041c67d0c6e1bbc0418db51c6a393449486591c85020e0868721035600ec09488f725220c74297820503da36dc02081fe808f010c011870d0e1619cc33b80470de21c841c1803d00221dc43b78e370356349c35d851d00eb133473d40478e1a1c2c01180430ce61b3c00882bf0c6e374c73f8e5f1c92092c08398210076207c09488f7252214bc0ee40438046004439086a52366374c73f8e5f056e1bbc766823b096a011c35d8ebb00860a4499882e31be648bc9918dc8808f1c848d986a5002239fc15b831b020e39a412e9908808701d4724402380221dcc390876f0536010c35291b32a2a374c73f80470046392418682bd03562dcc5b886ef0855008e00887730ede0994011404785c60a440088e7f1c920b9473440438206020c08c80830242049c0218103012a011a093c721096a1ab4bd840958e4200f41488637012a1b3c32d8eb504963924296803b04a20af402081290a0e510455993a8812b030c386870b0ce213643778ec6808f048402182910206020c04a865b008d0256bd884e50185011e02386370e1a1c2c39086710d5a12d43778eb71d5a39343fe936b0129048608180830cc219b43778ecc8087040c04180430233374c32d86ef1ba9010e081808300863ad432d86ef1d6d010e08180830c6e00443b9876f0086196cbd880c309ca573418a8e49091a010404a81191d75010e17181030c6e1c3438587210ce21ab425a8121024e3ab402187fd1106222c3e987cf283a02546fa84251c99049e3778102824300443b9876f2b9a0c5424686ef1c9a3af4020809502334dac9a94103810618dc0088e7f1b76198432d81071cea3a0c25f81031bca39ac1c2838b1cde382c1958201048e24c408c8e708207004473f81031c6e12fc06187710ee61c843b7809f062a00f40d582510a4e046e26c8e7a8207004439095cd084a0a447388de505c610ca041c0110de236ec26480c30cfa18dc3758e830cda39d427284e901fe041c00895cd1c6e0b0404187c70fa6040c6f280411fee04662468e7882071f2c408801102ee05f40b68dfd1c4a382c79c81c10aaa3d7a07fc0110de239aa053c0ab0079026e386870b0e4219c48d94095857a15ea03cce49002239fc3b987210ede0c546f9803d0356349c28380fe809f026c04e86c4808f029c6e2804f1b6900be00882bb057236ea011caa30521007617883a8802300bc00887210d5a004404a80231a4a01e400e402380f20044386870b0206011cba88dd300464812081c09500f2004439094f10d52) (q (ReplayFast.packedGroup 6 0x1de1f291ca802b005401d80cd2c6200566c18199002a34d46c1807f08e601da03fc0151a6a360c022875f0eca21541bc870526be11dc6a740778d1e617a00ac0151b05013e1ee836f158a0f3c38482dd033e03da00ac07f2faa008400a948300ee1d7c3e08c3a802b119c00a80d51921005648080770efa2adc01083dd009e1da40418015010a027c05a80b90a2630ec04487b727fe0ddc861825e8113119c16582f2810b0054027876900420f7403b877d0b8a2adcaaa80852afe022416e80f7033e035c309408980ee013c3b480210b8a0054abf9555010a26b461d84fd156e0224bc586f319aa0d0406b8123152e0be407b871b09061a8c36f86c0810b26b461d84fd009e1da403b877d156e008404a82df0112021204ac3dd012a1ea48ed8c1d249502561ee9249048a068cad4915c802b008403b94831876025416f809b0d9e1b4458382d70026005206bc3dd046a5a7200ac04f0ed22adc010894325062b1400a409b809e1da455b80212f1633544a19283319a02d427e84f907f60ba204ac04f0ed201dc55b80210f6e0224bc58cd512864a0cc6680b509f22a5a044c6cf0da20612041c04f0ed2008480b804f0ed200841ee8901156e020c61d932d0f6e0ddc1ea81a31bd21b3c042d2e717b1020e0278769156e008405c82db2c421edc1a083770de652543678f5280ff00bc5ec407980fe0efa03bcd4f008a12d48df8d82809f00344fd80208047154c0614021809e00843fb802280eb11d406140699a023232027c03b055d008e03a804f004601a458f8c5100ee033401d8cd50336050c46a8cc880ef01d40348023009e314458f8261199101a6027807500f22c440348b4300ee4b22034c04f00ea01e403480cc80f301e41758223191a125c6b34079844604540778c9303e655845bf4075809e008c66780c71afa03bc9768bd2809f01d4066875f009e2bdcab08b4c80ef0d4457b404f801a01d4066875f0046013c1b7807700f2288460291a507ca1034a4a8f1d239a007c01a88dd13fe24dcb2a8cd280f3013c03a807700f230dc8d2800d00f2013c03a8077186e2aac066836f07ca1034a4a8f1d239a007c01a89ff1afe1cac77d4079809e01d403b80cd0ebe01e461c956116d901e6066875f06de0b6c365945d0ec901de06680230ebe01dc66a80c51b0101de03b80c5009a00fa03bc023009a01da03ac77d008a103c02780751b022d2c73286cf17a61a7403c846d186d01e614081f107f901d63be82ea80d304545a6404f809e11b402783b30efa011401180690ab230da034c77d008a01a42ac8cce80d30114040891f10ee246c3df804b2f163bb4bb085590a62156c19581f707ee2a9c150404f8102245c52a80cc808f02ac39d804b0d924f9c7a786cf0dbe4a442e393c10f0e296a021c00d02a1008e01180210102245400494a7019900be14388d280471fdc10580c30d36008c6a5802d1696031c1478d64805b082c013c5590185008e08a8c930ab20822010cd83169e353c0a1814f17b1007639c8a328023189c01982df06ea083c21e96b2801b1c8400886ad0022007400680210e1a1c2c39084df09ae1a9433d838b1d1d00460068011004600b40138ec6805b0034017800d0042135404d4023803a00840b5872107063b0a00ec00d00460072013ce7b0dda3b0a011c00d0e42008c01696eb2366009a017c011005d010645481ce805f3b343778e7e805b008426f987c8047008c010870b0e2213549ea817f02ea00b441783a4805b008c00680210e16188449790ad0ede00443b9831500421dc43b38e8f1c7610d46f3817b1c5207bcc3c402380421c840178023005a010400680210e42135475a96eb236500be0068491005e5bac0218ec71c223afc761857f0c760372021c02f0042010426d817f001a004474d8e0d1d263a5c7438e6b063e080c086823e808300843b887670e4216440bd860c805f00843908023005b137c3564023801a00760088ec70dde39ea006c0210046010c0b4817f003a003426b84dd1d5e01047088ea51d7e047c06d400d801a009e06b8020801b19f40108023001a0a440b981790086009c39080692366411c023802f1c2a00b40a18040803b0084011876f0ee600341488055052a00442318169021e3fc4497870b0e220072023c00d0042015414a82670ede079a017c023004200340bc876f0ee60a4402a829502e61dc40088463285a07a4021892f0e161c3433b84d10e1e05fc087882309c260ec230400d804600840bf8047004e00bc543813d0086008c01080110ee61c843b78e451d86135c26e8eaf1d4a06ac18a830d021e05e40b483391c6238440fa811f01b63afc178800d0cb62cda023c0110de239ea020c0410041010e01080110ee61dbc0238cf90085011ec3a802080870084011817f1c8a009c39081aa804f008c01081790e1a1dbc0278027005e04f4021802307560084044816902fe1b3c2e3804b2522152401d870b0e220bc41d4833d01ee084c9568b2500223a7473d841d1c61010e01385c700761b3c0618043219a1a7a021c02300420044390817f1cf636ac76186a9215a61d431b865b1bde39147888e5a805f00bc0218022805f00bc011402780460084013804182fe010a013c04700421dc43b9813d03de42b4011802102fe12d402381b9004e00ec3678011008239ec7188ebf021a) (ReplayFast.packedGroup 6 0x9e431a847b0c5e185c30c87030c3e277c1ef88ad018e03242ba800b033605042df81d30756090440e8c1501464ddc00041a983120942020c0410abd067e01d8077009606243198cb880ef2da40c4807703fa31a203bc03b1a5e01f469580e5234a01dc3d9419b81022454426804b25ee0ac20cbc6cd0a46307c28e41898076020448a8ae104f20a1c0c490b311b9062607286cd05b602ac0ca41838b8213f42404111976604420b7c2d9157d054627f8522826f0544005411d887a18e400540e588fa012c040891511ce039431a84671a4e060c08dd2450015039623e973f010224540558f8f16c1028e040891511ce509c48d87bf1056012c15182a7068e0624b44408f8b62002a046c34902dd016602c8b512e2a5a0203cc4710185010eb4d8c7c807300e403c8043039d01e65ac8d5d028601e40d440399b1a35cc6ae8039020a366a03cc0430156336a021c11d007300e469e81970072010c5ac879f0362002c0cd8c9d1aba34f43b08ad3316604dc1b6836b08f211ac00c96bf112a171ca0c81ea8087046c3be80e5193900e601c81b10f3e002c6b987610ace010c12180e927ba030c39c8c43011a336ca6f956d03e1010e01c81b100161e7c0468b5903363274021803c807301e46c6803916b235740a181b7125635cc46a8c9c80f301e408d800b011a36345ac902f1aba050c6b981c91f1101e6005808d193a01e45ac902f249e357203ccc9d0016023466d808f00f209e497b884b10a6495445980a31ab906663d085c507c20482047c1b71b1902360e0808f15b20232047c7a10efa32740cc8d8d011e07b40cf800a833332741b48763033200e45ac98b31ab9066664e87a1001606640cfcb590337357439c823c83331e84074819a823b067c6cd4039823a023c6cd81b7023a066464e803919b6023c631827900f2066a044c089052906668e98d9a823b00e40cf8cda807307b46c68199007206dc6cd403983da06641d5877d0072392c3c48c9d1b1a2b6427f90a50ade2f1c9ff826d059635cc8d891a3023900e60cc83e10b7e2b640f38c9d034e15b4107824122fa3c5c01c419983e607fc1208e15193a06646b941ff834e090454141f39a7a065c0f6c41b039f336c0108cdb0383310c05581c081cb366c6ae85f7011e1d8c0728cdb11c6249c45788c7001654cc2e3824907c2170c95d40e59b3635742fb808f0016159439c879f0ec606e420d81ed07ca1e5436780e5039e090c9ee80c303e3310c6ae8ba32f2d03960728d9a83db336c2e181b903da56bc31441ed99b61d8ca6f8c4283d73f846ae41e7a5e2318a0eed13b0015019e0d182db05fe128436180670c3e373a0e7cc430ec634f43b2887719b60fa41f38ad31dda15542ab854b04e506de62181b716b2046c0e0cc9d0ec60da4471924d2eaa2f9a0dbcd5d0bee06e40a181b7205e02ac0d441b79aba050c0db88e3115e3e220dbcc430ec632740558cdb1f12568477641a9ad3632720cfcbe7033e106c01e8d010ebe499a0cfcc9d033e106cb3092f8833f1d8c9ce419b8aaa34f20ccc13d11aa357208dc11b23a6002a08dc46d188602ac66d8d7307ba1d8408d876b0f3e36343b289270b9221dc45988c7315a3bb40c6821b03d204f47c4411b8ec202ac66d84ed1ae6042c69e876107ba249492a8197023606642e3974731590666b098717052d065e2aa8d8c832b0f6cb8883b481af1b342e080d683130c7c19482c4830b195432f808282ff460c8bf8597212505f6665817d0dfa0b4c5c6417d999655845c641778d96088200dd2f7247209e400d41738362002a006c00d032905b600682ec82d3003418c415d801a504a0aac00d13fd054e006848e82a30034884414f801a294a0a6c00d2b55049e0069228824300349b2411b801a619208cc00d13b9045600683cc8223003451d410f801a4f62085c00d13f5041e0068428820700347aa40ff801a41ba07bc00d2ab903d6006910c81df003482940e9801a3fca06dc00d27b5036600696ba81af003491840d5801a4a12066c00d08bd026e00694be812b00349794089801a09aa042c00d0ef5020e006871e80d3166cba485fa80c31b2cc5491a505b608541788eee808b16f40054021801a5fea00acd0b0185002e010800b0482008400a800b075a1e94599869b07c2110c22480450b8a25141419422808b018402281110185018600a8045001655c433e869b018604546498d0700c1002e005801500d21fdc6674069804e011600a80830b1249cc0058069171e00542c4927300165f8466984b5008a00844f58f471809020e03484b5008a002c00a820b075e3324667927f171e17346568cd280d3002c00a820b19a1002e005801500d219f43478989018501a600a800b022a0334010875f2ac2020c1a0834f1eba09e45dd8b6d01ea213c0618bad13121a840344083802a002c08a80cd0ebe23743af87f7075e558420d886f1202109c20f86f302160fb41f7877f0da21b540db80011eba0a2c10685eb22ae3cc4795407f815a26b2034d03917ad002e0058015004201fc7a38c38801701fc00a8021187201a456a879d001634cc1e38d671e1e4adc0484069819a489c5ea835100fe30e48fb818b00d101fe04180cd0ebe00845ea8281131e32341ee836f00fd020e5ea877d069e0114171841b05021a741ae8335002901fe140834b25b1)))) (q (q (ReplayFast.packedGroup 6 0x4f41d5914d2ab63104a15942d102902869c780a0836f06dc0a080ed0492050c0f68a5507ae02020dbc143249a05040768249049e1e9c0db8005800a00e20dbd2f7229a026a0a0c2170282008c0db80d7046d06de0a08249042e089412787a7043a0d340a18281037a06dc17a41bd842e008c0a08143039617040f58249044a08741a6826d049e1e9c0df860d0b8e06f44618a55315a05cc07f41bd8502493441488bb2eaa0b2407c95fe836f20f4926914d306603020a0c249042e01040258563028205cc040875f037a0a5c0db41bd842e092411280d722be0a3a0a0c249042e01040a2814103e20894136829b036e035c10e834d0502457c04d9833037a2144429807b105620fc45982c505ea0bbc896825d014a09bc0e887d085371d84020804b0ac60a5e03c951c8527450c832428f81360cfc10e4225844a0702124c13d286e1e9c2e1824907c20eac003411383360a040234007889202140898305000d0a367588c5c85170a1c01c41f383e604442e4811c818712dc0614285897a030a141c55b018509fe26280c280f701ec061427d8992030a13ac4c3018509be23480c284db1a74061426b8b2615c2133c593251106d62c981b4801716dc005425f8b72002a12dc4ff0015095e280800a84ab16a4005425189f6002a125c5e7001506b60d6800a834f069c00542478b7e002a122c6a1073902b604b80ac8487115c87640918122357a0aec30502b908fec518a4c84770a040d84239828649aa11bc143039508d634780c282bf057c04d42338e3243d2109d0c70ea643520e3c0c72e2a318a051c3e506de0f543b291f7031a20240518201038d083e1098081041e44e407f4005800a6222118c00516a5010e00280428073001401c4227800a57da112c00523dd08860028436825b0014096421d800a47aa00bc005002d085600282d6835700140d54213800a47d2107c00523690836002903a841300147fc4207800a41c2102c0052101080e00295ae84030014c6741ff800a60c20fec0052e0907ce002971c83e300144bb41ed800a25f20f5c0051a91079e0028c8683bf00146b741d3800a31520e7c00519b1072e0028d2c8393001461241c1800a2bfa0dbc005167506ce0028b0a836300145f041a9800a2fb20cfc005135d066e0028c2c832f001461f4189800a302a0c1c005189105be0028cde82a300146a14135800a328a08ec0051af504460028d9481ff00146b140e5800a31ca064c00517f503060028c7c8177001450140a3800a2c8a04dc0051631020e0028b84810300145af407f800a2ed203bc005186901660028bce809f00145ca404b800a2d22023c005178501060028b408037238c492924d25ca006a01dc3cb2d49006649781ca80130dbc04140058076002401d804f07ba001405598ab00321b2c1e282db00fe02b4b8896272c42389c6e7926504be405c7c04019815611f2007d0ad272e02ea006cb8316890026025807700310016002836f00b1001600680050e7a349c01e4005801200ec364800d0c3e1cec04180811226474448d87bf0096026c03b873d008e060c00286cf01460104afc40058c3e533400297890ae204d409c800f03bd010600480470bee00ec03b84b5001a020448d87bf0096026c0518783040a141c040891b0f7e012c03b9173139630c437985d706a60c740204047807601dc00680811226474448d87bf0096187c04d804717c61b3c05195f922e629a461e40478076003430f873b010615840408915118201dc39e800b2f122cd42cc859b09d6063479b800fad9e00f2004c0090e7a164430f823300260034007803b05221cec08186c901061584040891323a22454460804b007a1ab40558f4f05ce443c70b811d02510026006808112361efc39d804b013601dc39e803d0d5a00240558f4f008e1b3c051d7991889003600680a30b82004c83486cb0c3e1cec041804b0e7a0304356810305ce032451c80b702a1032601d80770191030601d807720d2187c39d804b01820326913962a818305bc08840a38c3e1cec02c80698106596c25080a3309501660258077007600665bd962a801b1b2c30f873b010615840408915001a00ec0348059014600640d940a387b6128416d80fe8033187c39d80830ac2020448a88ad109a244c0258637013601dc05187250b9a351454a8c831a6215d42b9828515860504aa2846b04b60062051c03b00ee2dec456884d0c6e026c56d8d5f1a7e327c6ba85750ae60da4142872902824bdc235890b04f6006630e801880b30034040861f0e76020c2b086cb007601a402c85af00ee52545bd930280b3244c8e8807700b101a648991d1122a230403b800b166a16642758059a8721b3cafc8d8f0aaa34fa006c6cb0c3e1cec04185610102247446d8915118201dc01d804f07c6171405c800d00b2002c59a80c1243201a202cc6cb001a41a430f816f09fe04440cb404f80ee00ec025964728e1003e0408915109a01dc39e800f2e2a01641ee804f06fe171407080af027a181a04dc077007658c45f4407d8136055203bc04b00ee18ccb18803b00fa45bc040891f10ee2454025818918ea067c1b788dd01ca309c4ac407d81ca45bc03b804b00760624055863318ea1d7c0d4827900fa0084b0e8b0e80fb01dc0c4916f0156012c040891511ce0394365803b0c6631d403e8c710352) (q (ReplayFast.packedGroup 6 0x9e420980bd0365001600b807f0056141c3be801b0eca21dc00281b3069e537c77680bd0eca215497b80a4800b11b403f80170eca215400280b080ff006c0a18109028616aa00dc01b00fe09e4041802b0826044a041c07f00360044089407f8106006c00b804100fe03fc008875f03361d948fb80c523ba21dc42183ef04a6109a03fc46d033601fc3b2860310ee210c8e3842680ff1d84380817306f200fc42682232f69006e00b804101821d8c00d80ff00fe020e1a8804680ff1d8c8fb973907ca00fc1f980eb02e5013e03a80a68037024c00b81470081005e00d802b002e05440278183017201de09a833f0351013e1028011026a5a6c09e8c6302de0f8c03b862907d2081c3b28877011a109c10d81e9031a520412c82e300ee06e40b482cf0f5220d42fb88110aae08a200bc017009e02e43af801b005601dc03f80830192066c09683690eca24248fb925f11ba318c314887710c223840a289370eee08bc05186f112d1020e05c80ad0ebe1d9442a8039030e020a056c07707c6005c1f5862880ff005c02780b9003600ac03b80e503920fac1f181690f5202b410d916b10de4be403f40ad87d6250470d818d027a3faa00bc75f002d013e05c80ad009e074a056c0b90ebe006c1a791f707d607fc0728039044e02b2051c189011a0ee40c58816803700f400d80390172028c04182072ac1028e05c81b901ae074c11680e30072028c01c80b901a20302071c0c10efa032407187610e02096ca9e8215217600e2071c34f0a0e2374a6f886f1dda089c052c1f7121220fc30191df05ea051419180fd014a0fdc43187d081af00f400dc763003503463b0825b03ce54f4a14821508ce0b8205ec281038102de0ed88d5044e0322058d2f702220dfa054c199005501f60d9833f038100ae015807d0ec601fcab080388057155401540a7846a4792015c02b00fa1d8c08380388057029c365879f02e602a439b86db0056187cac8953d04662d1c07b40a980fa0da410a81730152087c01c40a986d21d8c02c872f0ace559c01c40a7807a029ca6d80d0814f065c11d8c6300f9013e19f804e81431c04050837880fb01f4053807d01ca0324041828100720834c2f8477018101f6236807c81475584041407d81ca01f4a3c88af0182159404f80c70f3e05b408885770071027e2aa80e480fb11b40b980e50aaa031a034c0450231018e10c941480c305fc13f8ef480bf2a8c1328c5a80b7121436697bb075e1fdc9e28ec50ef2171402285110a320a643668013135a54f49dc81b5071e014677a80f9231a42542cb918880530ebc02d8f2d00a200a48c74051af761dac3b483af243e09fc028918480b75eec3b58769075e00a413e8f25243e09d47918051890a607c2914029850a03e4796401f88da0046012836f292a00444d6801f0256017c014401f8022588416d83db2e2226b413c91a506de5254b5b86cb0072009400f838924ca62c408080090c3e46ccb1380d704b6083c3af8f5c803f0044b1082db07b65c44b05801f261a060200fc011135a09e41b7949507b60b6cb5b91a50d9600e40128131073641640148063029a01a430f86a523663a647ae401186de525416d83db2e225adc8d286cb01ce00e4012809f0022016c00f8051016e01740549059158a018489e8bef04ae1c641a0808f25ba048c0dd80a304563a547448e2b275e3a3202dc02500220dbca4a82db07b65c4436580e7005204e4098807d04d2389a014c36f292a0b6c1ed97112d6e1b2c073899d05fe389c080807c80230dbca4a82db07b65c4436580e7004a004400f8035035a016c05e80e30051016e36580e7002200d41b794950272007c0aa81ad234a06341f282db07b600940588ac500c213e4361854700b617040fe81f30b36230c46388af127a470408ec0ff023a050493c405b8d96039c0aa81532716122c3d4860f0c0a05e435284e880230b6c01283db00b600443db8f4c80b70dbc16d91a507121b2c034899d00b606520a6c04504b61472091c077007e08c41048ec08223026c0a180c081d707f48f340dfa81e16740c7804080ef170c1238761124a495403b80df01d6155401f40eba81e1424b9d40df848e1d843b2885501721714072807f1da600e203bc0df0ed6171c39c879707ca170c12387610eea02e43bc807701d617240e78325018d03ae12387610eea02e43bc81e7064a05f203bc7610eca215449292e500ee17240e780eb04ee065c17291f680ef05f4a6f807681bf170c0f98246817300940534029805262c2056c47706a9019e123824b089d009623683dd017200842e180252046069c0d191a500760f24365806701be102c0569621261a30544ce8e270e7601f40a6826a81bf1b2c0128423135902e605c8247034e0f7416d8f5b02d20f4c04e825707621ea205cd02301be06c405c818d01be00e40f981df195a4bec5d88214820f55840d840df81be02e43af91e881bf063405c945509d61b2c0558066817302e406f815081730b6c36580b90b8a042cabd87a9020e08fa06fc5550221035e82c81b501be42c4091803c81a3034406b81aa81a300e48d981ab01a20854076842081a3085430a80ed00fe03440b980470aca3d42068c19f05c6085420d81a90ebe03420d5c0ed007208540d590b48283050c04040ed82821e9c12793dd0b1603b40db82490082) (ReplayFast.packedGroup 6 0x1208dc0070249046657380048227001c80e4111800e49ba01dc0070075041e1228004820b001c0ce40ff800e3c9a07ec00726fd03c6003926481db001c98840eba4b60012072c66b0009038e686800481bf001c5d240d7800e293a069c007302101c6038800481a3001c98d40cd800e582a064c00726dd031ec5d8004818b001c79840c1800e373a05fd44b000902f690680048177001cc1640b9adaa001205bd70d000902ce0038a9c8163490400240ad800e49da055ce65000902a69098004814f001c48840a58b1e0012051c58d000902863ce8004813f1d1c002409b8e660012049c00719ad02460038b92811b001c049408b800e32ca041c00708310206003836280ff1a84002407d800e0d7203dc75b000901de3ac800480d7001c6034069800e2ffa031c74d000900360068af480b30ebc00240578eee5c0a026c0071fc5012e39a80048093001449780290cc24f1400a40478afe055a022c8ff22ba015c76298b50eee2654aaa400f801e0a42021c0050f3a1ccc94b82450f261e542548062808314f4002402d978a2f44003802d02862e5cb2f88d503b622d45c3827910ee0dbc5b78128805b2f445808563005a1d8485981a72046001c1488129033a0d7471c402d800a2fa4a8e96fb08ce01d45db858f290600ae0038291025206741ae90f2803b00fc6c78075046a131cc2f400d800e001400680930fee0ebc01f8223003a0d44363802b10da55848e8802724fe0244bc98d5a803b001400380930fee00fc1118027000a1fdc01f83af24fe163c5df8bc1241a46dc00e402b800e38ac4888e6c801b3514006803f00431fdc002400d800e0014006809304460ebc00e920d0b1e009a00ec00701262f1401795ec801b001c3af80930446034c5dc4007800a0eb4003813b0041001e0029347004e0014003801d005602ac859821717925af401f4007800a4d1c003800d005a009c076803d817e00fa016c00d01560074003806b16361d8c016400d800a00349a38007004e00f40219627278a584480780750081010e0029347000e49cc7fe921102ea43b4785827f21f100f60029347004e00f4020c217007d00f6055801d00810036055801d050e2dec006803d00832dec084403daa5631ea006c2870156007400380ed16b6003401e8143007e098463d403d800a001c14380ed268e009c5a8402d803a001cab08b5a805703b40038b30803b00140168005000e01043fb803f003a031c01e802b16a201d47704041800a00f43fb801d018e0da401f8143311e214c45985750ac601049a38043043e0372021c0050fee35aa020c0050fee007406380050fee00fc39887a5047a1eb4233807500f2046c69b403d800a1fdc00e80c7000e00fc57c8143311e214c45985750ac62f22003c241000e085c0024007808a00ac0f080450056121400283e10f4a1124022800706ca00ac9cb8443066206e49398021007a058434d95d2807b005490f95bd252e000401e8d29279d00f60368a47007a01ec13f90c522fe41248c391830a6e07d419485f904e500f677e8f231daa3ba4115804903ea4372003c005008e00ac022803d07c21e94224844300960c140598007008207640f18181009a056400283932ae2005400d8042809b121c22c8457021d012e00280470056011401e83e10f4a1124221804b009a0bf4b5581d5090a00141f087a5089200f417e8041008e00ac00a957100864a5c9b4404d807a0f849f1404b83de07940c081330689011e00283e10f4a112401e83590056110c9398175215a022c01c81ef138a0f2c1a2403d800a1e941f0844308920cc49458837000a00ac022848507c21e94224935d08864a6c0dc82170976005401e921f1756291c20880470932233c87e40479e563c2c77e822b1daa07e48834043802a010ca3a8060808b219c0024043a7aa0052020c0050f4a04da01ec29121f243146b49182807342b4c0d402b84160012012cedf01f24042010d5710009007e8c380c32321006e0028733019a09ac093401784c662fa008c0f124e90016002801f002e008406483df0176004408884950035007e00b8011000a0b8c00f80410182044c02383d9069a00943af8761014203fc0e587a1008a0482012c01f008e0d341718113002e030400296e523bd007e00b801f03ce00860558004803f0b8c00b8011000a02ac08880b6802f1d8c1b480170eca21541bd8011000a03b41184017802e00443b1892711660da4010801f020a62cc02540218022047200fc04104c207aa00bc0110ec6249492a80170b8e0014015801f00d2037c3b28855124e22cc1d9841b03fa32c42cd804103e2012c0c8819324f248fca69929d028a113440781c5016209ec0e0401f802201f400887630eca21541b483b3016262cc0894017aa660012008c0050152005c008828b18c5004600f813d000a00440108025018e090470a809e802f00440028021008e06c400b81a8803f0044012801b8086081c08440118172004400d80770305006e00280ed003601ac01c401b808e06c400bc10500b100461038220800b001400880170402024c0c4817d00720a240ed4011802e0014100969b003e074a002c03d000a005c00886cb040e006c040820302bd006e0028011040e013400d400580561b2400b807f000a1d84380825b2a7a085404195e50071020e01587630136))) (q (ReplayFast.packedGroup 6 0x3b7c9e2848502b6573c28380f100fa05742f980508023007c00380a5003a00a4031800b0096198402480551e163b14242811b31821b3402d81811dbe0e540088185029e0e3c12a4017803e001c052801d0052002c00d8661002e48448768014802f001c052801d0052007c00d86610302005c012401b800e029400082b3003603e413f80310956512469490f88063001c0528055278a43ea00dc001056e03c4ae793c504fe453a00bc007014a007c00e80290cc2005c0788049001f03e40074017803e001c052801d00520e54330815b0be6004600380a500960172005c01d003e001c052802900c6004400581490296005c00d90ed316a1214121803101b203a45e3401b800e058400f80a5003a00a40258015243e19843e6939901ea006c10880338072097a00dc00100da007cb6d801d0c6e020c0688317209e573c152852f005a207c02982830399005e00380110016058400f80a5003a00a40638661002a001c008800b02c2029400e8029003e031c32d90ed160e1212008c01f000e029400e802900c6059c00880c70fde61dc33080b7002a121407480168023001c052801b090a004200dc007014a0074014806301d2042c00bc027038d004600f8007014a0074014804b002a0784330865300de0cc419d8d292b9d002e00380a5003a00a400f804b0302056400583930022005400d810303ba044a008c01d0302002c1cb8001000e0e4c052802900c619f40258485278a036c2838e15021602d403e8113015a000ca248050801700740c0815902b6001c052802900c600440f2801731023ac4242851327360c0c005810b0065005e00380a5003a00a400f8015243e198493680170073001c052801d002a487c1c78060802300740c0815902b6007c00380a50052018c025803903b2075c04281af002a487c33086532c5e49b4133808f00222cb43f085f0807300740c0801f000e029401c828d1d621214ae985070eee55549de934900a2009201cc181000e0294014804b007600e400a807d0cc20f8cb1795d28077001c0c0952102b2056c052802900c6171470a915d02160a443bb826700ca149412889628073060400380a50052012c00a81e10cc2573cb1780fb0521007600f804b000e007401e816b02ea05ec85680690072011416880990cae046400c803f0caa19841568023007601343f78075022a0b8c02f40238616008a01fc01f003a00f4003816b02ea05ec01c8099003242b4022806900960dcc06396db2bae00ec1f18022807b0294003401d800e0294013801d007e1d7c027803d021101a606280cd0662031a00cc04b000e34a400c40039c02401c001813f1ff900ce1c7803280bb005424280db0a0e0174028400980962b249cc839f001203ba02fd049201e3efca1f90c480a717442ec8bc880a3001c052802900f2014407c8f2b0456602c76a4051a31a3f042fc980a80670144a1582670b8a023a00fc007014a007c0148007014a1a9a00fc05f000e0294025816b02f642b40ba8269003e0dbc4bf80b7074a0e8ca6e947b2a2a6114acc8033006e045c13581dd00a645c4943805702020f52029c30b000e0294011401f800e05ac13480a5215a05ec02f804b003e031c1d1947b2a2a0dc425880e521a64a54a7680e1010e62e402694cd00d61554034401f800e029405d98b9022612c435393b500a61bac00f406f8096001c0b3808a80bf001c0528d2900963fc400c86a70051015600380a500290146028825e809b10ec06181208047008c043802718410106c608014805f1a9c058402b844608e200bc2470015001e0208006801f0d848a84007801e5fc400380a900fe026c03b80f1002e045c9cb90ad01fd005e04689a301a5003e00380a900fe19648c5800f0192045c046400f800e02a432c918b0cb6000404d80770eda1da403f867d0c6e45540468e91215a003c7e28f1121fd001e05e8007232e2cb4008811d01025fc2003c007002e037405e805f0b8e3a4401580931b16364c017983d10de4be2015c5cd2ac2366200bc0bd000e037402f80c11df245540158017231601bc29c857f209a0154000831b05720134bf7919909ba058c8c090cb0ffa04340fc824c80bf00b42e68bde80ab033c869404dafde4dcca814007817a013406091550056001c8c58017802e53c2003c07b2332013405e80c122aa01cc000802b00be041404f876b0c86192402a8089022217340034089800202f42e38e9105c640c48a391110d760b6c0799193016649b41d0808f06ce165202ac0bd01ce01cc06097ef2a0601541b9829501120a444ce8122820b027c05e80e700e6030401681052fde540c02a8373133a0a54044812385b23c04936402b8b8e02f43b487750d961ac403b802b02221c542e9808e80e702f4a8a84cb067a012c13881650ed201da026d19b024601cc368804d0ed2017a026c0bd009a017e0258076809b1db4a8a802b009a543c02f4123a33601ec8cc85c7017a012c03b87690eda04942598123006e34a4c22804d22f600aa092c0f12fe1048e05e84b10966135c69498250da200b203dc67d00f504868ba914f083a431208ec011296d034e8c0827f1e51023607c8f2881170e941cf836f01a501ee025807a80f319f408e800581f2001203ac08d00ea01e40454007800e2e42002c213000904766828004805300a4002405b80b6) (q (ReplayFast.packedGroup 4 0x26002800f082e1054058801101c6198408384a9006a1174329810f20b634a4001921f0042573c28f81e08007008485680fd0d0e573c0c081e1015e630a000c0050022038c0588107001e198422e8653021e487c0008009076d000600280a10022038c05881070952003c2078d2920b61984000929701721174329810f243e0084021841507ca012c00183f5022e060428f921103420f8c0fd8066800700dc00280b10cfa000c18580cb07824842008c015000a003c207800702d642b403480110032005c00d805720ca19bc0658e1c80370014058802100461ad483280bf0db60e441198184802f0a4c0024011805e0012007c007000a02c402580ab252e003c00a816b018e1fbc06a80ea801f0014006c6db0155002e00280b1238a09a2002c0050146001a002c00700160294002802d001a1d7c0278bcb15f602440158bdc800b007c00380a5003a00a4005800502ce05c406f80d7014e4e24037865b0cc20124012812f1486047c29d800f1e363cac792810d063e011a002c01f000e029400e802900223bf400d86610009004600b8011003e001c052801d005200c432c8f2f1482001c052801d0052007c32c921f0016012c07880ed0be6040ca2481c306de3c1c01940318096005c0088373000e029400e802900c6002c02080550302) (ReplayFast.packedGroup 3 0x16400380a5000a00bc0068005000200bc001804b316a00240058393012a12ac832400b800a02c426583970155002600098b5000a02c400480ab09960e7a004c005005e02fc0008003000e51240028021081e105c005802f00960694a0a80f704aa01c2001c001090a0014009802e800300840008097013a3bac523802714c9000600280b10142012c0078417082a004407181070ca61984254803508ba043c82d8d290006000409e800907ea045c0c04009801e001400880e301621984083845d0ca6043c00a8417082a12a401a905b1a52000c90f802100124a1c0114015800a103c025817701dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38470 : (runProg 6 (evenMask 217) (s38470,get4 s38470 0) p38470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h44 h46 h54 h56 h64 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38470 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R Z7097 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z4415,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u91 Z1584 91),(R Z5237 u106 106),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2487,(R Z6131 u28 28),Z2487,Z2487⟩⟩,⟨⟨Z164,Z3642,Z7332,Z164⟩,⟨(R u26 Z875 26),(R Z4571 u106 106),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1739,(R Z5552 u107 107),Z1739,Z1739⟩,⟨Z2668,Z6527,Z2668,Z2668⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3827,(R Z7528 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1114,(R Z4920 u84 84),Z1114,Z1114⟩,⟨(R u117 Z1911 117),(R (R Z5674 u107 107) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2944 57),(R Z6789 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4119,(R (R Z7744 u28 28) u44 44),(R u76 Z593 76)⟩,⟨(R u91 Z1368 91),(R Z5108 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2208,Z5821,Z2208,Z2208⟩,⟨(R Z3232 u64 64),Z6926,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3503,(R Z7167 u44 44),(R u65 Z22 65)⟩,⟨Z772,Z4440,Z772,Z772⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5261,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6286,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z267,Z3689,Z7367,Z267⟩,⟨Z940,(R Z4615 u107 107),Z940,Z940⟩,⟨Z1791,Z5579,Z1791,Z1791⟩,⟨Z2700,Z6594,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R Z7591 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z4985 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u104 104),Z5700,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6837,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z629,(R (R Z4165 u84 84) u114 114),Z7774,Z629⟩,⟨(R u91 Z1389 91),(R Z5131 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2321,Z5879,Z2321,Z2321⟩,⟨(R u126 Z3294 126),Z6969,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,(R Z7238 u28 28),(R u1 Z38 1)⟩,⟨(R u76 Z796 76),(R Z4478 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1654,Z5297,Z1654,Z1654⟩,⟨Z2625,Z6370,Z2625,Z2625⟩⟩,⟨⟨Z297,Z3735,Z7442,Z297⟩,⟨Z986,(R Z4651 u114 114),Z986,Z986⟩,⟨Z1828,(R (R Z5611 u106 106) u114 114),Z1828,Z1828⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6691 u44 44),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u26 Z450 26),Z3899,Z7637,(R u26 Z450 26)⟩,⟨Z1182,(R Z5019 u106 106),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5745,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6878 u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z663,(R Z4215 u106 106),(R Z7851 u44 44),Z663⟩,⟨Z1475,(R (R Z5152 u84 84) u106 106),Z1475,Z1475⟩,⟨(R u126 Z2388 126),(R Z5991 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3337,(R Z6994 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R Z7287 u44 44),(R u65 Z70 65)⟩,⟨(R u1 Z827 1),Z4523,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R Z5526 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z6446,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z321 71),Z3773,Z7488,(R u71 Z321 71)⟩,⟨Z1070,Z4702,Z1070,Z1070⟩,⟨(R Z1865 u104 104),(R Z5653 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2865 117),Z6740,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z576 76),Z4075,(R Z7708 u44 44),(R u76 Z576 76)⟩,⟨(R Z1232 u120 120),(R Z5059 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,(R Z5781 u106 106),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6897 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z695,Z4379,Z695,Z695⟩,⟨(R u126 Z1542 126),(R Z5176 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2431,Z6050,Z2431,Z2431⟩,⟨Z3386,(R Z7031 u44 44),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3458,(R Z7124 u44 44),(R u1 Z9 1)⟩,⟨(R u71 Z736 71),Z4422,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1589,(R Z5241 u114 114),Z1589,Z1589⟩,⟨(R Z2502 u104 104),Z6178,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u76 Z185 76),Z3649,Z7340,(R u76 Z185 76)⟩,⟨(R u26 Z882 26),(R Z4586 u106 106),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1761 u114 114),(R Z5558 u107 107),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2673 56),(R Z6539 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z342 7),Z3833,Z7550,(R u7 Z342 7)⟩,⟨Z1121,Z4932,Z1121,Z1121⟩,⟨(R u40 Z1925 40),Z5680,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6795,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4136 u84 84),(R Z7748 u28 28),(R u76 Z597 76)⟩,⟨(R u91 Z1374 91),(R Z5115 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2285,Z5837,Z2285,Z2285⟩,⟨Z3245,Z6933,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3510,Z7179,(R u65 Z26 65)⟩,⟨(R Z780 u12 12),(R Z4447 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1634,(R Z5269 u106 106),Z1634,Z1634⟩,⟨Z2570,(R Z6310 u28 28),Z2570,Z2570⟩⟩,⟨⟨Z285,Z3696,(R Z7384 u44 44),Z285⟩,⟨(R u91 Z954 91),Z4623,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1803,(R Z5589 u107 107),Z1803,Z1803⟩,⟨(R (R Z2716 u84 84) u114 114),Z6618,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z402 1),Z3875,(R Z7596 u28 28),(R u1 Z402 1)⟩,⟨(R u7 Z1148 7),(R Z4992 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R (R Z5711 u106 106) u114 114),Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R (R Z6844 u28 28) u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z637,(R Z4170 u84 84),Z7801,Z637⟩,⟨(R u91 Z1393 91),(R Z5137 u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2332,Z5931,Z2332,Z2332⟩,⟨(R Z3315 u120 120),Z6975,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R Z7249 u28 28),(R u1 Z42 1)⟩,⟨Z800,Z4485,Z800,Z800⟩,⟨Z1658,Z5312,Z1658,Z1658⟩,⟨Z2633,Z6394,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z305 7),Z3741,(R Z7447 u28 28),(R u7 Z305 7)⟩,⟨(R Z996 u28 28),Z4666,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u40 Z1837 40),(R Z5617 u107 107),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6699 u44 44),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u76 Z467 76),Z3927,(R Z7649 u28 28),(R u76 Z467 76)⟩,⟨(R u56 Z1191 56),(R Z5027 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2023 71),(R (R Z5759 u106 106) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3103,Z6884,Z3103,Z3103⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4227,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1485,(R (R Z5158 u84 84) u107 107),Z1485,Z1485⟩,⟨Z2402,Z6003,Z2402,Z2402⟩,⟨Z3353,Z7002,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3611,Z7293,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z845 65),Z4535,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1714,(R Z5532 u106 106),Z1714,Z1714⟩,⟨Z2656,Z6486,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z3778,Z7499,(R u71 Z326 71)⟩,⟨Z1082,Z4707,Z1082,Z1082⟩,⟨(R Z1869 u104 104),Z5658,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2876 u120 120),(R Z6754 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4086 u107 107),Z7716,(R u76 Z580 76)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5063 u84 84) u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u57 Z2097 57),(R Z5794 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3201 126),Z6905,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z701,(R Z4387 u107 107),Z701,Z701⟩,⟨Z1556,(R (R Z5182 u84 84) u114 114),Z1556,Z1556⟩,⟨Z2443,Z6071,Z2443,Z2443⟩,⟨Z3422,Z7036,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3472,(R Z7130 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),Z4427,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1594,(R Z5248 u106 106),Z1594,Z1594⟩,⟨(R Z2506 u104 104),(R Z6218 u44 44),(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3663,Z7350,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4594 u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,⟨(R u56 Z2679 56),(R (R Z6555 u28 28) u44 44),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 Z362 71),Z3854,Z7564,(R u71 Z362 71)⟩,⟨Z1126,Z4971,Z1126,Z1126⟩,⟨Z1955,Z5686,Z1955,Z1955⟩,⟨(R u121 Z2953 121),Z6807,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z615,(R (R Z4150 u84 84) u106 106),(R Z7753 u28 28),Z615⟩,⟨(R u91 Z1378 91),(R Z5120 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5845,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3257,Z6939,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,Z7193,(R u65 Z30 65)⟩,⟨(R Z784 u12 12),Z4463,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1641,(R (R Z5279 u107 107) u114 114),Z1641,Z1641⟩,⟨(R Z2584 u58 58),(R Z6334 u44 44),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z289,Z3712,Z7398,Z289⟩,⟨Z971,Z4631,Z971,Z971⟩,⟨(R Z1816 u107 107),Z5597,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2748 117),(R Z6639 u44 44),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3879,Z7615,(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R Z4996 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5719 u107 107) u114 114),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z3045 121),Z6853,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z647,(R Z4182 u84 84),Z7817,Z647⟩,⟨(R u76 Z1439 76),(R (R Z5142 u84 84) u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2342 u125 125),Z5970,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3321,Z6981,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,(R Z7255 u28 28),(R u65 Z62 65)⟩,⟨Z804,(R Z4491 u114 114),Z804,Z804⟩,⟨(R u1 Z1672 1),Z5513,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z6410 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z309 7),Z3756,(R Z7457 u44 44),(R u7 Z309 7)⟩,⟨(R Z1049 u53 53),(R Z4675 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1848,(R Z5626 u114 114),Z1848,Z1848⟩,⟨(R u56 Z2830 56),Z6715,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4050 u84 84),(R Z7690 u28 28),(R (R Z514 u12 12) u27 27)⟩,⟨(R u56 Z1200 56),(R Z5036 u114 114),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u40 Z2041 40),(R Z5767 u106 106),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3116,Z6888,Z3116,Z3116⟩⟩,⟨⟨Z682,Z4247,Z682,Z682⟩,⟨(R Z1496 u125 125),(R (R Z5164 u84 84) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2411,Z6018,Z2411,Z2411⟩,⟨Z3372,(R Z7018 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3616,Z7298,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z4555 u106 106) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,Z5537,Z1723,Z1723⟩,⟨Z2660,Z6502,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z330 71),Z3784,Z7515,(R u71 Z330 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4907 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1894 u53 53),(R Z5664 u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6764,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u76 Z585 76),Z4095,(R Z7729 u44 44),(R u76 Z585 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5067 u84 84) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5802 u107 107) u114 114),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3205 126),Z6915,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z705,Z4394,Z705,Z705⟩,⟨(R Z1574 u27 27),Z5224,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2451,Z6090,Z2451,Z2451⟩,⟨Z3428,Z7059,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7145,(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z4434 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1603,(R Z5252 u114 114),Z1603,Z1603⟩,⟨(R u57 Z2516 57),(R Z6254 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3674,(R Z7359 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4599 u107 107) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1787,Z5570,Z1787,Z1787⟩,⟨(R u56 Z2683 56),(R Z6563 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z368 71),Z3861,Z7586,(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z4977,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,Z5692,Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z6816,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z623,(R Z4158 u84 84),(R (R Z7764 u28 28) u44 44),Z623⟩,⟨(R u91 Z1385 91),(R Z5127 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2316 u46 46),(R Z5856 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3261 u125 125),Z6957,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,(R Z7205 u28 28),(R u65 Z34 65)⟩,⟨(R u76 Z790 76),Z4472,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1649,(R Z5286 u114 114),Z1649,Z1649⟩,⟨Z2616,Z6359,Z2616,Z2616⟩⟩,⟨⟨Z293,Z3718,Z7420,Z293⟩,⟨Z977,Z4646,Z977,Z977⟩,⟨Z1821,Z5607,Z1821,Z1821⟩,⟨(R u117 Z2758 117),Z6662,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3883,Z7630,(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R Z5006 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z5736,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6863,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z652,(R Z4187 u84 84),Z7830,Z652⟩,⟨(R Z1469 u30 30),(R (R (R Z5148 u84 84) u106 106) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),Z5982,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3327,Z6989,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R Z7274 u44 44),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),Z4510,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5522 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,Z6426,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z317 7),Z3760,Z7472,(R u7 Z317 7)⟩,⟨(R u117 Z1056 117),(R Z4688 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1858,Z5636,Z1858,Z1858⟩,⟨(R Z2851 u53 53),Z6729,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4066,(R Z7695 u28 28),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1222,(R Z5045 u114 114),Z1222,Z1222⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5773 u106 106),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3120,Z6892,Z3120,Z3120⟩⟩,⟨⟨Z687,Z4374,Z687,Z687⟩,⟨(R u126 Z1530 126),(R Z5170 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2420,Z6031,Z2420,Z2420⟩,⟨Z3380,(R Z7023 u44 44),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7320,Z141⟩,⟨Z864,(R Z4563 u106 106),Z864,Z864⟩,⟨Z1730,(R Z5544 u106 106),Z1730,Z1730⟩,⟨Z2664,Z6510,Z2664,Z2664⟩⟩,⟨⟨Z334,Z3821,(R Z7523 u28 28),Z334⟩,⟨Z1104,(R Z4914 u84 84),Z1104,Z1104⟩,⟨(R u117 Z1900 117),(R Z5670 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2940 57),Z6779,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4114,(R Z7735 u28 28),(R u76 Z589 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5103 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5810 u107 107),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z6920,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4399 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1580 91),(R Z5229 u114 114),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u40 Z2463 40),Z6118,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3445,(R Z7078 u44 44),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,Z7104,(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z4416,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1585 91),(R Z5238 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2490,Z6134,Z2490,Z2490⟩⟩,⟨⟨(R Z165 u12 12),Z3644,(R Z7333 u28 28),(R Z165 u12 12)⟩,⟨Z877,(R Z4582 u106 106),Z877,Z877⟩,⟨Z1751,(R (R Z5553 u107 107) u114 114),Z1751,Z1751⟩,⟨Z2670,Z6530,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z339 7),Z3828,(R Z7529 u28 28),(R u7 Z339 7)⟩,⟨Z1116,Z4925,Z1116,Z1116⟩,⟨(R u117 Z1914 117),(R Z5675 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2945 57),Z6790,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4123 u84 84),(R Z7745 u28 28),(R u76 Z594 76)⟩,⟨(R u91 Z1369 91),(R (R Z5109 u84 84) u114 114),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2210 u44 44),(R Z5826 u114 114),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3233 u64 64),Z6929,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7168 u44 44),(R u65 Z23 65)⟩,⟨Z774,Z4442,Z774,Z774⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5262 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6294,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z268,Z3690,Z7370,Z268⟩,⟨(R Z941 u27 27),(R Z4618 u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1792,Z5586,Z1792,Z1792⟩,⟨(R (R Z2713 u114 114) u120 120),Z6602,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z395 1),Z3868,(R (R Z7593 u28 28) u44 44),(R u1 Z395 1)⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u104 104),Z5701,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3018,(R Z6840 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z631,(R (R Z4166 u84 84) u114 114),(R Z7791 u44 44),Z631⟩,⟨(R u91 Z1390 91),(R (R Z5132 u84 84) u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,Z5899,Z2325,Z2325⟩,⟨(R u126 Z3302 126),Z6971,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,(R Z7244 u44 44),(R u1 Z39 1)⟩,⟨(R u76 Z797 76),Z4481,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1655,(R Z5301 u114 114),Z1655,Z1655⟩,⟨Z2629,Z6374,Z2629,Z2629⟩⟩,⟨⟨Z298,Z3737,Z7443,Z298⟩,⟨Z989,Z4654,Z989,Z989⟩,⟨(R u40 Z1830 40),(R Z5612 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6694 u44 44),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u26 Z459 26),(R Z3903 u84 84),Z7641,(R u26 Z459 26)⟩,⟨Z1183,(R Z5021 u107 107),Z1183,Z1183⟩,⟨(R u71 Z2019 71),Z5752,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6879 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4219 u107 107),Z7852,(R (R Z675 u30 30) u46 46)⟩,⟨Z1476,(R (R Z5155 u84 84) u106 106),Z1476,Z1476⟩,⟨(R u126 Z2390 126),Z5994,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3341,(R Z6995 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3606,(R Z7288 u44 44),(R u65 Z71 65)⟩,⟨(R u1 Z828 1),Z4527,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1704 65),Z5527,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z6450,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z3774,Z7490,(R u71 Z322 71)⟩,⟨Z1076,Z4703,Z1076,Z1076⟩,⟨(R Z1866 u104 104),(R Z5654 u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u117 Z2866 117),Z6741,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u76 Z577 76),Z4076,Z7710,(R u76 Z577 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5060 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),(R Z5788 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6898,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z696,(R Z4382 u106 106),Z696,Z696⟩,⟨(R u126 Z1546 126),(R Z5177 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2435,Z6054,Z2435,Z2435⟩,⟨Z3388,(R Z7032 u44 44),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3469,Z7126,(R u1 Z11 1)⟩,⟨(R u71 Z739 71),Z4423,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u91 Z1590 91),Z5245,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2503,Z6190,Z2503,Z2503⟩⟩,⟨⟨(R Z190 u84 84),Z3651,(R Z7343 u28 28),(R Z190 u84 84)⟩,⟨(R u26 Z884 26),(R Z4587 u106 106),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5559,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2675,(R Z6542 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3835,Z7555,(R u40 (R u7 Z343 7) 40)⟩,⟨Z1123,Z4935,Z1123,Z1123⟩,⟨(R u40 Z1928 40),(R Z5681 u114 114),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2949 121),(R Z6796 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4138 u84 84),(R (R Z7750 u28 28) u44 44),(R u76 Z598 76)⟩,⟨(R u91 Z1375 91),(R (R Z5117 u84 84) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u76 Z2286 76),(R Z5838 u114 114),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3254,Z6935,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3512,Z7181,(R u65 Z27 65)⟩,⟨(R Z781 u12 12),Z4450,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1637,(R Z5270 u106 106),Z1637,Z1637⟩,⟨Z2576,(R Z6311 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z286,Z3707,Z7386,Z286⟩,⟨(R u91 Z958 91),Z4624,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1813 u107 107),Z5590,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6622,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3876,Z7602,(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R Z4993 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5712 u106 106),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3029 57),(R Z6845 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z641,(R Z4171 u84 84),Z7806,Z641⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z5138 u84 84) u106 106),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2334,(R Z5939 u44 44),Z2334,Z2334⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R Z7250 u28 28),(R u1 Z43 1)⟩,⟨(R u76 Z801 76),Z4486,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1663 1),Z5509,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6395,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z306 7),Z3750,(R (R Z7449 u28 28) u44 44),(R u7 Z306 7)⟩,⟨Z1023,Z4667,Z1023,Z1023⟩,⟨(R Z1842 u44 44),(R (R Z5619 u107 107) u114 114),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6702,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z3955,(R Z7650 u28 28),(R u76 Z477 76)⟩,⟨Z1193,Z5029,Z1193,Z1193⟩,⟨(R u56 (R u40 Z2033 40) 56),(R (R Z5762 u106 106) u114 114),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3105,Z6885,Z3105,Z3105⟩⟩,⟨⟨Z679,(R Z4229 u114 114),Z679,Z679⟩,⟨Z1487,(R (R (R Z5159 u84 84) u107 107) u114 114),Z1487,Z1487⟩,⟨Z2404,Z6006,Z2404,Z2404⟩,⟨Z3355,Z7003,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,Z7294,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z847 65),Z4547,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1717,Z5534,Z1717,Z1717⟩,⟨Z2657,(R Z6494 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),Z3780,(R Z7502 u28 28),(R u71 Z327 71)⟩,⟨Z1088,Z4730,Z1088,Z1088⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6757,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4087 u107 107),Z7717,(R u76 Z581 76)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5064 u84 84) u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u57 Z2099 57),(R (R Z5796 u107 107) u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3202 126),Z6908,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z702,Z4390,Z702,Z702⟩,⟨Z1557,(R Z5185 u84 84),Z1557,Z1557⟩,⟨(R Z2448 u107 107),Z6074,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3424,Z7051,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,(R Z7134 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R Z4429 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1595,(R Z5249 u107 107),Z1595,Z1595⟩,⟨Z2507,Z6226,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3665,(R Z7354 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4595 u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1773,Z5565,Z1773,Z1773⟩,⟨Z2680,(R Z6558 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z363 71),Z3858,(R Z7568 u28 28),(R u71 Z363 71)⟩,⟨Z1127,Z4972,Z1127,Z1127⟩,⟨Z1957,(R Z5687 u114 114),Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z6808 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z618,(R (R Z4151 u84 84) u106 106),(R (R Z7755 u28 28) u44 44),Z618⟩,⟨(R u91 Z1379 91),(R (R Z5121 u84 84) u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2295,Z5846,Z2295,Z2295⟩,⟨(R Z3258 u125 125),Z6940,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R Z7198 u44 44),(R u65 Z31 65)⟩,⟨(R u76 Z785 76),Z4466,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1642,(R Z5280 u107 107),Z1642,Z1642⟩,⟨(R (R Z2585 u54 54) u58 58),Z6342,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z290,Z3713,(R Z7401 u28 28),Z290⟩,⟨Z973,Z4642,Z973,Z973⟩,⟨(R Z1817 u107 107),(R Z5602 u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2749 117),Z6642,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3880,Z7616,(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z4997,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R Z5726 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6856,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z649,(R Z4183 u84 84),(R Z7827 u44 44),Z649⟩,⟨Z1447,(R Z5143 u84 84),Z1447,Z1447⟩,⟨(R Z2344 u125 125),Z5971,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3323,(R Z6982 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,Z7262,(R u65 Z63 65)⟩,⟨Z808,(R Z4492 u114 114),Z808,Z808⟩,⟨(R u65 Z1689 65),Z5514,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2642,(R Z6411 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z314 7),Z3757,Z7461,(R u7 Z314 7)⟩,⟨Z1051,(R Z4685 u114 114),Z1051,Z1051⟩,⟨Z1852,Z5627,Z1852,Z1852⟩,⟨(R u56 Z2832 56),Z6716,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4051 u84 84),(R Z7691 u28 28),(R Z515 u12 12)⟩,⟨(R u56 Z1201 56),Z5040,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z5768 u106 106) u114 114),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3117,Z6889,Z3117,Z3117⟩⟩,⟨⟨Z683,Z4251,Z683,Z683⟩,⟨(R Z1497 u125 125),(R Z5165 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2413,Z6022,Z2413,Z2413⟩,⟨Z3373,Z7019,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3617,Z7300,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z854 65),(R Z4559 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z5540,Z1724,Z1724⟩,⟨Z2661,Z6503,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z331 71),Z3786,(R Z7518 u44 44),(R u71 Z331 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4909 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1895 u53 53),(R Z5665 u106 106),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6767,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4099 u114 114),Z7732,(R u76 Z586 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5068 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5805 u107 107) u114 114),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6916,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4395,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1575 u27 27),(R Z5225 u106 106),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R Z2452 u107 107),Z6094,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3430,Z7068,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7149,(R u65 Z19 65)⟩,⟨Z758,(R Z4435 u107 107),Z758,Z758⟩,⟨Z1606,Z5253,Z1606,Z1606⟩,⟨(R u57 Z2522 57),Z6266,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3675,(R Z7360 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z917,(R Z4602 u107 107),Z917,Z917⟩,⟨Z1788,Z5571,Z1788,Z1788⟩,⟨(R u56 Z2684 56),(R Z6566 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R Z386 u104 104),Z3862,(R Z7588 u28 28),(R Z386 u104 104)⟩,⟨(R u7 Z1135 7),Z4978,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,(R Z5693 u114 114),Z1969,Z1969⟩,⟨(R u121 Z2962 121),(R Z6829 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,(R Z4160 u84 84),(R (R Z7765 u28 28) u44 44),Z625⟩,⟨(R u91 Z1386 91),(R (R Z5128 u84 84) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2318 u46 46),(R Z5862 u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3263 u125 125),Z6959,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z7213,Z35⟩,⟨(R u76 Z791 76),(R Z4474 u106 106),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1650,Z5290,Z1650,Z1650⟩,⟨Z2619,(R Z6362 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z294,Z3719,Z7421,Z294⟩,⟨Z980,Z4647,Z980,Z980⟩,⟨Z1822,(R (R Z5608 u106 106) u107 107),Z1822,Z1822⟩,⟨(R u117 Z2761 117),Z6666,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z436,Z3884,Z7631,Z436⟩,⟨(R u71 Z1172 71),Z5010,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z5737,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6865 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z653,Z4199,Z7831,Z653⟩,⟨(R Z1470 u30 30),(R (R Z5149 u84 84) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2377 126),Z5986,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,Z6990,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,Z7275,(R u65 Z67 65)⟩,⟨(R u1 Z821 1),Z4512,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1698 65),(R Z5523 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R Z6434 u44 44),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z318 71),Z3762,(R Z7483 u44 44),(R u71 Z318 71)⟩,⟨(R u117 Z1058 117),(R Z4689 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1859,(R Z5641 u114 114),Z1859,Z1859⟩,⟨(R u117 Z2862 117),Z6732,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4067,(R Z7696 u28 28),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1229 u84 84),(R Z5046 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R (R Z5774 u106 106) u114 114),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3121,Z6893,Z3121,Z3121⟩⟩,⟨⟨Z689,Z4375,Z689,Z689⟩,⟨(R u126 Z1535 126),(R Z5171 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2423,Z6038,Z2423,Z2423⟩,⟨Z3382,Z7024,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z160,Z3632,(R Z7322 u28 28),Z160⟩,⟨(R u26 Z866 26),(R Z4564 u106 106),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1732,(R (R Z5545 u106 106) u114 114),Z1732,Z1732⟩,⟨Z2665,(R Z6518 u44 44),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),Z3823,(R Z7524 u28 28),(R u7 Z335 7)⟩,⟨Z1105,(R (R Z4915 u84 84) u114 114),Z1105,Z1105⟩,⟨Z1902,(R Z5671 u106 106),Z1902,Z1902⟩,⟨(R u57 Z2941 57),Z6780,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4115,(R (R Z7737 u28 28) u44 44),(R u76 Z590 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5104 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2202,(R Z5816 u107 107),Z2202,Z2202⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6922 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4402,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1581,Z5233,Z1581,Z1581⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6122,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3446,Z7079,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,Z7115,(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z4418,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1586 91),Z5239,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2499,(R Z6154 u44 44),Z2499,Z2499⟩⟩,⟨⟨(R Z166 u12 12),Z3645,Z7337,(R Z166 u12 12)⟩,⟨(R u26 Z878 26),(R Z4583 u106 106),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5554 u107 107),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u56 Z2671 56),Z6531,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z340 7),Z3829,(R Z7530 u28 28),(R u7 Z340 7)⟩,⟨Z1118,Z4926,Z1118,Z1118⟩,⟨Z1919,(R Z5678 u107 107),Z1919,Z1919⟩,⟨(R u57 Z2946 57),Z6791,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4134 u84 84),(R Z7746 u28 28),(R u76 Z595 76)⟩,⟨(R u91 Z1372 91),(R Z5113 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2212 u44 44),(R Z5827 u114 114),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3234 u64 64),Z6931,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3506,Z7173,(R u65 Z24 65)⟩,⟨Z778,Z4443,Z778,Z778⟩,⟨(R (R Z1631 u28 28) u64 64),Z5266,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6306,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z269,Z3691,Z7375,Z269⟩,⟨(R Z942 u27 27),(R Z4619 u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1794,Z5587,Z1794,Z1794⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6614 u44 44),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z396 1),Z3873,(R Z7594 u28 28),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),Z4990,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,Z5707,Z1975,Z1975⟩,⟨(R u57 Z3019 57),(R Z6841 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z632,(R (R Z4167 u84 84) u114 114),(R Z7792 u44 44),Z632⟩,⟨(R u91 Z1391 91),(R Z5133 u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2328,Z5907,Z2328,Z2328⟩,⟨(R u126 Z3303 126),(R Z6972 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,Z7246,(R u1 Z40 1)⟩,⟨Z798,Z4483,Z798,Z798⟩,⟨Z1656,(R Z5302 u114 114),Z1656,Z1656⟩,⟨Z2630,(R Z6386 u44 44),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z302 7),Z3738,(R Z7445 u28 28),(R u7 Z302 7)⟩,⟨(R Z992 u28 28),Z4655,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u40 Z1831 40),(R Z5615 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6695 u44 44),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u26 Z460 26),Z3919,(R Z7646 u28 28),(R u26 Z460 26)⟩,⟨Z1187,(R (R Z5023 u107 107) u114 114),Z1187,Z1187⟩,⟨(R u71 Z2021 71),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6881,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4222,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1479,(R (R Z5156 u84 84) u106 106),Z1479,Z1479⟩,⟨(R u126 Z2394 126),Z5998,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3351,(R (R Z6997 u28 28) u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3609,(R Z7289 u44 44),Z87⟩,⟨(R u65 Z840 65),Z4528,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5530,Z1706,Z1706⟩,⟨Z2652,Z6471,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z3775,(R Z7491 u28 28),(R u71 Z324 71)⟩,⟨Z1077,Z4704,Z1077,Z1077⟩,⟨(R Z1867 u104 104),Z5655,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2868,(R Z6744 u44 44),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z578 76),Z4079,Z7712,(R u76 Z578 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5061 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z5789 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z6899,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z699,(R Z4383 u106 106),Z699,Z699⟩,⟨Z1553,(R (R Z5178 u84 84) u114 114),Z1553,Z1553⟩,⟨Z2437,Z6058,Z2437,Z2437⟩,⟨Z3390,(R Z7033 u44 44),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,(R Z7128 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),Z4425,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1591 91),Z5246,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2504 u104 104),(R Z6194 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z194,Z3656,Z7346,Z194⟩,⟨Z887,(R Z4590 u107 107),Z887,Z887⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5560 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u56 Z2677 56),(R Z6547 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3837,(R Z7561 u44 44),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1124,Z4967,Z1124,Z1124⟩,⟨(R u40 Z1937 40),Z5682,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2951 121),Z6803,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z599,(R Z4139 u84 84),(R Z7751 u28 28),Z599⟩,⟨(R u91 Z1376 91),(R (R Z5118 u84 84) u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u76 Z2287 76),(R Z5841 u114 114),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3255,(R Z6936 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3515,Z7185,(R u65 Z28 65)⟩,⟨Z782,Z4451,Z782,Z782⟩,⟨Z1638,(R Z5275 u106 106),Z1638,Z1638⟩,⟨(R (R Z2581 u54 54) u58 58),Z6314,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z287,Z3708,Z7387,Z287⟩,⟨(R u91 Z961 91),(R Z4627 u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1814,Z5591,Z1814,Z1814⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6626,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3877,Z7605,(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),Z4994,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5715 u106 106),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3030 57),(R Z6846 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z644,(R Z4172 u84 84),(R Z7813 u44 44),Z644⟩,⟨(R u91 Z1427 91),(R Z5140 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2336,Z5947,Z2336,Z2336⟩,⟨Z3318,Z6979,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R (R Z7253 u28 28) u44 44),(R u1 Z44 1)⟩,⟨(R u76 Z802 76),Z4487,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1666 1),Z5510,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z6398,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z307 7),Z3753,(R Z7450 u28 28),(R u7 Z307 7)⟩,⟨Z1044,Z4670,Z1044,Z1044⟩,⟨Z1846,(R Z5620 u107 107),Z1846,Z1846⟩,⟨(R u126 Z2818 126),Z6710,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z3967,Z7665,(R (R Z491 u90 90) u106 106)⟩,⟨(R u56 Z1195 56),(R Z5030 u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5763 u106 106),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3114,Z6886,Z3114,Z3114⟩⟩,⟨⟨Z680,(R Z4231 u114 114),Z680,Z680⟩,⟨Z1490,(R (R Z5160 u84 84) u107 107),Z1490,Z1490⟩,⟨Z2407,(R Z6014 u44 44),Z2407,Z2407⟩,⟨Z3357,Z7006,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3614,Z7295,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),Z4551,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,Z5535,Z1718,Z1718⟩,⟨Z2658,(R Z6495 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),Z3782,Z7510,(R u71 Z328 71)⟩,⟨(R Z1097 u30 30),Z4731,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1873,Z5662,Z1873,Z1873⟩,⟨(R u56 Z2885 56),(R Z6760 u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u76 Z582 76),Z4091,(R Z7727 u44 44),(R u76 Z582 76)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5065 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2126 121),(R Z5797 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),Z6911,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z703,Z4391,Z703,Z703⟩,⟨Z1562,(R Z5192 u84 84),Z1562,Z1562⟩,⟨(R Z2449 u107 107),Z6079,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3425,Z7054,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R Z7135 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z4430 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u91 Z1597 91),Z5250,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2509 57),Z6246,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3670,(R Z7355 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4597 u107 107) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1779,(R Z5566 u114 114),Z1779,Z1779⟩,⟨Z2681,(R Z6559 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z365 71),Z3859,(R Z7578 u28 28),(R u71 Z365 71)⟩,⟨Z1128,(R Z4973 u114 114),Z1128,Z1128⟩,⟨Z1959,Z5688,Z1959,Z1959⟩,⟨(R u121 Z2956 121),(R Z6814 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z620,(R (R Z4154 u84 84) u107 107),(R Z7757 u28 28),Z620⟩,⟨(R u91 Z1381 91),(R Z5125 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2306,Z5852,Z2306,Z2306⟩,⟨(R Z3259 u125 125),Z6945,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,Z7199,(R u65 Z32 65)⟩,⟨Z787,Z4467,Z787,Z787⟩,⟨Z1643,(R Z5283 u107 107),Z1643,Z1643⟩,⟨(R (R Z2586 u54 54) u58 58),Z6350,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z291,Z3715,Z7409,Z291⟩,⟨Z974,Z4643,Z974,Z974⟩,⟨Z1818,Z5603,Z1818,Z1818⟩,⟨(R u117 Z2755 117),Z6646,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3881,(R Z7627 u44 44),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),Z5000,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5730,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6859 u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z650,(R Z4184 u84 84),(R Z7828 u44 44),Z650⟩,⟨Z1461,(R Z5146 u84 84),Z1461,Z1461⟩,⟨(R Z2345 u125 125),Z5974,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3325,Z6986,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,Z7265,(R u65 Z64 65)⟩,⟨Z811,Z4494,Z811,Z811⟩,⟨(R u65 Z1692 65),Z5519,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,Z6418,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z315 7),Z3758,(R Z7470 u44 44),(R u7 Z315 7)⟩,⟨(R u117 Z1053 117),(R Z4686 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1853,Z5630,Z1853,Z1853⟩,⟨(R u56 Z2833 56),(R Z6721 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4054,(R (R Z7693 u28 28) u44 44),(R (R Z518 u12 12) u27 27)⟩,⟨Z1203,Z5041,Z1203,Z1203⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5769 u106 106),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3118,Z6890,Z3118,Z3118⟩⟩,⟨⟨Z685,Z4370,Z685,Z685⟩,⟨(R Z1498 u125 125),(R (R Z5166 u84 84) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2415,Z6026,Z2415,Z2415⟩,⟨Z3375,Z7020,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3618,Z7301,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z856 65),(R Z4561 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z5541,Z1726,Z1726⟩,⟨Z2662,Z6506,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z332 71),Z3787,Z7519,(R u71 Z332 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4911 u84 84) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1897 u53 53),(R (R Z5666 u106 106) u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2938 57),(R Z6769 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4103,(R Z7733 u28 28),(R u76 Z587 76)⟩,⟨(R u121 Z1279 121),(R Z5071 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5806 u107 107) u114 114),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6918,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4396,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1578 u27 27),Z5227,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2453 u107 107),Z6098,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3441,Z7069,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7154 u44 44),(R u65 Z20 65)⟩,⟨Z761,Z4438,Z761,Z761⟩,⟨Z1614,Z5257,Z1614,Z1614⟩,⟨(R Z2530 u53 53),Z6271,(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3677,(R Z7361 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z924,(R Z4603 u107 107),Z924,Z924⟩,⟨Z1789,(R Z5575 u114 114),Z1789,Z1789⟩,⟨(R u56 Z2685 56),(R Z6586 u44 44),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z387,Z3863,(R Z7589 u28 28),Z387⟩,⟨(R u7 Z1137 7),Z4979,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1971 u104 104),(R Z5696 u114 114),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2963 121),Z6832,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z626,(R Z4162 u84 84),(R Z7766 u28 28),Z626⟩,⟨(R u91 Z1387 91),(R (R Z5129 u84 84) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2319 u46 46),Z5868,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3291 126),(R Z6961 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3530,(R Z7217 u28 28),(R u1 Z36 1)⟩,⟨Z794,(R Z4475 u106 106),Z794,Z794⟩,⟨Z1652,(R Z5292 u114 114),Z1652,Z1652⟩,⟨Z2620,(R Z6363 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z295,Z3722,(R Z7424 u28 28),Z295⟩,⟨Z982,(R Z4649 u114 114),Z982,Z982⟩,⟨(R u40 Z1824 40),(R Z5609 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u117 Z2764 117),Z6670,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z440,Z3885,(R Z7633 u28 28),Z440⟩,⟨(R u71 Z1174 71),Z5011,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R Z5741 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6866,Z3071,Z3071⟩⟩,⟨⟨Z654,Z4203,(R Z7838 u44 44),Z654⟩,⟨(R Z1471 u30 30),(R (R Z5150 u84 84) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2382 126),Z5987,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3333,Z6991,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,Z7276,(R u65 Z68 65)⟩,⟨(R u1 Z823 1),(R Z4515 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5524,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z6438,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),Z3763,(R Z7484 u44 44),(R u71 Z319 71)⟩,⟨(R u117 Z1064 117),(R Z4690 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1860,Z5645,Z1860,Z1860⟩,⟨(R u117 Z2863 117),Z6733,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u91 Z531 91),Z4071,Z7698,(R u91 Z531 91)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5049,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R (R Z5777 u106 106) u114 114),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨Z3123,Z6894,Z3123,Z3123⟩⟩,⟨⟨Z692,Z4376,Z692,Z692⟩,⟨(R u126 Z1536 126),(R (R Z5172 u84 84) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2425,Z6042,Z2425,Z2425⟩,⟨Z3384,Z7025,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3633,Z7325,(R Z162 u12 12)⟩,⟨Z868,(R (R Z4567 u106 106) u114 114),Z868,Z868⟩,⟨Z1734,(R Z5549 u106 106),Z1734,Z1734⟩,⟨Z2666,(R Z6519 u44 44),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z336 7),Z3824,(R Z7525 u28 28),(R u7 Z336 7)⟩,⟨Z1106,(R Z4916 u84 84),Z1106,Z1106⟩,⟨(R u117 Z1903 117),(R Z5672 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2942 57),(R Z6783 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4116,(R Z7741 u28 28),(R u76 Z591 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5105 u84 84) u106 106),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2204,(R Z5817 u114 114),Z2204,Z2204⟩,⟨Z3211,Z6923,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z719 7),Z4403,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1582,Z5235,Z1582,Z1582⟩,⟨Z2481,Z6126,Z2481,Z2481⟩,⟨Z3449,(R Z7085 u28 28),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R Z7118 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z4419,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1588,Z5240,Z1588,Z1588⟩,⟨(R Z2501 u104 104),Z6162,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u76 Z178 76),Z3647,(R Z7339 u44 44),(R u76 Z178 76)⟩,⟨(R u26 Z879 26),(R Z4584 u106 106),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1760 u106 106),(R Z5557 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2672 56),(R Z6538 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3830,(R Z7548 u44 44),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1119,(R Z4931 u114 114),Z1119,Z1119⟩,⟨Z1924,(R Z5679 u107 107),Z1924,Z1924⟩,⟨(R u57 Z2947 57),Z6793,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4135 u84 84),(R Z7747 u28 28),(R u76 Z596 76)⟩,⟨(R u91 Z1373 91),(R Z5114 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2213 u44 44),Z5830,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3235 u64 64),Z6932,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3509,Z7176,(R u65 Z25 65)⟩,⟨(R Z779 u12 12),(R Z4446 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5267,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6307,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z270,Z3692,Z7377,Z270⟩,⟨(R Z943 u27 27),Z4621,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1797,(R Z5588 u106 106),Z1797,Z1797⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6615 u44 44),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3874,(R Z7595 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z4991,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u104 104),(R (R Z5708 u106 106) u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3020 57),(R Z6842 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z635,(R (R Z4168 u84 84) u114 114),(R Z7799 u44 44),Z635⟩,⟨(R u91 Z1392 91),(R Z5136 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2330,Z5923,Z2330,Z2330⟩,⟨(R u126 Z3306 126),Z6973,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3548,Z7247,(R u1 Z41 1)⟩,⟨Z799,Z4484,Z799,Z799⟩,⟨Z1657,Z5305,Z1657,Z1657⟩,⟨Z2632,Z6390,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z3739,(R Z7446 u28 28),(R u7 Z304 7)⟩,⟨Z993,Z4665,Z993,Z993⟩,⟨Z1834,(R Z5616 u106 106),Z1834,Z1834⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6698 u44 44),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),Z3923,(R (R Z7648 u28 28) u44 44),(R Z462 u12 12)⟩,⟨(R u56 Z1189 56),(R Z5024 u107 107),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u71 Z2022 71),(R (R Z5756 u106 106) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3102,Z6882,Z3102,Z3102⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4223,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1484,(R (R Z5157 u84 84) u107 107),Z1484,Z1484⟩,⟨Z2401,Z6002,Z2401,Z2401⟩,⟨Z3352,(R Z6999 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3610,Z7290,Z88⟩,⟨(R u65 Z843 65),(R Z4531 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨Z2655,Z6482,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z3776,Z7498,(R u71 Z325 71)⟩,⟨Z1079,Z4706,Z1079,Z1079⟩,⟨Z1868,(R Z5657 u114 114),Z1868,Z1868⟩,⟨Z2869,Z6745,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z579 76),(R Z4083 u106 106),(R Z7714 u44 44),(R u76 Z579 76)⟩,⟨Z1235,(R Z5062 u84 84),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R (R Z5790 u107 107) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),Z6900,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z700,(R Z4386 u107 107),Z700,Z700⟩,⟨Z1555,(R (R Z5181 u84 84) u114 114),Z1555,Z1555⟩,⟨Z2441,(R Z6062 u28 28),Z2441,Z2441⟩,⟨Z3413,Z7035,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3471,(R Z7129 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),Z4426,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1592 91),Z5247,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2505 u104 104),Z6198,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3661,Z7347,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4591 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5561,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u56 Z2678 56),(R (R Z6554 u28 28) u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z361 71),Z3840,(R Z7562 u44 44),(R u71 Z361 71)⟩,⟨Z1125,Z4968,Z1125,Z1125⟩,⟨(R (R Z1949 u46 46) u54 54),Z5685,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6804,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z609,(R Z4142 u84 84),(R Z7752 u28 28),Z609⟩,⟨(R u91 Z1377 91),(R Z5119 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u76 Z2288 76),(R Z5842 u114 114),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3256,Z6937,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,Z7186,(R u65 Z29 65)⟩,⟨(R Z783 u12 12),Z4462,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1640,(R Z5276 u106 106),Z1640,Z1640⟩,⟨(R (R Z2582 u54 54) u58 58),Z6318,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z288,Z3710,Z7396,Z288⟩,⟨(R Z966 u84 84),(R Z4628 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1815 u107 107),(R Z5592 u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2746 117),(R Z6638 u44 44),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3878,(R Z7614 u44 44),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),Z4995,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5716 u106 106),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3032 57),(R Z6847 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z646,(R Z4181 u84 84),Z7815,Z646⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5141 u84 84),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2339,Z5954,Z2339,Z2339⟩,⟨Z3319,Z6980,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R Z7254 u28 28),(R u1 Z45 1)⟩,⟨(R u76 Z803 76),(R Z4490 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1669 1),(R Z5511 u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2637,Z6406,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z308 7),Z3754,(R Z7451 u28 28),(R u7 Z308 7)⟩,⟨(R Z1046 u53 53),Z4671,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1847,Z5625,Z1847,Z1847⟩,⟨Z2825,Z6713,Z2825,Z2825⟩⟩,⟨⟨Z493,Z3971,(R Z7689 u28 28),Z493⟩,⟨(R u56 Z1197 56),Z5034,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5766 u106 106),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3115,Z6887,Z3115,Z3115⟩⟩,⟨⟨Z681,Z4235,Z681,Z681⟩,⟨(R Z1495 u125 125),(R (R Z5163 u84 84) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2408,(R Z6015 u44 44),Z2408,Z2408⟩,⟨Z3359,Z7016,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3615,(R Z7297 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z4554 u106 106) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,(R Z5536 u114 114),Z1720,Z1720⟩,⟨Z2659,Z6498,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),Z3783,(R Z7512 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4904 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1893,(R (R Z5663 u106 106) u107 107),Z1893,Z1893⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6761,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u76 Z584 76),Z4093,(R Z7728 u44 44),(R u76 Z584 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5066 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2128 121),(R Z5800 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),Z6914,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z704,Z4393,Z704,Z704⟩,⟨Z1563,Z5223,Z1563,Z1563⟩,⟨(R Z2450 u107 107),(R Z6086 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3427,Z7055,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R Z7136 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R Z4431 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u91 Z1598 91),Z5251,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2515 57),Z6247,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3672,(R Z7356 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4598 u107 107) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1782,Z5567,Z1782,Z1782⟩,⟨Z2682,(R Z6562 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z366 71),Z3860,(R Z7584 u44 44),(R u71 Z366 71)⟩,⟨Z1129,Z4974,Z1129,Z1129⟩,⟨Z1960,Z5691,Z1960,Z1960⟩,⟨(R u121 Z2957 121),Z6815,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z621,(R (R Z4155 u84 84) u107 107),(R (R Z7763 u28 28) u44 44),Z621⟩,⟨(R u91 Z1384 91),(R Z5126 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2310,(R Z5855 u114 114),Z2310,Z2310⟩,⟨(R Z3260 u125 125),(R Z6949 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,Z7200,(R u65 Z33 65)⟩,⟨Z788,Z4471,Z788,Z788⟩,⟨Z1646,Z5285,Z1646,Z1646⟩,⟨Z2613,Z6358,Z2613,Z2613⟩⟩,⟨⟨Z292,Z3716,(R Z7413 u28 28),Z292⟩,⟨Z976,Z4644,Z976,Z976⟩,⟨(R u40 Z1819 40),Z5606,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u117 Z2757 117),Z6650,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3882,(R Z7629 u44 44),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),Z5001,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),(R Z5732 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),Z6861,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z651,(R Z4186 u84 84),(R Z7829 u44 44),Z651⟩,⟨Z1464,(R Z5147 u84 84),Z1464,Z1464⟩,⟨(R Z2346 u125 125),Z5978,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3326,(R Z6988 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,Z7270,(R u65 Z65 65)⟩,⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5521,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,Z6422,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z316 7),Z3759,Z7471,(R u7 Z316 7)⟩,⟨Z1054,(R Z4687 u114 114),Z1054,Z1054⟩,⟨Z1854,Z5633,Z1854,Z1854⟩,⟨(R u56 Z2834 56),Z6724,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R Z519 u27 27),Z4055,(R Z7694 u28 28),(R Z519 u27 27)⟩,⟨Z1210,(R Z5042 u114 114),Z1210,Z1210⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z5772 u106 106),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z3119,(R Z6891 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z686,Z4371,Z686,Z686⟩,⟨(R Z1499 u125 125),(R Z5167 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2418,Z6030,Z2418,Z2418⟩,⟨Z3376,Z7021,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,Z7314,(R u71 (R u65 Z127 65) 71)⟩,⟨Z859,(R Z4562 u106 106),Z859,Z859⟩,⟨Z1729,(R Z5543 u106 106),Z1729,Z1729⟩,⟨Z2663,Z6507,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z333 71),Z3789,Z7520,(R u71 Z333 71)⟩,⟨Z1103,(R Z4913 u84 84),Z1103,Z1103⟩,⟨Z1899,(R Z5667 u106 106),Z1899,Z1899⟩,⟨(R u57 Z2939 57),Z6772,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4113,(R Z7734 u28 28),(R u76 Z588 76)⟩,⟨(R u121 Z1280 121),(R Z5072 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5809 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3208 126),Z6919,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4398 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u27 27),Z5228,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2454,Z6114,Z2454,Z2454⟩,⟨Z3443,Z7073,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7155,(R u65 Z21 65)⟩,⟨Z768,Z4439,Z768,Z768⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5258 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6278 u44 44),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z247,Z3679,Z7364,Z247⟩,⟨(R Z938 u27 27),(R Z4614 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1790,(R Z5576 u114 114),Z1790,Z1790⟩,⟨Z2686,(R Z6587 u44 44),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z389 1),Z3864,(R Z7590 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z4983,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1972 u104 104),(R Z5697 u114 114),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6835 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z628,(R Z4163 u84 84),(R Z7768 u28 28),Z628⟩,⟨(R u91 Z1388 91),(R Z5130 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2320 u46 46),Z5875,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3293 126),Z6965,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z7224,(R u1 Z37 1)⟩,⟨(R u76 Z795 76),(R Z4477 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1653,Z5296,Z1653,Z1653⟩,⟨Z2623,Z6366,Z2623,Z2623⟩⟩,⟨⟨Z296,Z3733,(R Z7440 u44 44),Z296⟩,⟨Z983,(R Z4650 u114 114),Z983,Z983⟩,⟨(R u40 Z1825 40),(R Z5610 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6690 u44 44),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u26 Z446 26),Z3886,Z7636,(R u26 Z446 26)⟩,⟨(R u71 Z1175 71),(R (R Z5015 u106 106) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z5742 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6867,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z657,Z4211,(R Z7849 u44 44),Z657⟩,⟨(R Z1472 u30 30),(R (R (R Z5151 u84 84) u106 106) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2384 126),(R Z5990 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3335,(R Z6993 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,Z7281,(R u65 Z69 65)⟩,⟨(R u1 Z825 1),(R Z4519 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),Z5525,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2648,Z6442,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z320 71),Z3764,(R Z7485 u44 44),(R u71 Z320 71)⟩,⟨(R u117 Z1067 117),(R Z4691 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1864,Z5652,Z1864,Z1864⟩,⟨(R u117 Z2864 117),(R Z6738 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z573 76),Z4074,Z7705,(R u76 Z573 76)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5056,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u40 Z2052 40),(R (R Z5778 u106 106) u114 114),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6895,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z693,Z4377,Z693,Z693⟩,⟨(R u126 Z1541 126),(R Z5173 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2430,Z6046,Z2430,Z2430⟩,⟨Z3385,Z7026,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3635,Z7326,(R Z163 u12 12)⟩,⟨(R u26 Z873 26),(R Z4570 u106 106),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1735,(R Z5550 u106 106),Z1735,Z1735⟩,⟨(R u56 Z2667 56),Z6526,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z337 7),Z3826,(R (R Z7527 u28 28) u44 44),(R u7 Z337 7)⟩,⟨Z1108,(R Z4919 u84 84),Z1108,Z1108⟩,⟨(R u117 Z1905 117),(R Z5673 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2943 57),Z6786,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4118,(R Z7742 u28 28),(R u76 Z592 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5107 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2207,Z5818,Z2207,Z2207⟩,⟨Z3231,Z6925,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z720 7),Z4414,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1583,Z5236,Z1583,Z1583⟩,⟨Z2486,(R Z6130 u28 28),Z2486,Z2486⟩,⟨Z3451,Z7093,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38470 ok38470)
