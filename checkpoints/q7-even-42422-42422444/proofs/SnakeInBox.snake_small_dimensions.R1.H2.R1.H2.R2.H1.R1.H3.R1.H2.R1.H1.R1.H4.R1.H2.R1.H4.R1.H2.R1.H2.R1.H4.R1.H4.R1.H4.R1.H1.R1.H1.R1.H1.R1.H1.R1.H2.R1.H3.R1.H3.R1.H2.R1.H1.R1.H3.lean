import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 2886000675) (lf 105565599039546) (lf 2886000675) (lf 2886000675)) (node (lf 13490495621) (lf 8634103152771341254720) (lf 13490495621) (lf 13490495621)) (node (lf 1062978719843958954) (lf 7305631310497920057364) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 9740205138888510980100) (lf 15704580202) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15906250923) (lf 85767007666204) (lf 15906250923) (lf 15906250923)) (node (lf 42336231399437) (lf 936823497538797576) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 7674593216869081333786) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 102259682131975) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703188) (lf 109956263641128) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 720650713075810312) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 1044949473765752868) (lf 3244303) (lf 3244303))) (node (node (lf 8043618171440365453450) (lf 1026943867054456843) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732417495893667069982) (lf 9150422830154240180278) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 130307497681093) (lf 7453160222693544607756) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375425) (lf 127556637884486) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 55528088969221) (lf 128655746220096) (lf 55528088969221) (lf 55528088969221)) (node (lf 1035937878814244998) (lf 8412724213885960978504) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927759) (lf 7674728321559367811092) (lf 7449927759) (lf 7449927759))) (node (node (lf 1400971) (lf 1116978478555529244) (lf 1400971) (lf 1400971)) (node (lf 1062952877964951692) (lf 8043681221830785957916) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1712335) (lf 12349038680) (lf 1712335) (lf 1712335)) (node (lf 1007723) (lf 936833390794637338) (lf 1007723) (lf 1007723))) (node (node (lf 10403094675) (lf 1116994971498381370) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 128649974693928) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321693) (lf 7305676339897124077576) (lf 6510321693) (lf 6510321693)) (node (lf 3244315) (lf 909828290939273254) (lf 3244315) (lf 3244315))) (node (node (lf 103914654638229) (lf 100066027552796) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356162593) (lf 1053942375477067830) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238163494748198) (lf 7231844329804901122060) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342663) (lf 936857580050448454) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 327687) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 16643981388) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128106595147973) (lf 1035951066443415628) (lf 128106595147973) (lf 128106595147973)) (node (lf 202317522141232) (lf 6125057705276382412822) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 647179) (lf 128652189450280) (lf 647179) (lf 647179)) (node (lf 11745452199) (lf 9150566931048665137180) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 5903624711100845686792) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753999085758) (lf 1044931881311010848) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1237015) (lf 1117002666804314123) (lf 1237015) (lf 1237015)) (node (lf 16644571321) (lf 900822184887795764) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401323098144) (lf 7305793433487435923464) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260711) (lf 7305703380186586021930) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 13422362664) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 9150485882748046737466) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 7453277316283856453644) (lf 131407143297191) (lf 131407143297191)) (lf 3277145))) (node (node (node (lf 13221666949) (lf 13422911560) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 1117018059967332438) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 936831191771381782) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 123154362794036) (lf 1433759) (lf 1433759)) (node (lf 105564995960976) (lf 100061329932328) (lf 105564995960976) (lf 105564995960976)) (node (lf 1720468) (lf 675614716802023432) (lf 1720468) (lf 1720468)) (node (lf 3547567) (lf 1044926384021225508) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 125351037157387) (lf 50029725442067) (lf 50029725442067)) (node (lf 846779546229620890) (lf 119852807847988) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15369789635) (lf 5682263784414951669772) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 891809489148756016) (lf 3424565) (lf 3424565))) (node (node (lf 123705863954589) (lf 15033172020) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 9150611983537613340730) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093896) (lf 1071933684510818316) (lf 136355080093896) (lf 136355080093896)) (lf 3457381)))) (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 119859250413626) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1008916274136842312) (lf 1630279) (lf 1630279)) (node (lf 7315742821) (lf 7674584206371291693076) (lf 7315742821) (lf 7315742821))) (node (node (lf 79174032212100) (lf 16643981323) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906201741) (lf 1026906483658752028) (lf 15906201741) (lf 15906201741)) (node (lf 100344827939109294114947140) (lf 936831194120192022) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781943) (lf 7674611231267590848538) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456905) (lf 102263910219834) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 1053952271081603112) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388745191374874) (lf 7453223270889304653832) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3178773) (lf 828755801064947750) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 1053965465221333003) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 900819986133090358) (lf 12953575607) (lf 12953575607)) (node (lf 128108474179749) (lf 6272586616372495335436) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 127557308973136) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 119860189937736) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453701) (lf 9150639012831959007304) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943847) (lf 7674755343157132083220) (lf 16040943847) (lf 16040943847))) (node (node (lf 81000833945388945089052676) (lf 102258474024971) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 1008892084881031196) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 5460866824533992112136) (lf 16040714443) (lf 16040714443)) (node (lf 1007709) (lf 7305649331493499338784) (lf 1007709) (lf 1007709))) (node (node (lf 12013723795) (lf 981890277923356683) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1053962166686400552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101288607) (lf 7453277314084833198088) (lf 15101288607) (lf 15101288607)) (node (lf 3440925) (lf 1071957877524906022) (lf 3440925) (lf 3440925))) (node (node (lf 846764701413228684) (lf 10469605404) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421881) (lf 9150566945342316298294) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608643239) (lf 720652912099065868) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244363) (lf 127556905533514) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 425991) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 15435874390) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147913) (lf 1053967664244621388) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007735) (lf 828753600967917590) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 102263909990452) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 123159329751184) (lf 7305577260705321746440) (lf 123159329751184) (lf 123159329751184)) (node (lf 17249018081) (lf 7305766425083811184672) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256777044238822162438) (lf 123154362794060) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11585104751532957909018) (lf 1053944574500094004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248821457) (lf 7674737322161552801800) (lf 17248821457) (lf 17248821457)) (node (lf 3457321) (lf 7453367404769078444074) (lf 3457321) (lf 3457321))) (node (node (lf 1302683) (lf 15033172008) (lf 1302683) (lf 1302683)) (node (lf 9445602264933595545776) (lf 1026922976333365306) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8781695141208057757862) (lf 127555697999884) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440987))) (node (node (node (lf 73735) (lf 1138774) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 136355146301546) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 8634085152666482901082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135255098540210) (lf 6125039693076896153626) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187857) (lf 136347495333899) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 1053942375476805672) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 828747002958528520) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 7305703376888051138596) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 136347495612427) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 119852807929908) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 6272559594774731063308) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 936845485422542896) (lf 3408183) (lf 3408183))) (node (node (lf 123708011454621) (lf 16643981364) (lf 123708011454621) (lf 123708011454621)) (node (lf 8338874188302428700867) (lf 1008911876090331200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 675621313871790100) (lf 61030076604459) (lf 61030076604459)) (lf 3408231)))) (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 128655343566906) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 981894675970048072) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315693645) (lf 7674593213570546450452) (lf 7315693645) (lf 7315693645))) (node (node (lf 109960827576454) (lf 837755296490422283) (lf 109960827576454) (lf 109960827576454)) (node (lf 15906250893) (lf 837755297698627612) (lf 15906250893) (lf 15906250893)) (node (lf 5436465227) (lf 792723702625468452) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583256) (lf 855785094605422618) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14027202705) (lf 1008908580441292858) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 123151745384488) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569931) (lf 828753600028393480) (lf 14698569931) (lf 14698569931)) (node (lf 3162391) (lf 7453277330577507614758) (lf 3162391) (lf 3162391))) (node (node (lf 10478164982626875818004) (lf 1053967664244621323) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105015911309471) (lf 100061330112566) (lf 105015911309471) (lf 105015911309471)) (node (lf 1044961022799544484) (lf 7305604284502109274124) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195205) (lf 936853182003937342) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 30239321546787) (lf 128656283091016) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120453641) (lf 126450683002956) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911055) (lf 6051225692985136201750) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 9060319272) (lf 10537246853) (lf 10537246853)) (node (lf 7449468971) (lf 1116978477548535836) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 6493884492663606050824) (lf 1712209) (lf 1712209)) (node (lf 2105533) (lf 7305658338692754096160) (lf 2105533) (lf 2105533))) (node (node (lf 7748434236364146507923) (lf 1035933474257109003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1053965465221333032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794207) (lf 8781442887394336833544) (lf 1794207) (lf 1794207)) (node (lf 3277089) (lf 7674737338654227218470) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 125354795368476) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 8634103147273783115830) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805324288199) (lf 6272640659568023879692) (lf 135805324288199) (lf 135805324288199)) (lf 3178833))) (node (node (node (lf 9463472261) (lf 12214951990) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 125358956118106) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035209) (lf 1026940568519524438) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007715) (lf 7305703369191469744150) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 5100699655) (lf 1433745) (lf 1433745)) (node (lf 3288719401) (lf 102258474123304) (lf 3288719401) (lf 3288719401)) (node (lf 6107619411) (lf 5682272789415183171592) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 1044943975939096608) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 125351037075467) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559963) (lf 1026926274868150324) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 7674755336560062316552) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 936849889374634032) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 16643981352) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1035930175722405946) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 891789697939456012) (lf 136904835916005) (lf 136904835916005)) (lf 3318163))) (node (node (node (lf 1122439) (lf 14630871130) (lf 1122439) (lf 1122439)) (node (lf 15771984035) (lf 85767007567900) (lf 15771984035) (lf 15771984035)) (node (lf 1053955576127045770) (lf 9150612001129799385178) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023543) (lf 7674566195271317061658) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 900819990092513334) (lf 5435957261) (lf 5435957261)) (node (lf 3959840787) (lf 102259682132008) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 7674539163777948139528) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 909828290805055524) (lf 3178765) (lf 3178765))) (node (node (lf 102815008792731) (lf 1026940571136852058) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 1026940568519524404) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 891817192172601406) (lf 3440955) (lf 3440955))) (node (node (lf 1008911880453079196) (lf 12214435894) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55530505183301) (lf 1035933474257289280) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288167125515646877738) (lf 7231817312605183361044) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 12885606464) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 8412697192288196706376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 7674638249566820237332) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 1008892084880637963) (lf 352267) (lf 352267)) (node (lf 1062952877965000868) (lf 864776895462899740) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 7449731147) (lf 101166210834470) (lf 7449731147) (lf 7449731147)) (node (lf 140754200477928) (lf 127555698114586) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1812111379) (lf 1035930178205564986) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 119852807929896) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 7674593206973476683784) (lf 6510321755) (lf 6510321755)) (node (lf 3293463) (lf 8781442903887011250214) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638235) (lf 1117019159478976523) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819292335) (lf 1035927976699068470) (lf 12819292335) (lf 12819292335)) (node (lf 65428391780423) (lf 8781343810401557757964) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211591) (lf 891820484265033796) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 10469212167) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 15033172044) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 1035947767908483148) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317522370640) (lf 7305604289999667413014) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 385041) (lf 119856096297000) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 8265123215508996046876) (lf 11879702699) (lf 11879702699)) (node (lf 6510223437) (lf 630578720528236552) (lf 6510223437) (lf 6510223437)) (node (lf 17248936127) (lf 7305676353091263610912) (lf 17248936127) (lf 17248936127))) (node (node (lf 1243008891726479364) (lf 981894675969933319) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 136352328261814) (lf 100061329932340) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555800609) (lf 101164197281800) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195173) (lf 936839987864404006) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 426024) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744801) (lf 8412580091001303466042) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526567) (lf 747674509863337996) (lf 131407143526567) (lf 131407143526567)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 12483387450) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 125359358771296) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249747592) (lf 1026943867054456918) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 679987) (lf 127555698081814) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 5771788299) (lf 1695883) (lf 1695883)) (node (lf 3288670225) (lf 123151745187880) (lf 3288670225) (lf 3288670225)) (node (lf 14698569923) (lf 828744803935240200) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 128652189450316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816351084699) (lf 1008916274136809524) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 127552476348424) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 7674701315354766327856) (lf 3260721) (lf 3260721))) (node (node (lf 87046201075363972919820304) (lf 13422362676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 8634058113476532584506) (lf 13624713411) (lf 13624713411)) (node (lf 1117020816129425608) (lf 1044946173620207628) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3514795))) (node (node (node (lf 1122313) (lf 15301927012) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1026906483658653724) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132727140427) (lf 8634103170363527299168) (lf 51132727140427) (lf 51132727140427)) (node (lf 7986798679) (lf 738675007189975066) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 1026920779659116598) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1053944574500093992) (lf 12550824099) (lf 12550824099)) (node (lf 1549291054346977352) (lf 6125039683181291503624) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293453) (lf 7674737337554715590692) (lf 3293453) (lf 3293453))) (node (node (lf 120409073868947) (lf 1117012562409111563) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356211743) (lf 1035951066443415604) (lf 35738356211743) (lf 35738356211743)) (node (lf 13134604253569890156580) (lf 666609716570521612) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244351) (lf 936856486981271620) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (node (lf 13490495683) (lf 8634058116775067467840) (lf 13490495683) (lf 13490495683)) (node (lf 131407411765419) (lf 6051252713483388846100) (lf 131407411765419) (lf 131407411765419)) (lf 3539307))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 3422871587) (lf 109963645616186) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 9150611986836148224064) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071985919098699946) (lf 7674566191972782178324) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 79791760605864921497911300) (lf 15704342539) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684976293) (lf 85767678754844) (lf 12684976293) (lf 12684976293)) (node (lf 51132727140421) (lf 765688910319009804) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712130743) (lf 747682206444732442) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 102259682131979) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 981894675969933352) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51133398212635) (lf 1044923083607244808) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 8781587017975575740452) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539877081226) (lf 1035951068658057312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732412989545260630046) (lf 864791189114060854) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 125909316706469) (lf 1044917586317459468) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408193) (lf 111063023157322) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 136352327729216) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177416278150) (lf 8634085142770878251080) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449927727) (lf 7674737328758622568468) (lf 7449927727) (lf 7449927727))) (node (node (lf 1663115) (lf 1116978477548142603) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 8265042150715703230492) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 15570763899) (lf 16040730831) (lf 16040730831)) (node (lf 1007707) (lf 127553684307994) (lf 1007707) (lf 1007707))) (node (node (lf 12013707411) (lf 105558217064459) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1008926169741606952) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 7453250292487068925960) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 936849888703545382) (lf 3277083) (lf 3277083))) (node (node (lf 103914654638221) (lf 102265050841116) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 8265123229802647207990) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012120989734) (lf 7305631306099873546252) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490121) (lf 1044949476047454278) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 1105960) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 14630469718) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1053965465221333068) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317387923504) (lf 6493992586751244533782) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 385055) (lf 136348502523944) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 8412724189696705167388) (lf 12819226795) (lf 12819226795)) (node (lf 123159329751240) (lf 6272559592575707807752) (lf 123159329751240) (lf 123159329751240)) (node (lf 2105593) (lf 891813892027105312) (lf 2105593) (lf 2105593))) (node (node (lf 47830836371475) (lf 1117002668079775816) (lf 47830836371475) (lf 47830836371475)) (node (lf 1531963) (lf 102259682132020) (lf 1531963) (lf 1531963)) (node (lf 1585320401323032608) (lf 7674728314962298044424) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309863) (lf 7674638261661448142890) (lf 3309863) (lf 3309863))) (node (node (lf 1319071) (lf 622632) (lf 1319071) (lf 1319071)) (node (lf 141300197695665) (lf 102260353368122) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805189808295) (lf 7674638245168773726220) (lf 135805189808295) (lf 135805189808295)) (lf 3342681))) (node (node (node (lf 13221798021) (lf 1105996) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 128658162139236) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 58829979623499) (lf 1053968763756265558) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 1044949472826228758) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 125351036878859) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 981884780365135912) (lf 1466419) (lf 1466419)) (node (lf 14094467220) (lf 1044917586049024008) (lf 14094467220) (lf 14094467220)) (node (lf 3383707) (lf 828755800930730020) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 125353654517846) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 123151745384500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789603) (lf 5903624713299868942348) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 1044943977012838448) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454623) (lf 15301640244) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 8043681241621995257920) (lf 15235342531) (lf 15235342531)) (node (lf 136355080077512) (lf 5682272796012252938260) (lf 136355080077512) (lf 136355080077512)) (lf 3506533)))) (node (node (node (node (lf 155655) (lf 3539313) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 123157785346106) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 1026930672914759752) (lf 47833655337027) (lf 47833655337027)) (node (lf 7315742797) (lf 828753600833699860) (lf 7315742797) (lf 7315742797))) (node (node (lf 900799099506311300) (lf 16644137080) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12685025445) (lf 8043600157037493141532) (lf 12685025445) (lf 12685025445)) (node (lf 100344827939109294114947084) (lf 101165808181280) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2039929) (lf 7305703371390492999706) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 981886979388424203) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 1117002666804314152) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696388745191309338) (lf 7674584199774221926408) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3195157) (lf 7674611237864660615206) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 1117015861950873696) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 8043681236124437119030) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 6493947545257412608012) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522881) (lf 15570763864) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 123158724870216) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964805) (lf 119852807929932) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411994831) (lf 936830092259754004) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9887797105876965343236) (lf 102263909990440) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449485359) (lf 1026906483658948636) (lf 7449485359) (lf 7449485359)) (node (lf 1695943) (lf 5682227753418909384712) (lf 1695943) (lf 1695943)) (node (lf 893021) (lf 1044925284241145888) (lf 893021) (lf 893021))) (node (node (lf 14161207443) (lf 1008911878707740736) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1117012562409111592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843407) (lf 7674638242969750470664) (lf 1843407) (lf 1843407)) (node (lf 3178785) (lf 7305793449980110340134) (lf 3178785) (lf 3178785))) (node (node (lf 846763051944411276) (lf 10469687324) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421873) (lf 8412724203990356328502) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805726957799) (lf 828752500785184780) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391821) (lf 127557308186704) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 1105972) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 15704342614) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035269) (lf 1117018059967332428) (lf 128107132035269) (lf 128107132035269)) (node (lf 974947) (lf 7305658333195195957270) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 105557411659787) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 8634103132980131954716) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 7453151213295266594824) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018049) (lf 7305793446681575456800) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256777044239291965446) (lf 123151745384459) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104749883086422042) (lf 105558217064500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101206689) (lf 891787498916200456) (lf 15101206689) (lf 15101206689)) (node (lf 3522857) (lf 7674737340853250474026) (lf 3522857) (lf 3522857))) (node (node (lf 12819095703) (lf 15301640232) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545760) (lf 1035930175722324026) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076843046387410583718) (lf 7453340366678639755276) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473755))) (node (node (node (lf 188423) (lf 14630469639) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 85765396955164) (lf 12550791339) (lf 12550791339)) (node (lf 129207314800843) (lf 9150593986731289870426) (lf 129207314800843) (lf 129207314800843)) (node (lf 991349) (lf 7010483408616565243930) (lf 991349) (lf 991349))) (node (node (lf 1140957193) (lf 837769590141796363) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 1116992771199516712) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419557713788998) (lf 7010456377123196321800) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260681) (lf 7453277329477995986980) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 1008926169741606923) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581245) (lf 125351037157428) (lf 1581245) (lf 1581245)) (node (lf 15772442819) (lf 6493920523659648335884) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 1044949474571059248) (lf 3522871) (lf 3522871))) (node (node (lf 123708011454609) (lf 102266795671606) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 1026926274868248640) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609034) (lf 6051225691885624573972) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 136351925076026) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1026930672914841672) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726117) (lf 747678907909849108) (lf 15906726117) (lf 15906726117))) (node (node (lf 1138699) (lf 837755301926486044) (lf 1138699) (lf 1138699)) (node (lf 12684927117) (lf 8043618171436002656284) (lf 12684927117) (lf 12684927117)) (node (lf 5436465223) (lf 936838890701586468) (lf 5436465223) (lf 5436465223)) (node (lf 206716307144792) (lf 891813891624452122) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7674638256168252833928) (lf 1026922976333217803) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957927) (lf 125351037075496) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569883) (lf 7231871349203642138632) (lf 14698569883) (lf 14698569883)) (node (lf 3211543) (lf 7674638259462424887334) (lf 3211543) (lf 3211543))) (node (node (lf 10478164982626875817996) (lf 1053967666459263076) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819325111) (lf 981884780365316150) (lf 12819325111) (lf 12819325111)) (node (lf 1062975421309026468) (lf 7453178237092054122508) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227973) (lf 1044949475510583358) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 136352864600136) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933166964745) (lf 128649974693964) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 6125012669280108625942) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 5100601355) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228243495) (lf 981870486714236956) (lf 4228243495) (lf 4228243495)) (node (lf 6510223439) (lf 7305541231908302716936) (lf 6510223439) (lf 6510223439)) (node (lf 1941693) (lf 7674593220167616217120) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 1053947873035026443) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1053967664244621352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159933730974) (lf 882806691161735176) (lf 123159933730974) (lf 123159933730974)) (node (lf 3293473) (lf 891803991590617126) (lf 3293473) (lf 3293473))) (node (node (lf 2214846487) (lf 126454307012636) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744825) (lf 9150611981338590085174) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805324288167) (lf 828753600296828940) (lf 135805324288167) (lf 135805324288167)) (lf 3211601))) (node (node (node (lf 10000343173) (lf 12482723847) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 126458467762266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 1035947767908483158) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007667) (lf 855785094336987158) (lf 1007667) (lf 1007667))) (node (node (lf 1695889) (lf 5100699659) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 109955995041832) (lf 4362477615) (lf 4362477615)) (node (lf 1794259) (lf 6051207670890045292552) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 936836689329520672) (lf 3195139) (lf 3195139))) (node (node (lf 86871553228934) (lf 125353654517836) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276715) (lf 109956263641140) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 909801897425715208) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 101166881636400) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293661) (lf 12214255668) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 8265123232001670463546) (lf 5033730115) (lf 5033730115)) (node (lf 128108608659657) (lf 1044943974596919308) (lf 128108608659657) (lf 128108608659657)) (lf 3408225))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (node (lf 15772115115) (lf 85767678656540) (lf 15772115115) (lf 15772115115)) (node (lf 1053962173398212746) (lf 8634112174264247173210) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8121147495) (lf 720660608680460314) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 100061329932299) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 102260353220648) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 693629115311538184) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 936849888569327652) (lf 3195149) (lf 3195149))) (node (node (lf 102814874558611) (lf 1035947767908483083) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 1035947767908483124) (lf 35738356244535) (lf 35738356244535)) (node (lf 55531981545509) (lf 7305577262904345001996) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506491) (lf 104465953390654) (lf 3506491) (lf 3506491))) (node (node (lf 8265006124671624773776) (lf 12214517814) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55530505150469) (lf 8265123235300205346880) (lf 55530505150469) (lf 55530505150469)) (node (lf 130307900334283) (lf 7305604288900155785236) (lf 130307900334283) (lf 130307900334283)) (lf 3441003)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 55528088969251) (lf 119859653066816) (lf 55528088969251) (lf 55528088969251)) (node (lf 98531217821735768159698950) (lf 8486484168583169130568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960551) (lf 101165002588180) (lf 7449960551) (lf 7449960551))) (node (node (lf 614411) (lf 1026906486007955484) (lf 614411) (lf 614411)) (node (lf 1062946280492531852) (lf 8043645193033766928412) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 7449731143) (lf 127554489901094) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315186360) (lf 7674737332057157451802) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1812127763) (lf 1053944574500093963) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 123151745466408) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869901) (lf 747672310840082440) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 855785095410728998) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 1117021358502264843) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292319) (lf 1008906378532274230) (lf 12819292319) (lf 12819292319)) (node (lf 61029808136231) (lf 6051252709085342334988) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 1044943978355015748) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (node (lf 30239724199971) (lf 15301640268) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852041) (lf 1053962166686400588) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317522370608) (lf 693636811892932630) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 647185) (lf 123154362794024) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 8412697168098940895260) (lf 11879702695) (lf 11879702695)) (node (lf 6510223433) (lf 1044912088490803208) (lf 6510223433) (lf 6510223433)) (node (lf 2023663) (lf 7453250305681208459296) (lf 2023663) (lf 2023663))) (node (node (lf 10537312403) (lf 981894675969933323) (lf 10537312403) (lf 10537312403)) (node (lf 136352328261814) (lf 981884780365135924) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555735073) (lf 127555697967112) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 1044949473899970598) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 12214255656) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171377) (lf 900822185156345914) (lf 106115557171377) (lf 106115557171377)) (node (lf 127008828350631) (lf 1044926382410612748) (lf 127008828350631) (lf 127008828350631)) (lf 3178841))) (node (node (node (lf 11074117765) (lf 12886007872) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 126458870415456) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249731208) (lf 1035951066443415638) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 111830139851395718072385586) (lf 7305766419586253045782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302663) (lf 9328836660) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 125351036878888) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569875) (lf 7010438362724686807048) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 136347495530507) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 1026930672914726964) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6913024067) (lf 1071931485487562760) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 7305793455477668479024) (lf 3309873) (lf 3309873))) (node (node (lf 10625756967207516225552) (lf 622644) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 9150566947541339553850) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093924) (lf 8781559983183671934988) (lf 136355080093924) (lf 136355080093924)) (lf 3375461))) (node (node (node (lf 40134925950981) (lf 15436144742) (lf 40134925950981) (lf 40134925950981)) (node (lf 11879669925) (lf 1035913683047612444) (lf 11879669925) (lf 11879669925)) (node (lf 59928820162635) (lf 9150612004428334268512) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986798647) (lf 828753601236353050) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 1116992771199516683) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 105558217064488) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248956297302) (lf 6493974564656153624584) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3326221) (lf 891802892078989348) (lf 3326221) (lf 3326221))) (node (node (lf 6862900449933387776138) (lf 1117012563684425818) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 1035953265466703924) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604257418382180388) (lf 1044916486805815308) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277119) (lf 107764488273988) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 9150566950839874437184) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071986469458690250) (lf 6125039689778361270292) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 12482871354) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 109956934762568) (lf 15369543813) (lf 15369543813)) (node (lf 1941613) (lf 720657310145576980) (lf 1941613) (lf 1941613))) (node (node (lf 9740205152082650513412) (lf 15704612970) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906201765) (lf 981870486713958428) (lf 15906201765) (lf 15906201765)) (node (lf 59928820162629) (lf 936830094205911060) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023655) (lf 7231889373497756303386) (lf 2023655) (lf 2023655))) (node (node (lf 14026940557) (lf 102263910137914) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 1008916274136809512) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 50033349713947) (lf 828752500516749320) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 127554355396644) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 1035951066443415563) (lf 1286173) (lf 1286173)) (node (lf 106115691405495) (lf 864791189785149494) (lf 106115691405495) (lf 106115691405495)) (node (lf 130307766132933) (lf 6051225687487578062860) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 127556906319946) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 10773132748219717271556) (lf 13422395464) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035941177349128326) (lf 9150593976835685220424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076833839) (lf 891794095985967124) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155085) (lf 9328558120) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 85767678951452) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 936857582399258694) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 6125057710773940551712) (lf 1007675) (lf 1007675))) (node (node (lf 14161191059) (lf 105562176667712) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1026940568519524392) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101288655) (lf 828759097586614280) (lf 15101288655) (lf 15101288655)) (node (lf 3293467) (lf 101166210547750) (lf 3293467) (lf 3293467))) (node (node (lf 103914386137229) (lf 105563585773596) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 8412697182392592056374) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777123) (lf 7453205258689818394636) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162443) (lf 127556637098054) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 327691) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 15033172054) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107132035271) (lf 1117015860944044108) (lf 128107132035271) (lf 128107132035271)) (node (lf 958563) (lf 7674584207470803320854) (lf 958563) (lf 958563))) (node (node (lf 647199) (lf 100059182432263) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 8486511165991677591580) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322158224) (lf 6493920521460625080328) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105569) (lf 936849888300892192) (lf 2105569) (lf 2105569))) (node (node (lf 10256632915856606773254) (lf 9328836684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 102260353220660) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401054597152) (lf 882780299661443080) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326247) (lf 1044931881982099498) (lf 3326247) (lf 3326247))) (node (node (lf 10671579287) (lf 704552) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695649) (lf 981886979388571706) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394310) (lf 792710506137124876) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 622603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736874783047434250) (lf 136354743648356) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99739700883462732043010058) (lf 8412724223781565628506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 127553415872534) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 126450682724363) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 1026920777309929512) (lf 3691421747) (lf 3691421747)) (node (lf 14094467220) (lf 5903651732698609958920) (lf 14094467220) (lf 14094467220)) (node (lf 3178761) (lf 7674611236765148987428) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 126450683002891) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 125351037075508) (lf 12953559227) (lf 12953559227)) (node (lf 15772475619) (lf 6051198665889813790732) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 909823887658270768) (lf 3522869) (lf 3522869))) (node (node (lf 106113677893777) (lf 15435874356) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 105558888251456) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 5903633724897170210836) (lf 1925227) (lf 1925227)) (lf 3539301)))) (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 1053952271081635912) (lf 47834058006599) (lf 47834058006599)) (node (lf 893029) (lf 7231871355800711905300) (lf 893029) (lf 893029))) (node (node (lf 900799099506311300) (lf 85770967089180) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879620749) (lf 8264961085922410414108) (lf 11879620749) (lf 11879620749)) (node (lf 100344827939107644646129676) (lf 936836691678330912) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1693419988264583256) (lf 7674638252865355120666) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879587985) (lf 981886982677020730) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 5771984936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 738665111585325064) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227925) (lf 828759099599880230) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 1117015860944044043) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 8265042165009354391606) (lf 12953575583) (lf 12953575583)) (node (lf 1062977070778040516) (lf 7010456379322219577356) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3547567) (lf 130857454469230) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 125357748158536) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 123151745466444) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 1044949472692011028) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474035109892) (lf 109960223064104) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3154468903) (lf 1035913683047907356) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 5903588682303826657288) (lf 16040714439) (lf 16040714439)) (node (lf 1711434936395595868) (lf 6494001599448057430048) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013756563) (lf 1008911876090232843) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1026943867054456872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843359) (lf 792708307113869320) (lf 1843359) (lf 1843359)) (node (lf 3211553) (lf 7674728331454972461094) (lf 3211553) (lf 3211553))) (node (node (lf 846764701413179532) (lf 119857237147676) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421857) (lf 8486511180285328752694) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777095) (lf 7453223273088327909388) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 1071971067906162768) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 1138740) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 16643981398) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 1053968763756265548) (lf 114912455598217) (lf 114912455598217)) (node (lf 974931) (lf 7674593214670058078230) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 109955995041803) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 9150611967044938924060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329702032) (lf 7674512142180183867400) (lf 123159329702032) (lf 123159329702032)) (node (lf 17248821441) (lf 7674737335355692335136) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517546408279781031942) (lf 123154631229516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178124557991190806554) (lf 981890277923356724) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345375905) (lf 1044943974328483848) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162411) (lf 909820589123387434) (lf 3162411) (lf 3162411))) (node (node (lf 1302679) (lf 15435874344) (lf 1302679) (lf 1302679)) (node (lf 9445602264933595480224) (lf 1053944574500241466) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266164902) (lf 7453376395475658784780) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490139))) (node (node (node (lf 319495) (lf 14630838362) (lf 319495) (lf 319495)) (node (lf 15772016811) (lf 837755296490520604) (lf 15772016811) (lf 15772016811)) (node (lf 129207314768067) (lf 8486529214475047567450) (lf 129207314768067) (lf 129207314768067)) (node (lf 958565) (lf 7231844337501482516506) (lf 958565) (lf 958565))) (node (node (lf 2214731789) (lf 837769595577647158) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 864793387331960872) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788950) (lf 7305604282303086018568) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293449) (lf 792723700276658212) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 1008926172627337306) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 126450683002932) (lf 12953559197) (lf 12953559197)) (node (lf 15772442787) (lf 828743704692031500) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 127555160703024) (lf 3359035) (lf 3359035))) (node (node (lf 864779649745649808) (lf 105565330604086) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 42336097181763) (lf 1035933474257207360) (lf 42336097181763) (lf 42336097181763)) (node (lf 109412288176133265261609002) (lf 6125012668180596998164) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 109964048269376) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1053952271081717832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941739) (lf 7453250299084138692628) (lf 1941739) (lf 1941739))) (node (node (lf 106507) (lf 864776894657298443) (lf 106507) (lf 106507)) (node (lf 15906152589) (lf 8264979100320919928860) (lf 15906152589) (lf 15906152589)) (node (lf 7449747535) (lf 792724802137096230) (lf 7449747535) (lf 7449747535)) (node (lf 136905775456441) (lf 909828290133966874) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 1026922978950807610) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 126450682921000) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698504347) (lf 7305658325498614562824) (lf 14698504347) (lf 14698504347)) (node (lf 3227927) (lf 792724799788285990) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 1117018059967332363) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 1008906378532192310) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070777794724) (lf 7674539165976971395084) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3260741) (lf 127556100227134) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 1105931) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 704588) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852101) (lf 1008926169741606988) (lf 48933703852101) (lf 48933703852101)) (node (lf 1076488969238724782) (lf 828747003898052630) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 139275) (lf 9328754728) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 1026906483659030556) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 7453115184498247565320) (lf 53331750395977) (lf 53331750395977)) (node (lf 17181802684) (lf 747685504979615776) (lf 17181802684) (lf 17181802684))) (node (node (lf 29139004465171) (lf 1116998268757737483) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184567) (lf 837769590141796404) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 891813890416492552) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 1044943976341749798) (lf 3326241) (lf 3326241))) (node (node (lf 4228128799) (lf 128653330300956) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 864793388137316410) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 7453232280287582666764) (lf 128108608413863) (lf 128108608413863)) (lf 3244369))) (node (node (node (lf 11074084997) (lf 12483354682) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 128657491050586) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 1053962166686400598) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 811091) (lf 936849887629803542) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 9328754740) (lf 1302667) (lf 1302667)) (node (lf 35737416572945) (lf 5100699688) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728707) (lf 6124994647185017716744) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 127554086961184) (lf 3227907) (lf 3227907))) (node (node (lf 100065692762246) (lf 126450682920971) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911276699) (lf 109956934729780) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 936823495189987336) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 127555698294832) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808796176) (lf 12482723892) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 8412697184591615311930) (lf 5033746499) (lf 5033746499)) (node (lf 136904835915977) (lf 7674755338759085572108) (lf 136904835915977) (lf 136904835915977)) (lf 3440993))) (node (node (node (lf 1368199) (lf 15033171979) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 981870486713860124) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 9150639022727563657306) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 7305649328194964455450) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 981886979388424232) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 1044919785072312328) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 127555698196516) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603027) (lf 1053962166686400523) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 1117012562409111604) (lf 35738356244511) (lf 35738356244511)) (node (lf 13134604257418382426180) (lf 7453151215494289850380) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522875) (lf 127556101013566) (lf 3522875) (lf 3522875))) (node (node (lf 1008911880453079184) (lf 119858981978166) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953832472922519257092) (lf 8412697187890150195264) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407411962059) (lf 7674539170375017906196) (lf 131407411962059) (lf 131407411962059)) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 123158187999296) (lf 55528894275619) (lf 55528894275619)) (node (lf 927851487757353094) (lf 8634058121173113978952) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7449960527) (lf 855765298966937620) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155211) (lf 1026906486276390940) (lf 1155211) (lf 1155211)) (node (lf 1062952877965000844) (lf 8265006121918684200988) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14027448523) (lf 891809491497566256) (lf 14027448523) (lf 14027448523)) (node (lf 140754200477880) (lf 891797394520850458) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3422773267) (lf 1053944576715079738) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669463) (lf 125351037157416) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 1044926382142177288) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 882806693175001126) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186389) (lf 10469310492) (lf 103914386186389) (lf 103914386186389)) (node (lf 7084410014100092207262) (lf 1026920777310191670) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13208400242012121219142) (lf 6125039685380314759180) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260743) (lf 936856480538820676) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 10469212171) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 15435874380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101460473106039095364) (lf 1117012562409111628) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1657385143260282928) (lf 1044919786011836438) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 253963) (lf 126453166161960) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 8486484144393913319452) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 5534689829625983565832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023615) (lf 828759099197227040) (lf 2023615) (lf 2023615))) (node (node (lf 10537312389) (lf 1008916276754251848) (lf 10537312389) (lf 10537312389)) (node (lf 16644513974) (lf 1008906378532012084) (lf 16644513974) (lf 16644513974)) (node (lf 53332287299617) (lf 7305766411889671651336) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 127554489614374) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 12482723880) (lf 10805829787) (lf 10805829787)) (node (lf 106115557171361) (lf 8043681238323460374586) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726941383) (lf 7453250294686092181516) (lf 135805726941383) (lf 135805726941383)) (lf 3211609))) (node (node (node (lf 13221601413) (lf 12885426187) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508196) (lf 128657893703776) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1663051) (lf 1035953265466703958) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 7674737329858134196246) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 119855827861556) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 126450682724392) (lf 12953460911) (lf 12953460911)) (node (lf 14161584277) (lf 7305586267904576503816) (lf 14161584277) (lf 14161584277)) (node (lf 3449251) (lf 7674593222366639472676) (lf 3449251) (lf 3449251))) (node (node (lf 32437673631771) (lf 123154362794070) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 1117002666804314164) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504023779) (lf 1071984263790706696) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 882802289893998640) (lf 3375413) (lf 3375413))) (node (node (lf 10625756967207516209168) (lf 704564) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235326147) (lf 8412724206189379584058) (lf 15235326147) (lf 15235326147)) (node (lf 128108541542600) (lf 936825694213242892) (lf 128108541542600) (lf 128108541542600)) (lf 3391845))) (node (node (node (lf 40134926016521) (lf 15436177510) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685025451) (lf 1053928081825529884) (lf 12685025451) (lf 12685025451)) (node (lf 44535388921869) (lf 9150639028225121796196) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 7231871359099246788634) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 864793387331960843) (lf 5436219409) (lf 5436219409)) (node (lf 837769598262853778) (lf 981890277923356712) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248486510664) (lf 7305631303900850290696) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3162383) (lf 8781541981979301953572) (lf 3162383) (lf 3162383))) (node (node (lf 8043492070650799079562) (lf 1026943867054456839) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96111964126363120197550110) (lf 1117018059967332404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108474425541) (lf 8781316788803793485836) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309887) (lf 936857586492899398) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 128655075131446) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 8412724209487914467392) (lf 15369543875) (lf 15369543875)) (node (lf 1071986469458690218) (lf 7010483405318030360596) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 12482953274) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 981894675969966152) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893035) (lf 7305649324896429572116) (lf 893035) (lf 893035))) (node (node (lf 9740205152083120300038) (lf 16644104312) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12684976269) (lf 1008892084880834588) (lf 12684976269) (lf 12684976269)) (node (lf 44535388872717) (lf 936830094608564244) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023607) (lf 7453250302382673575962) (lf 2023607) (lf 2023607))) (node (node (lf 10805715081) (lf 102260353220619) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 1026930672914726952) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191374922) (lf 7305649318299359805448) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3326223) (lf 1071984265669754916) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 1053965467167572064) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 8043645207327418089526) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132901) (lf 6125012663782550487052) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473729) (lf 114361558040656) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 10773348921001831055364) (lf 13422477384) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 8634103157169387765832) (lf 1646665) (lf 1646665)) (node (lf 13503516619794991923246) (lf 1044943975133790228) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887580933094851559428) (lf 100059182333963) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 981870486714155036) (lf 3288719399) (lf 3288719399)) (node (lf 1695947) (lf 15570264152) (lf 1695947) (lf 1695947)) (node (lf 1007725) (lf 6493992592248802672672) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 105558888153099) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 1035947767908483112) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843419) (lf 7305703361494888349704) (lf 1843419) (lf 1843419)) (node (lf 3375389) (lf 127555698212902) (lf 3375389) (lf 3375389))) (node (node (lf 846764701413228692) (lf 109961632350236) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926222913568) (lf 8634058111277509328950) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643271) (lf 7674566187574735667212) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195211) (lf 936859779073704010) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 1138728) (lf 2483134469) (lf 2483134469)) (node (lf 127005338427555) (lf 15301640278) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912455614601) (lf 1035953265466703948) (lf 114912455614601) (lf 114912455614601)) (node (lf 958547) (lf 6494001593950499291158) (lf 958547) (lf 958547))) (node (node (lf 647215) (lf 100064618266676) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 8634085118581622439964) (lf 12819226791) (lf 12819226791)) (node (lf 114912791167120) (lf 7231790284410349322248) (lf 114912791167120) (lf 114912791167120)) (node (lf 2105537) (lf 101165807894560) (lf 2105537) (lf 2105537))) (node (node (lf 10256777031044682629126) (lf 119856096297036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909034) (lf 981886979388424244) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12986944727638820388896) (lf 1044942874816839688) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424553) (lf 127555698245674) (lf 3424553) (lf 3424553))) (node (node (lf 12819095707) (lf 14630469672) (lf 12819095707) (lf 12819095707)) (node (lf 141300197630113) (lf 1008908577555447866) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394278) (lf 936849886958714892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391835))) (node (node (node (lf 1105927) (lf 1106006) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601226) (lf 136354877866086) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 99740291179273090748661770) (lf 8486511200076538052698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 6051252716781923729434) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 128649974415371) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 1035927976698888232) (lf 3959857203) (lf 3959857203)) (node (lf 1605780) (lf 6125012661583527231496) (lf 1605780) (lf 1605780)) (node (lf 3211529) (lf 828759099465662500) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 136348502523990) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548475) (lf 126450682921012) (lf 1548475) (lf 1548475)) (node (lf 15504007363) (lf 6124985642184786214924) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 1044946176036126768) (lf 3359031) (lf 3359031))) (node (node (lf 123705863938193) (lf 15704342580) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 981890277923455040) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084363) (lf 7674521155976508391444) (lf 61030211084363) (lf 61030211084363)) (lf 3359079)))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 126456320278586) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1117002666804346952) (lf 56630687899719) (lf 56630687899719)) (node (lf 893005) (lf 7305658332095684329492) (lf 893005) (lf 893005))) (node (node (lf 109960357789828) (lf 85765396856843) (lf 109960357789828) (lf 109960357789828)) (node (lf 15906250917) (lf 8412535038512355262492) (lf 15906250917) (lf 15906250917)) (node (lf 1695823) (lf 87969185333280) (lf 1695823) (lf 1695823)) (node (lf 206716307161204) (lf 792718202718519322) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14027071633) (lf 1008908580172857402) (lf 14027071633) (lf 14027071633)) (node (lf 11437512780695877238806) (lf 119852807847976) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388194831515674) (lf 1044925282630533128) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277077) (lf 7305703377987562766374) (lf 3277077) (lf 3277077))) (node (node (lf 51129505521685) (lf 1035953265466703883) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015911309487) (lf 9150485880549023481910) (lf 105015911309487) (lf 105015911309487)) (node (lf 1062977070778040484) (lf 7231817308207136849932) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178821) (lf 7674737351848366751806) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 125351037157452) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943791) (lf 127553281654804) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279629) (lf 109960491499560) (lf 10537279629) (lf 10537279629)) (node (lf 4228243499) (lf 1053928081825824796) (lf 4228243499) (lf 4228243499)) (node (lf 1958095) (lf 6272523563778688778248) (lf 1958095) (lf 1958095)) (node (lf 2105581) (lf 828753601639006240) (lf 2105581) (lf 2105581))) (node (node (lf 14161240211) (lf 1026926274868150283) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 1035951066443415592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794255) (lf 1044931879700398088) (lf 1794255) (lf 1794255)) (node (lf 3244321) (lf 882796792335859750) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 123155772080156) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 8486529194683838267446) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777063) (lf 1044925282898968588) (lf 131407277777063) (lf 131407277777063)) (lf 3490125))) (node (node (node (lf 4630814725) (lf 12214919222) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 123159932829786) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 1117021358502264908) (lf 128106595131529) (lf 128106595131529)) (node (lf 974899) (lf 1044926383081701398) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 109960491499572) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 100059182432296) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 666607517547266056) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 891800693055733792) (lf 3162371) (lf 3162371))) (node (node (lf 100615985488019) (lf 125353386082380) (lf 100615985488019) (lf 100615985488019)) (node (lf 105016045559979) (lf 1008911876090232884) (lf 105016045559979) (lf 105016045559979)) (node (lf 140752589553824) (lf 8781541966586139164680) (lf 140752589553824) (lf 140752589553824)) (node (lf 3195179) (lf 127554758049834) (lf 3195179) (lf 3195179))) (node (node (lf 1564831) (lf 15704342568) (lf 1564831) (lf 1564831)) (node (lf 9445602263833815416992) (lf 1026922976333447226) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870067985174806694) (lf 7674737324360576057356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539291))) (node (node (node (lf 581639) (lf 14630469643) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 864776894657396764) (lf 12550758563) (lf 12550758563)) (node (lf 981897982089117834) (lf 8634103167064992415834) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958517) (lf 7305631313796454940698) (lf 958517) (lf 958517))) (node (node (lf 3288473613) (lf 864791188308672523) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 900822184887795752) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348809) (lf 7453178234893030866952) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 1044931881579446308) (lf 3326217) (lf 3326217))) (node (node (lf 87421711769747) (lf 1026940568519524363) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548445) (lf 1008926169741606964) (lf 1548445) (lf 1548445)) (node (lf 8634112179769926238370) (lf 7010429357724455305228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391803) (lf 1071984266475061296) (lf 3391803) (lf 3391803))) (node (node (lf 1008894837821505680) (lf 109963377180726) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55530505150531) (lf 1026926274868330560) (lf 55530505150531) (lf 55530505150531)) (node (lf 109412288176133265261412394) (lf 7010456383720266088468) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359083)))) (node (node (node (node (lf 548899) (lf 3424633) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 12885524544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 8265123239698251857992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941733) (lf 7305703368091958116372) (lf 1941733) (lf 1941733))) (node (node (lf 221195) (lf 85767007469579) (lf 221195) (lf 221195)) (node (lf 846773498378748044) (lf 8412553052910864777244) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 5302214727) (lf 101166210785318) (lf 5302214727) (lf 5302214727)) (node (lf 141303956185273) (lf 101165405241370) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1543675923) (lf 1035930175722176523) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 128649974612008) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410617757850) (lf 7453232278088559411208) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277079) (lf 1044931881713664038) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 1053968763756265483) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 1026920777310109750) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 693631314334793740) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 7674737355146901635140) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 9060024331) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 14630469708) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120437257) (lf 1026940568519524428) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449747505) (lf 7010456384819777716246) (lf 7449747505) (lf 7449747505))) (node (node (lf 253969) (lf 5771689995) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 1035913683047989276) (lf 7449600047) (lf 7449600047)) (node (lf 5436448841) (lf 7674476113383164837896) (lf 5436448841) (lf 5436448841)) (node (lf 17249001711) (lf 1044926383752790048) (lf 17249001711) (lf 17249001711))) (node (node (lf 10182836931262867980292) (lf 109960491614280) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12886417590) (lf 100060658843700) (lf 12886417590) (lf 12886417590)) (node (lf 53332555800657) (lf 936849886690279432) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178789) (lf 909818390100131878) (lf 3178789) (lf 3178789))) (node (node (lf 2080595991) (lf 136349911810076) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 8043645209526441345082) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526599) (lf 7674593209172499939340) (lf 131407143526599) (lf 131407143526599)) (lf 3342673))) (node (node (node (lf 13221568645) (lf 12482723851) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 136354072559706) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 1117012562409111638) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 811059) (lf 101165136805910) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 5771788295) (lf 1433739) (lf 1433739)) (node (lf 4362477609) (lf 119852807651368) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 6493929528659879837704) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 828753601907441700) (lf 3260675) (lf 3260675))) (node (node (lf 100066162565254) (lf 128649974611979) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911211163) (lf 981894675969933364) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806339) (lf 1044949471886704648) (lf 6778806339) (lf 6778806339)) (node (lf 3244337) (lf 7305766433879904206896) (lf 3244337) (lf 3244337))) (node (node (lf 10625756950164884652048) (lf 12885426228) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 8486484160886587736122) (lf 13356277955) (lf 13356277955)) (node (lf 136904835899593) (lf 909804096448970764) (lf 136904835899593) (lf 136904835899593)) (lf 3490145))) (node (node (node (lf 1630343) (lf 15033524320) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 1008892084880736284) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 8486529217773582450784) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 7674584209669826576410) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 1008906378532012043) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 1026922976333217832) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987498056) (lf 6051252706886319079432) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260685) (lf 1071957877390688292) (lf 3260685) (lf 3260685))) (node (node (lf 120409073885339) (lf 1053962168901124186) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356211759) (lf 1026943867054456884) (lf 35738356211759) (lf 35738356211759)) (node (lf 13134604257418382426148) (lf 7674512144379207122956) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162431) (lf 891820490707484740) (lf 3162431) (lf 3162431))) (node (node (lf 1008911880453062800) (lf 123157516910646) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 97926681079912863791333380) (lf 8486484164185122619456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407411962027) (lf 693635712381304852) (lf 131407411962027) (lf 131407411962027)) (lf 3506539)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 125357211287616) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 9150566955237920948296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960495) (lf 7305793440084505690132) (lf 7449960495) (lf 7449960495))) (node (node (lf 1269899) (lf 1035913683047514123) (lf 1269899) (lf 1269899)) (node (lf 1062952877562298508) (lf 900805692481929244) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14027448519) (lf 127555160989744) (lf 14027448519) (lf 14027448519)) (node (lf 136905708339384) (lf 7674755346455666966554) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10134659219) (lf 1116994970222805003) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 126450683002920) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321741) (lf 6494019600652427411464) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 891813892429758502) (lf 3195163) (lf 3195163))) (node (node (lf 88521223348365) (lf 10469408796) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 1035927976699150390) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 7010483400919983849484) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293511) (lf 1044949475913236548) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 10470121500) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 15704342604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 1026943867054456908) (lf 114912455614661) (lf 114912455614661)) (node (lf 1657385143260282928) (lf 7305631311597431685142) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 385035) (lf 128649974317067) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 8634058096983858167836) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 5682263782215928414216) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958079) (lf 7305703374689027883040) (lf 1958079) (lf 1958079))) (node (node (lf 85771907383428) (lf 1035937874518523976) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 1116992771199516724) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401323098192) (lf 855758701897170952) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227943) (lf 1071984265803972646) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 12885426216) (lf 10805829783) (lf 10805829783)) (node (lf 106115557105825) (lf 8265042167208377647162) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941351) (lf 828759097855049740) (lf 135805726941351) (lf 135805726941351)) (lf 3227993))) (node (node (node (lf 11074183301) (lf 13422878792) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732491784) (lf 136354475212896) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 50033081294923) (lf 1053967664244621398) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023635) (lf 891795195497594902) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 119852807651339) (lf 1695879) (lf 1695879)) (node (lf 12953460881) (lf 100060658843688) (lf 12953460881) (lf 12953460881)) (node (lf 1720516) (lf 7674521149379438624776) (lf 1720516) (lf 1720516)) (node (lf 3482023) (lf 747687704002871332) (lf 3482023) (lf 3482023))) (node (node (lf 32437539397651) (lf 123151745466379) (lf 32437539397651) (lf 32437539397651)) (node (lf 855787295844155546) (lf 5771984948) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15772459235) (lf 5534689831825006821388) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 7674737344151785357360) (lf 3391797) (lf 3391797))) (node (node (lf 106113677910173) (lf 14630469684) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 8634103149472806371386) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129425608) (lf 127552744783884) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424613))) (node (node (node (lf 9740061023700435124228) (lf 15704342535) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879669901) (lf 819740897712701468) (lf 11879669901) (lf 11879669901)) (node (lf 51132458688581) (lf 936823497136144392) (lf 51132458688581) (lf 51132458688581)) (node (lf 2040055) (lf 7305658335394219212826) (lf 2040055) (lf 2040055))) (node (node (lf 9731940489) (lf 900822189384204346) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703204) (lf 1026926274868150312) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248956297288) (lf 7674566185375712411656) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211535) (lf 936838888352776228) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539944263818) (lf 1026943869403299936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732417495893935505438) (lf 8412553067204515938358) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108474425509) (lf 828744804203675660) (lf 128108474425509) (lf 128108474425509)) (node (lf 3350935) (lf 108863999901766) (lf 3350935) (lf 3350935))) (node (node (lf 3422855203) (lf 136351656640566) (lf 3422855203) (lf 3422855203)) (node (lf 15369576645) (lf 8486511185782886891584) (lf 15369576645) (lf 15369576645)) (node (lf 1071986469458493610) (lf 7231844334202947633172) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p35252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e643d3c8230f4d422e05082b901cd11ce05184728dfb01a406486fd10421b94041800720bd1e6e064908b028d1c0606486fd0e02208440886e50f360204004841288eb028c23a510f80ea0aec073510d886e12f2885c3090e85442618490a6a20f00f4055510581a60b82881c6e90ea143fe248806907aa43fa880c06921ff10c420a50fd81921c0437480828e0f1c1c06450fb80d2051a87cc5e908d143de37487b4a1eb1bf4064505fa0be08fa878d0f10191203e414880f0cb543ce02f813ea12301a412b804100fd1d5e3748756a0db03cc12c82a70e8701a484487d10e8608f4009800720d9422603486ed0e324242120d089048143c6381877b8ff61dea390c7150e4141c600c80c920e21b4a3aac7d10ea941d60509074a1df047c876415580e60552876c073039a054a874c073023e43a23c9c8110f2543ae08f90b0a1d306fc0a947a18efe1e8236dc6db01911bfe37f80c8a0e70d14064907302d1439e86483a6a1cb42a40ea507f840a41fa871c06901d6029c04090e18dd21bd286fc11b0289098e1a28262a1bb14642688508a0af01d482b50d181c2434286dc09904c51d2612e87491035436608683c121951dbe414876ea1af01a407981b303aa051486ac7150e5d434e3fd8752a1a3033c17050cf821a0b8237dc7b70efe1bea20ec077093e0f5c20e50cd8eaa1f4437c50cb85760b82864c8170f09431e15d824aa18b1a3c861c6ad102a20a4413474990121d22860c0cf01b6022285fc073023e055282bc2bb20ad150626685408f8f20a43e350bd8ba2163a85dc445098d42e616b83a2902f206440b47058e0a03223b6c66f05ce0c02371c6e30ed942de0f483cca16b0b9c17f50b38946039a852c66f214942c603981cb062e0542852c2e7214942be132874f819241c43a7474d90421d32856c2010b36090a855c8110e7d42a639786e990221ba284fc06d04b2427a853c06b0192422c0a650a585fe40ec1a450a390661db2850c66f05fe412c347408b80a6022a84fc03f00fd1bce41186f29f8f196c3568fc71019418e32d90630fb5425604c806d04024254132873d213b208c3a75089a1121cfa842c1e9079d1cee03690948db71bf441086f08db31e8406486db0e0d1b4639d87430da21b64372879f2109426e38080c8a10b4214041509990221e6a84bc7430fa21e7a84ac201047d424e08d9086a12301fc0028144a11f01547f3408980a60222846c0a3093a039a843d08701911c564088714a1171c54844c8110e01421e381900302891d6e36c875aa10b002420a471190421c42841c06b008203cc840c07f20b7032482d86e4a0ff0b1c03a8315049541f63fd8722a0f7113c26f5069a0d21cea83cc1b7028941de410873a8e3f208c38f5075840e09e23cbc8210f2d41ce38f907190461bfa837c72b03ad05fe04f817e8e83047c0a847178e2e1fec3a0506d828a01fc835c71120d3208437250678e5a4196411870aa0c720cc4064ff381463fca830c6d90e851fc641487f0a0bf1d0c06486d90e09060e04f8182a0bb080411e4183824e060a82dc8210df9416603a82c720af0814125408f80e2023a403c63b0dbf1b7c403505580ee0f5c2104fd780ae3f5a412c8250d59414e08380888ed7027c0c146e18dc21daa81dd03b0ed9414610782110cd1413e2ea8698a09b19cc3465031a0621db2825c8150ebf20a43af46dd902e1b743c283a2a0930b3c1d1504789a6138281ec6ad0a8640f441350458d061b2c19a869c8f033fdc01c46e38dc61e02821c3a5061a41063c0876790661d9a81fc2d71fa540f641487d2a07720cc3ae4ff986021d863568ff90ec140e6172823906151f163e288330e4d40de33f86c0a06b1f343ec8772a06720cc3e250319066204a3dcc8330f7140be40c8760a05b00cc01a856ea0571b2434c46cf87ea00643c788210d9d40a634687d58a7e133640b88190fa9130e26180d30999409e361869aa04b08241038360a04712ac7f55021870e0d7280fc0710212022280ec123027d3f661ef8fd8a037028c25283df08e9406608f813ea02f04fc019822ca02b0d9c1b05013819e034c2995011839a14ca3bbc8210eed403e363900d86d61ad2805c0d301c607ba804c42f1a99401e03b841c811701c4083808aa00b00240028001092610bc2748413028e1e74801c7fb0e2d400620f85b18b4e16c43344fff81b2037c01c4ffd8c1a19b42bd8ffb8d5a1f7c7fcc81910553fde104820b0cd13fd603b84a508393fce25384749fe301dc34c868108493fbe25780e69fdb12847f5c1c30a653fa608381f780e202220f8c1f7019e07c27f3c07108a202327f2c67f0d393f8e2a584a109953f86038810901193f7e038844f01193f7608683c105c13f6e33f86850bb13f6605184a508dd15362a686b48a93152435a4fd581460f647ea4fd780e2042c226808a9fab12742374fd38d5a0e8c41388290f053f461b786b49f9f0db435a4fcd8a361a8c231860b1f97141c7e4c6ad0f8a3f1e41988249f8b1a8c30584630bdd3f0e335868f0aee3f0640a87dd90521f727dfc6a30a36118c2864fbd897e13040734fbb825e05f2348c66b0cee1a427dcc4d509ae00e27dbc6a505da0dcc1a34fb5841a0b041294fb38a321a8c2688506887b13bc25a843c9f63183c28f84889f5f08e412e468d8cd61a3221ec40f0879) (ReplayFast.packedGroup 6 0x127c20f43ab87560edc35a51d79fd206fc00f8152a3ab06fc0a951d38a6a132a8e8c1fb212241a411e51cf82220b828d4c10d23514736220841ea39716242f151c9806604fa8e3c3bb0d6947161838156a38700f421b84870102470687080a8a37f042485650b1a162007c0fb51bd8abe16328ddc1cb057a0ebc18b839ca373146436b51b7868a0dfa895c073225546d607081eca367044426351b1857a433a8d7c2b1213546b6280816ca357152c0f951a9876a0b828d3c1cf073946961a281b902d1468e1d782bd05c1468615e81cf2245464e0e79192a33f1594300519d8a7a12f28cdc3d10825466630a829ea32f1bcc3965195895610928c9c2cb1fdd46462558422a31f157c300518da152075a8c5c3d7231312ac8035107807a03ac883518785ce0d1a8c2d0b520760d1a8c1c48701514606183839c9fcf042c7f3517f831604e28bec407006e08b28bdc49f200d45e629e81d6a2ef110480351758b5a109200cc147200600628b9c10103d945c608084c6a2df0a5414986b487670ecc35a516d87ae401a8b5c037080d45a63d287070dca1e840418009082504de3ff8136a2cf1c44384506f8f4a41ba899d13303ad1c860a3872102d545961eb8424a2c7080483b874d047a09a41838343073945862cb8424a2bf41a482e515d830a04e28adc03f0e15456611e8307066d455e1e884148a9b15340fa5155893e109214dc61505310a5e14d86b3052d454e30687d8a28f0754899d0fb0e5d449e18b91258396055a889c3d7080d443630a829ca20f029c8668264a2031bd487dc70d02710f76356878b07490f6e1ee83db0cd143e603f906b20f143d63618fe4a1c7041c856c05303ed429641587d70a7d425e3d7882aa12b047c0a9433180b2067c8a34329865219841985083a12e105236dc0950db5417e036905e848301b4120500180ee400236cc4970db11b4603786d0a0db06cc84142638132098a80bc0f72219402604d90f89f63026c889483380de42b2418c09521c520be02f9016905b06cc899482980ee449a413c0772249208e0d990fa904306cc836481989264402408c095220d202615690948fff1a9485247fd88764022041c069010501fe034807e810b01a4042408180d20202043c069010d17be35085ee8be31a842f845ed8d4217b22f5c6a10bd5143e351850e8a171a8c28545078d46141a2bcc66d0af105a604b8168847b01b411e40ab812a02aa056c0950159099604c826482d7025c0b5416d812e05b220bc06f082d10560378414814f025405344678136119a209c06f0825106e037841a883301bc20c424380da090a11fc06d047d0536035814c828f01ac0a3414980d605220a5c06b02950516035814488cb026c23240a9812a02a23fdc4b91f610c0e3378302860319bc18043058cde0c1217fc66f05fd09a604c826888d3026c234468f8cd61a3a1a3c6a5068d1436351850c8a131a8c284434d8d4a0d321a5c6a506950d2635283488d2719ac34942678132099a2bdc66d0af515d633685748aef19b42bb408980e602223f5c8190fd51d1e40c87468fbf20643ef47d99052209a3d5c8290f551b5640886d48f7f20443df470d90221c323d2c82121e91e3641087a48f171e343c547758f1a1dd23b2c78d0ec91d2e3c6874a8faf1f643eb47cd8fb21f323d7c7d90f5d1e8e3ec87a28feb20243fa47ed90121fb23d6c8090f591f8640487e08cb720cc32d47ef90661fba3f3c8330fcd1dfe3bf87fe8f871dfc3e147b78efe1eda3e8c7d10ff91f063fd87c08e631fec39846d390461b4a3c8c8230f211ce641187388d5b20c4356482b905e1ab2413c8270d59203641686ac8daf20ac356465b901a196a00cc6d700311b5636a80188da71b4c00c50e581e601a48725151868a06e4157837ca0bb01b482e5079823601ac83c514b8362452a88ac49f2229431e03a90c6a16b19bc85a50dd8d4643728a7c681209d407602f901c9fc7043c7f1446f814611ba125c075049511c6051847084a701d4129424f80ea093a126c0750499094603a825084f3028413c441f80ee107a0acc07302b10246038809082a701cc0a9408d80e202327ddc09f1f7505f604f817c82f7027c0bd4181813e0602210c0770841108e03b84229feb0f7c7fa4fe180aa3f82847c10b211d3ed603a8fb4a29b1b1435a470b8dce208c3858138a1cb439403f474180e61d028a5c0970232061c0b451498ad600e284fc0f5213d451e08080b3813a02ca8a2c1bf02af01cc0ab415180e606fc0a85143855203e41d082daa0a701cc0df9052a1bf06e4036830921bd3fb62a58feca283014407f81f6a27f162420350f1a1e20e0a89ec059027d109603b8424a1a70d9c1af4723a1a61c8a89dc10f098d1df63e8877c8e7f1cfc4088778a27306ec3a1513780aa407a38ec8210e3944d604a80ef008e029a899c117028944c608182e0a25f027c0e49122a25b087c7e1512b837e039a3a7c74f04d11c0e03880550119141628285031f8d032638180c8a25301547f4512788920232892c111093e039a891c1112243128407346db8db602aa829c151003e414a88fc2bf05c11c3e3fd870ea23b04140d6511b8132429a88cc7970dc91b66034809b0db243fa88bc80b0f1a1e2c1d3511580ea11142da8422a1ab43540ed511387aa43e2120c24101914176156905ca223)) (q (ReplayFast.packedGroup 6 0x12ec2078f7c8d3719fc34d52d9803a00bc2b8822ca5af40bc17f52d5a5ae244443e88930a3a4b52834d06901054b5e28c92d5a56e2432276c7b909d93f963ff86cd1fc94b4e2e9858ca5a312dc31c4fc78aa619b47e352cf805e092a966c2fd0cd1431633586a521894b2e40a875f0ed94b2618092c78eca207c34652c58c0a1ad2961c6190d814b061b59232a57f0274050829d052e185c94e52bd8aee4aee3f08762a5730b9418052b3813a027c0d5487d86da027404f887ca55f0b9485052a99bf206246b2446188be118483847618ec242d2719c6771c6319ac86247ff8ffe0cf243ec1e903511ffe36587ff06da1ad400e802f2566185c11648518aaa15da41fc4630a0d1ffe06b802f04964abc95c883f10a24adc016801d027e213442c884710e2058c43487ff108e032c00e81f7005e027c7198cd10472095c43e8e311c7a174411647ff819600740fb86cb01b200c404f92bb0ffe3a0c95484e9076239fc2128ff10b5a40da3ffc30904ae1ffa95dc09d013e339c6558309031a33ac1d88ce4a57320fc95b802d003a04fc06b802f04964abc42892b910b137966f18d5f0312379295cc2ed013e2134438830102c61d746f18ded21460c241a452b78146027c8ee52b5813a027c0d452b386da0274050809f052e0f040d452b18c2e403a957c0d5005a0562956c03d00fd4aae2d28668a553027404f8e691bda06346c352a7901a1b7c31c4807900e2032952c80d0fc215d2951c29d01ae032c170529d803a00bc1164e6b913e17b26fec30d0dc21a3a4a9c0a30142181c307860d12b2463c4a94d9f8d4a1f624c9c60d0c0e264a6c6cd8d253a37f40c58d9e9b1b363473552a18c1e20aa6f7c7651bdd1b86370881ea53f0b9c7fc50e1807a020487088109b2b06340c38d949bdf207c3474d8d9bde06346c6529d830e06246b74da9831636a294dc2c1041a093294cd06b02894a5e15d9292842b084c10a8668a52b02641528704a5270814126529186de02ca888c0cf099111a624b83d508364444234528f822213228e6c3d723994a3624c83d50b36106a945c1c706ae05ea944c10d250f07040735285821a4a0e0e180e6a50312b4211527f893e131a93ec1c1057a0ed41ce527b8c1a490a93ccfc10d1d49de23e84771ae149d690985eca4e718ec938c6df10352ec62a9855917613d767ae8412a4df11bc301526d8f861bba935c3370d3949a608781011aed499e01e847d015136c615282a71b61433605390cd21b549960db811b02d1498e3eb882a898b152c2625261809a04e292fc0a10586039a92ec1170236358292dc12d0ed51e6e035879aa207440c86d52598402436a92bc0630b1208b292ac0630071494e3448668a4a30a940fe8264a49f0394069824d00420232926c1c5024e056291ac4a52469492e0e3835705860e72924c38505e60d6a922d245079d491e2078fa2a48b46842a752438aa615da920c7e70fb548fe36586b4a47b04840bd523b8c1a209291cc4d309bd48de08284c8a46b0f7c20f52338c2e1ad2918c7df0fe548be40686df0c8548b6172876505fd48ae304920ea453195c2ba522589a6139290fc3ff09cd48663b8902f0ed9485613990149333157c2fd499783d20f2a4c7c7d30a7d26161f584de92e712e4307848a926324c41804955827a13923fbc7f70d8a261490a895492cb158c2b0803892ab1fdc362898512e620743eb86c313322594278853f097225520c9c521032525ce3fb86c31332259433a86c5130a13c434649318c9e1a323fbc7f70f9e1dd43e587f512e6265c303920f131e185c49849738fee1f3c3ba861512631ad404b809906ce48622f7c09b0132181c2f74917a1920e92472c1e703c2039a3fbc7f7130a025c04d852712e62594268850e913f1fd440647f7a452245c912889f243e1aac3fb80970132403c472893105ce064c1a590a30e4d48a63fb9222a44f09cc2fe52258fee3f4290fc7f7243e14847e8889ea43f1fdc90f891724470d9c35a521fa43e1a9404b809911ca209417390a3069548861b286b4a43f19bc472521d84e60d6a90dd0972419486648b88e5242f0b9c1a547f7a42a18143fb921712aa483604d80952419485e302809b01321eb490b898f0c26265c35085f10c8a203290bc605241e18544cb520f8136026490447f7a42a181404d80950fee1ebc90752158a3e2552909c8170fe54846861868ca41f2554906c4b90915064e04b809503a6064a905d0dd0f92205c34652098aaa17c2903c06d0f3e4264830909b001e08fa902c09d0202039a8cbd197014d480e02e80b2a403017c11651ab821e46aa8ffc0f701d603d46e151fd882a446404151218386043c89051fb831a029a1bec2a907420df28fcc5650bf547de15483a10e0a1df41be51f581de120402480aaa3e7010c21684151ebb44640404f5b9eba3d8421c8f5a9ebb10b42198f5ca3e3376c2cd8dcca3df014405951ed857e128c31a51eb813e14ac29380e7004e05f28f4c5131f75479e053919703ad47960848fdf80ae3f7a8f1c1bb061205128c7c613231d47860e58152a29315b48a451df8a0214ca2dec0350246049421285b78b6e16f433451dd89a6145a8edc291077d0f8e1f183e10cd141ce04c82af20e51d3e04c82af068a1d3a834d069047d476615e83af239d0f1e2cb8420877f0f1c1df86b4876f) (q (ReplayFast.packedGroup 6 0x37c066807726d522c64589368a6d7132c7d05369918e259c03b8fa4916310cc25d842701be03342658faa8fab12ec21380df019a1f542658e2c8b9b1d7c18245c98b9a19742e447d58976109c06f80cd00ee1f542658e228fab12ec213842d08664cac71087d5118e178a3eac0751c22231c2c48e0904ae230c45886930a3e1f529b3c4331f013de67be842d1ef14d962c4932c9cdf4d94737818b1b454d960c681871b214d8e34985550c124b829b0c71102894d4e12b884292cf13d42778966a69b01d403b80711a2a0ad41598d4f0d7e34f29a5c3d508c94d1e40a93458ebe0bfa965c21f216933969658692998332b46608ca9031232fa656d345195a062c6725345831a061c655533d8b0a101a880d1010151409e00b800723f9387e33f9026998f0da499e4c95808602041fb87910dcd253e03b894f086210dc70f494f80ee01c46648429198d23e6919822c918f231c36588f9124b19fc34c48f9a68e217c4639045124a175c2ea933b269d231e46388f1866e43d2463c8c7268e249464a8683129e4d4c06e80cd003600a442f885b0bae0b84116934f05ae4d12463d347124a0374066807500e2006c0148d1b21ea19fc3618699118e217c2eb82e11a5a08b468682551085231e421904500ea01c468d807319c2006c01488f1045a343412a8d2d075e34fc18488c7043e23e29a3cc95192312ec4394925992a24944a7c8bb097222c2492c925208a3254258807700e2253c340934708b24cec9a6494fa08a1b2c34c934726964d32492cc950962036c066807700ea01c400d802903ea4d1c4258459129e087c2eb822d124a3a9429e8872929f12c403b807108b2175c4bf84b9129d249610f80cd01ba0b84258807700e2114c1f58925192221cc29b8ffc924b01dc039807104b2334c4928d06a6bf0b5c1d3535d89d239028f9c3d123e5249627489249e1f3b6412d8f0ea6b301dc03a8071085e10ec68a535789a614ca9aac21f269123c62e885d711e14d4612a82571a594d2693d9327a5760bfa7d6c3d107e93e4603b80731cc23e84184859b1f221afc7d64c9581b64c9c06681f50cfe1b0c34c80dd10b6210c9a49351268e175c2ea82e110f221ec16b866d0c1a190c40187dd24f6095c43980751d5a325429c87d8a6a3210c42d82d726a14d26421807126aa35546ac807500e2346c06e801b0052473c9a48d2d045a0954686535590860374066935504ae09649ab935926b70b847b4535981ba006c01491cf269208b4776535781ba03341708f6ca6ab01d479c934f26923cf29a9c6c30d314d4606f80dd019a01c417084c91a554c9e33f80750d961a64993934d1e724d3c9a4c0df019a4d229a7c84b108601d400d8029045a21e410f8edea69b01dc03a8073003600a49a385d7045a219c421884b10f2087c72084e91db14c9e365867f0d3243d419a9327268e4d2e2ea933aa68f21cc42f84ef10cd4c9e36580df019a01c400d8029268e3554421867f264e1a6469682551a1a08b49a4c5d709954d1e87a9347066a1b2c00d8029108619fc12b86991dfe08b42e8933aa68f1b2c06f80db0a6619fc34c84d309be112c995534584ae3bb29a1c8f5130608e445d533b90864cec427492585ae24929a0c2430e2e053299fc39f267134be12a8d2ea67b05dc0d3533b847221ea99cc0dd019a0b8299bc38706ca0f3299ac07500e60e4c1798332a6670c244274ee790f6217c2078866927f096412b8ee691e323c411c893ea6630964421532f80ee01d42ae85caa65b006c014822ca657037c06684caa65301d4039838906514c9e06f928ea64b07dc010824aa6471bac3ce843108260024040437d836a0df2990c2a720bd4c7e368823ea08706dc0dc9042a63b198c3338216a63709e4179931986ce0d7298bc1c502a54c561e8842b08254c4e15a823ea5d701449755311804600ac0188037261f3ee4271530d88ca0fd4985c7930f513ffe7ff841ea61312b420f53078aca180a982c5b525254c0e07180d303e94c0631585650b894bfe1ec846ea5fb04640c5816aa5f71a1c36050cd8a261daa0b4c34525f605a4002801321994bee392907d0eaa1bdc1318007014d4be61b486b4a19b0a9486652f7836e046c0a652f587620ef41ad52f387ce19a2978c5151fb14bbe1568242a5db018422c8406a5d703fc04652e986de06a40d681210ed54b9e25485f507ce11c2972c7f50f9549261b29248a5c701d4126802f01cd4b8640a87dd0ae9311e2aa8559188d4b5630892d4a2ab1b34806445788ae455422d52df80a6023a96ec4e109ce135420352db8d06177434c52d98aaa15d296ac3f10ae90c0e96a87e10aee192c32b868f20960c0a96ac76310360c0c969c64f0d1d42de35986af216d4b060e0925ea4530a0c8c7519f8aba4b4a84bc7af0fc53f9681787df24520c026d5c51f212e1fea490c61b0ab217aa48cc3fb080600e248ac0a30142467a488c6cb25811d86337876091db344478e842d1e3d23267848f210bd23ca234dc7df100918f61b587ff0146027405088c90d360a5c14f82cf0c0a185430b88ab120a247448a8555043e15dc7788dab1dc61f7423e85e9100618f234dc8ed25aa028c05092d9122a463c48e86a10c0e1a6c7198920921304cc181469b8ffe4b6448a80d9019600c43658fe51222242434d85d70ba223fc26590071232) (ReplayFast.packedGroup 6 0x1c42058d5b1aa936fe038840b1aaa01d468d83091a7e356e35f8dbf1ab634b26dfc6f90475356e03886371ab5368e03a80711a3603741538cd99fba34b2416c3a70a8e1f5c3c444c58cbe199c199423b80e201cc11d8cd90332259c69c423b847603cc07a80eb033210c421384c51ea236fc7138ebc898b109c06f80cd098e01dc0cc8431047603ac6e380f31f22037406691db05c108ee0cc843100ee01d411d8e1d1ef23c8c7c4909126ca3bca11dd3730476102e2138da2847738742a28073106a1b9438886e7033210c401f807500ce3b1472a8f23105a06cc08b814708161034369823b0f490fb686486928333066403b84c507da109c9ba8da38a964caa262c3ed0332109c06f80cd00ee1be46d18f61087613147af4da39b460fb42a28e070331383e066801b22ba02ca703c42701be033403b8e07098a37a2703c03f084e01dc9b48e0f04b2427c373873926ca381c0fd802b0036089c2b884069c4f037c8b84da38a8a353e09984e69a7b3e6c21b8fa29923185c20346f987824ce20d1c1a30d690fb60cc854500ee32447618d3d1d7e0fb4148938087db01dc01f8da301d60fb437c86f5014d1be61f6807700e638fc08b803f21f50fb603b8da301d601cc71f811700ea3ac401f80db004e0614737817b06861be476481bb0566442c12b8ea904f60fb237cc02701b605ec1a1807725160fb675c807500ee3ac410082ad01d6025421380670056006c86d87510eaa1ba436a86f92122204475483ed1da244fc7654d3d8332324403b807526623ac2648c19900ee01cc70e8c911a9e34f40d98e5d0876397a69ec1990a8a01dc03a80731c4e3cc472e8f5f1a7a427a713c1990a8a03cc01f807700ea01cc25d81d70e5e1ba43868f41213e389c7254f4180ee01cc7288e27822e04e26a7c545033232446a7843b1e82045c99f8e269e8301dc0398e5e9c4f03cc01f81b3228d353e6488e1d0332151403b807500e63df47988e5d022e4ce41cf83af1c4e435a69ec11722b5324670e81990a8a03cc06d807700ea01cc0138185031a061c6488f311cba373c74d81b302f60d0c69e828d04fe3be47a5909103f60ab48814d3d804e036c0bd834300e601dc72e80751e623d7c69e909f04b2442c3728f8f0e9a4a2c92c8f4a992315140c281990876063403b8c911ba134f603b8027054e0acc1568f5725163d02690c2571dd13246066801b016506660cc8866850f0634143429381320804369428781da02a20ccc54500e201dc69a8133084e324470e8d491a961ff427984351a824e442a792dd033234f41438ced208e3dda143c07100ee01cc66e811700ea34548f1871320ca4274159835119660a4c1438d071a4207ec1314351808a45fa0ccc351077a01c403b807319ba045c06e80db00ce0664676809706ce0e74183934d0d7e353c9c984950346421c0788cb2a727036c06681ec8333036c013819886a301c403b807319ba036c01381bb036e34f4676819983320d440bd52dd8266006c35a858525b94e4634b8886a71f197c270538d8cc61392648c07100ee109c9958c911a91347e15382ad1a3d4e2e9b48cdea7130c24410518da31a01fa9c3c55d0b194e1640d8692a7071e2c1d15381a672471e1e191c6a6ff065c059537d875e4ce27bbc0db004e1dac1b4817c9a6734cc69a84391eed34ce219842b1a654dee33a868ca0971a3c8258300a6f303d412c82a70f4a1e6c372800500fd4dce03b937326eb4dd42198f8788623e1a9bacf7f26a710ec7be5335886610c47d5494f8402417a2a2c94f0a8a4de49a9933526e94dde95d857aa6eb1b1470e8433085a10c4213802b00363eac9bb8f9ca6a7253c2a293790d8a01dc0148e1d1bd2383c9ba843908763e5c9b593531df14dd603b8de9084e00ac00d8fa1086e4dd47cc473b855a1cea8e8c25723a14de62a2894f084e01dc0388e1d26f6352c6a48d4d086a4de46a0537b80e2109c015801b26f635546ac84291a8a1b149ba537b80e2109c217842b1aae350c9bcc6c50056006c9bac54f26ea4dde99e86b4a6eb009c00d81a1027d4dce03b80711a6a34e42178d36a643095499053718366076a9b7cdef25714d6631486c0a66b009c00d836f027d4cce0bb82f306b94b1e34393349f4b4b1c3b64f919d8a10c47614ee78c9e0c02713c3091f1d383e03b80751e664d647984e079df610ec77c4de99f4610ec7d245458a8a21ca4a7cde900ee3874711807700e23324713894f00ea383c213802b0036101c2c493531c0d387621393689bd3109c7c8843300ee01d40398e131bd23b9c270865f0cc6199c2e786bf1c3a0ccc999536981be03342634f9180e201cc65e8967199d34be28a92fe9a3b1a3432d881292cf13a443348dd8f3a4264801909b001a051a2a2c535118e259c25d8545084e037c066807109963552461c5550c1215da458cd2f1a391f562f185e10aba164a2a2c8b10faa12ec213802926d210cc4618693102a20743af87d70a8a14fc28c85211f2208649b58305247223729b6c5530ae94d6e159910a9f2303cc06f80dd019a01d403984cb1cc23ce477f81b30082095c0fd807f21ca1b941cf907726b601d479c80731cc20a9c4108f91047d230e9b48433085a22c43ea84bb084e231c06f80cd00ea00a42658f391f3a4dac77f825711854dae2c49200a6d3231c4b384bb084e)))) (q (q (ReplayFast.packedGroup 6 0x2a1a9ebc51f0a422a029eac4d327a7018c02f84e4a45b19bc91653d185e61a0c33453cf82a60cca36ec6dd0d1d4f361798362a4f3182493c92d89ff73fec96c53cb8eca4f2a68ec2e51a394f2e32782fea78b103c27993c4a793484c2f553c5a78a1a329e3c7e710254f1640d87ed0b394f0e2a986731f8541261b89048a7834aec1825347a68e1a429dfc1d313c14ef6339868ea7770b9417f52f387ca4bca91fc365247d48b691686aca7730d94179838506b94ede02d80b2a7670b949d953b5859e0a629d9c21905fd4ec610f9242a75f18446ad53ad8cde48429d5c3df094a11c29d4c1bd03820d7a9d3d01506b6071c0be53a58d42155430493a39ff615da9a3c2e5268d4e86279868ca73f074c52c539d89e231529cdc0a31f72137c27083d9027600e29ccca5909ea28b29cbc1d313694e561b5923ea727048409f53918cd619b45be526386e6498a3eac7d50b29479e33a91e6a71700cc01a827901ca11d2998c0e101c64cc29c3c7c7131d4df630690c2a6eb04cc180537386e20c2a9b4c6c90d69439e873868ca413182490453658cee1a3a9a6c6850aba173a94fc6a50cde4a7a99fc4a9058a4cc299ac6850b9d4cc613c803708e94cae1969323838a049c0be5321a68e1a4a773c7d90dae20548178ee70d1d4c7e2a9860d25494c5e2e89386a62715543d743ed87da0e9a977c5cd10294b76011822ca52b00a406e8278a42f0b7c15044cd8a8e1334349503ba42e40ec85a5291881e1672944c0dd007149fe3b28300a4c7245c34852598456164a907d02f0601483630686aca3df0ae417051eb841a0b0413c50c3a1861a4a5a4c6a50d422d228f3c4f12421478e0e98872a31b03cc8c64169855205a28edc0ed23cd41ce0dc90728e9f06e43a751c381ee4c8a8d5c10701210c0e3068302a30703cc0eb45bd895a16f236cc0f70db11ebe30687aea2ff199498c4d3d896234f270ec6151c390d4608c8350a2e3011c055429380da0a4a8aec0f12305456e088927ea28f0af4944513f808a47ea881c60f241943ee07891c284c70abc1315009893240227d8c4971f6120ce1588832906300f44184f5f841e3d7a754c4911d5138fe15d8e3ea19b072441a4287808a0a1a864c2bf1fb942c609393169243181c490509f820a4a42848c1c3235540de08490b090530424414481181d62042810c36520413de63638f789333184c4cc4fc583923b12707c5a91c1d249636189249f3707248f44f918d8640da775c47308e2134c1ec84e49da3166c7684d29812e026490b4d09895e0b14073489f913e342412c8eea913f095412b8d289107122c30a889f11053e3e25c853e9efb04cc27249818cde1a944064951859e0f32473c6170c2a2642459c8170d1d227e30288b30cde026c04c889f241e17c432a86170d4220347e687ad12de4834293898091a7174434c48cd840a092a44fc6050d4219bc44f48b38c2e2544302861512ae483c2aa87f30fbe22cc3d7c21f0aed122e24586050c2e185447188e711a6483c2aa87f30fbe134c4c28da289172334302809b012a026446f88d30a363df43e587ad091618dc3d787f51f1d1ebe46f88d30a361814351866d0f5e20aa7bec8df11a6146c04b809b0a1a134446c47af91be234c28d8605013602543d787cd091a3df42454f8f91c63f1430988e69efb025c04d83eb09063e3c26f48cd919a185447348cd9efa23343fb4f7d9efa1fc440186050c3618ea7c7c4cf09a6143446f48cd9efa1fcc3ef8f8f11d21abc302861711c6234c2aa857507e2453c4664f8f8c2a239c7be87f3102e1a3c33a88d89efb1814907861711c53de61c492fa9eef0aec1284f618066007c11647018e02000c0088f5c9ebf0c4c1274f57840a093a7a8c60d0ae93d2e2af86130b1d3d0632192710d253c3e333832e882f0f4420b4ef389520b142fc86349da3409c98f4e7384024bba6d4c6070c1e183462445458a8a36a47394d3d886234f2765c10905c137a613d83608ffb37a46ab87fd1ab137a699a8de89d931a6c31d4ec5825e4332761c1fb056608f275fc0ff23dd3af60e4923c9d7319a41ed8eb18ad200e2754c3d308ee119272ac5ad2611348678782591a4138fe2d782509c4f028c03983270646414433483e70071387613982989c1f197433190511c0f0aec1264dc7812e046c0db90709b7f07bc8aa81ec9b4718442ba4d5b8ce6154c970868e9a7f18447e141998b364c4a033c0670332109c69f843300e610c49b48e609a7f01cc038842719c210bc9c54cd983f64c82439d2630a8d20d628a817c8df306cc07c879a881b436c3aa929484770c1c9254067881a066403384310866387411d86c50a9e20d437c8f68906b01d49988f388a8b06340c38d96881b151409980df01b6102e823853280cf019c4b3819880cf0664033840d10cd019e0388545081620d468080751a3608ec2138cd9061234fc03380711aaa12ec4398d2d8d8a153a033c1b300ea01c468d80df019a019c8ec8d2d054e03e406487310996037406d80cd00e214d40eb8185030e47ac6794cd9906a06cc0388117084e019c66c908701f64da46aa4cd980ea01c468d82a7056634b49be8d3e881708ec0cc854500e2102c6aa84931b4636fc66c8dc70376356c69f4dc7822e01c40338145210e1c4c04a800320ca383c65c4cd980e2037407e8cd89ab7) (ReplayFast.packedGroup 6 0x485e0579216a877015c0474b6f813e028c28b41318cbe1984098458da8762dba2b0c56107fa16320b4c0ef02d14a2606b9288aa2b1c7c37345bf8b7e19a2a89c36d03d206b2a88c6890b953496a168d24aa1f147c8f34d259a4a00e2a86c5630452163aa85c1bd0ed5542617b876aaa0f00e40b99438aa0b3c146ac82571e790c7618e8668aa072b5c2318ad4aa030ff49884bd3aa022f4c28d8bc6aa03146428f8bc4a9ff027c0508360a9fb1ac40d654f3814653caa7dc1cf06b953e615c82bf0bf953de031858ca2bb01248ae54f5838e1daa7b2cf371aa609647b254f387b200e2a78c117028d53be1618278a9db17a413254eb87ca11ba8f0c32f23c20caa7a9cd391ea6096479254e9858e0932410ced51ab23db473288211e7905be0b781a7037e04c2a1fc345137905d626d81752867515c28b4d25827605cca1f4d058d12537c334493f9a4a341449f8ed6a85f50cca1754e7865e53960958668a9bf0bd4a724d25a9be3492a72c2f7007122b603388aca9c70b2412654e19e9e3e541a28ea2a6f301b49bc54d3a9a65092a6fc25b04aa3442a6ecd3b1eaa096479354db9f7200e409d84e09a4b3c3449f8d24a9b30bf41ed470180de1c02a6bc123024a19a2a6ac2f70655534e0e181a6a9a307240d454cf868a3a32a66c2010e9d532e16b84b72989532647280e7015e4ba2a63c5cd10055316307922ea8930d04a2454bf8c1e38c2a5ec36f0abe185413985fd297a05dc35f835ea97b530c2af861504e617f430084a908de0f642c6802b1fb252ec051836f0c5e18a4a5e80af053a3b2c94786b50d8652faa61c61506de4532a60c36f281152fe22985e0a97b18bc0738397297152ee30a900ea97305c41af54b78c2a4552a5ad37705fd52ce606851b183952c62aa92d4a95f05dc28b4ef794ae146c52045c58bc61712778c54f0a562392771cee31dee17a477854ad8aaa17aa948c61b25215196a328824a09f1a04364904ea9570da41cb817106b9507e1ca941f06b552a62788a46a3cf19ac8f353278c124c9aa53c51b18853efe350851b1f7d4ffe9ff85769d63159c75854a582ee0d72a09c3eb2825528e09994a0a70b4e142bb44ed89da204aa50c3eb09cd482e278920aa70b1f849c2485190a21a4a206c2a50819347633b8d1ca93f098430c85ec9f8319b49be48519f8221423dcc7b910255276a32875ca9375054073549982e25252764c60905ae3b24428546d8fca1f743c58803074651b431d54979622146c5915495a8fe14caa49c3371c3d52463ef927a8f471e8c3f14873897221caa47c5550bd9523610f948c9ff71a847fd548da7764aec4285327a64e2142a45c6d7205e1f7c17f86570aed445e88b86428f0f1e1c1d154898d36190aa43c6a30d4231baa42c1070359520e2ac867b0c36520611c859ea8ff12bc7c8547d894e14ca972d2e50bd547760bb91dca8f70f8c21253a58cda4e92244c4b70911513633a944ca8f3175c492547789763d023c3c6df0f0d482e33a920aa8eb0b5c7a05473895e14caa38c12b02a951be34286c0a8db1864a35c3711f2151a69388642a8cf12742395465a0661422a31c6a30d4230eaa30c05d0355517e231850aa8bb24642c6545b862a0d6aa2cc463124120063f38800a8af129c238545583fa1b543a890da8b2315742c854538d461a8463452538aba494aa28c65305fd49d693a868ea89f0b9433b830aa89b156430d93c490bf019c42f4025813e0094a1c544ba85a0d6a9c3c519270d44e6159830901ea44e2a24c15306514e1e9c390dca88f129c23954458ab2186c2f64b398cee19d459c544393b213bc4ee544193c213c44ee52f5a5ea06b2a1fc369284a0d740e081a6a87b19ac861543b8a3e14645b0543986ba0d7c050942ca86f027c050835ea86b12bc7f5543389e213d45135431819603540fa92b4a85f28ac2798a44a85b0be417d8038a8570acc8e84f8f8a3e3e3a5c2c68d0cee19d45c24ff98cde3fe2a14c3870795509e5258463146950960d381ab020207d2a11c6a30d4231d2990c693102e4c8432986d6a843147c28c8b92a83f0b143604b9b8cea19dc5cd541d81ca14ca7dfc82520663efaa0dc4b90a3e4292a0cc3d908e1505e099853ea12701ac849541583ca0f329bac4cf0cb24dd29e7c38505e64f3aa09c4cf09bd50462e585c7095a401a9bad37509c9503e5d1851b17295036179839306b9502e130940985e60e4c1ad54078fb21e0c1d34eb980720be475c54058a42147c557540387b23fcaa00c4f1149514fe29f86490ca64b229a2cfc3102a195c9a253ff8c9e4c9a9fec6c724414fee28f85191875490e95d9242a7f3147c28c8c36988b4fe428d851918894fe6635851f18794fde19e83caa7eb1a249f6c5690cd12b269f68c6b0a3a2b229f6c5190a422b025b7cb630a362dba907c6630cbe4fb229fc66b241d12d625a853ea7e74fcc5f4851b17e54fce28c851f17cd4fc661f851b18c94fbe28c8a74953b2a6c28c8a9ca7db09242e752118cd648429f5c66506b54fa626984df208e0f649f3c061080d2b1628f8ac4a41f4eb436b864f241d4f961f58f7ca57b4af418253e385e60e3c1ad53e1a7be4ae29ecd3d90a3e148455553df8266411a9eed3dd17d2148c54e53dd8a3e148454c53db8a4629da9eccc3f0a462b0a9ebc6891d712a1e9eb8b630a46)) (q (ReplayFast.packedGroup 6 0x6240c68e35197d050667a83872afe0094ab78185031233d475e8141075254f467481891c3610cc74947578eae0b6a0a0c6cd03a2061475e957f004a109c076956f031233d425091b300c20e7c29a86b5079e43ac0a081b303b61cbc37487bf083a32446768cf319a213a42c284fb19d71a2c2f14c9180c2109c01e8c9119a210cc2c28ceb080e00dc9b54c91807a01fc7458c9104b241fc73f4141884e05041eb933d1c7938d67cd84e09bcb0c4c18d85a90cd133d636681d12afe009421384a12366549a675ccf31d1e1ccc73c4cdb880e00d409f4cd19d4610cc67a4c9199da39d4745803d0e67096c03f414199a238ec2198e38804b4554359957f0d9a07446f280610312050401283cd079e43ac3998c91089638f2648c6bd070e0e24a6c8c908e67074436691550d6600946f283cd039e06141c3923c804b14d4076956f1bca01840a0957f22aa1acc2508189030a044426383f9004a4dc43759393073e1cc40ed81b50e660ebc71b47339d2238d2012c535004a0ebc9c98ce8804b0e7c66d80251d7a406466840258686009439980db039250e266dcceb19b6049c09f47338222128488781b503b61ccc3be837f05460acc891807319a90506abf8de5030a55bc1cf853502820724090852702f924ae27484f8828306cc0a0818901da24ac0ed872f0dd21efc9b884f909d254f46764e91839a0e7c39881db036a1d041c48e909c37061470d4e37a03238da9b8c03d010124ae0768cf31c7600f40d9892b03b5379627081d101da55bc0c68189030a02941cf853509ae3e6c65f803d01021bac398937103b637940d78152ab031274a0c557f83a21b342a75571803e55c2abec2ed069155ee8459249067955e60e4817aaaef07340ab55758132025c6c45573892a126c6e75571806a101aa6cc037006a536286ac1b321aa0512ab7c1d10d9a55aaab6c1fb047d3dc678f83091ee155ae7eb854eaad30dbc30a9368aacf1b242a7517981f645e285ec55d2179559610682c10495558ea1281bf034d558608381f4aabf007c046555d894a0f7c212555b8022005c82f55599432074c4d5519d885e46729ffc3d928ad395e3098e569d2f0b241284e1b831a062470d8ebd1d2d4d169a2864b27fd4d169a2868e9a3b19bc68e43e78cc6145c1f39456aaaf129c2375555896e0fc431c869b1b45554e7dc84dea18719ac29190c2aaa3018ca795035a06a1422aa7c59b1f0143f603490fcaa9b4144127554b8142027414b55498b6a4732a8ac03f0232061c079816b2a2a0202aa3cf5f084a51ec01b831b049d551624984e92629550e083854eaa83028416080e6aa7f125c1ea8412aa7b10fc8c5553b823206c40b552c9824e4332963c3b9075a1ad27cfc3d108560fd2763c105093a02cc011846e9caf157c2fe485590aa219a663c389067921564638e570b964b1c443953b10960b9433e830701be036c06681f50676216c76381d30a664b2441d88550266331a72bc5cb258e54ec72b80751f3e21541c393431e4a0c247b9553b89e2221a72bd2c7060e01cc19e8e56aa6f03d404152c781b6037c299884f118e172c96388559096221c42a84f10cea4f7c7d2553387fe185c8cf534d8aca489a9a1c307067936ae3078daaa65f05dc90ec36906b944b624d81fb23853e7e06d80df0a65262e22e85fa930f037c06e86150c69260e962921092ff0b9c1a4495d85da0c2a276c4ed26f524f607981d5125742a4040490f885a3e7a47ac6a505ce196a45dc75f0d4a0b9c9ba865a8b97172c45d48e185da0dcc18545cb92562384033893d118e262c4ae85cb0ba625fc306821f1306261c2aa88c3225a1f9433b876511ea42d4963890e930724ac314934292bb1a14495494986ce48722e5c8c7131624ac03b80750b964cbc2b2897f12ba261a495c92b1316260c033893d11c251e44bf8553043e1ebc3f28765216a243c96393bb11e924ae4c193430c3219cc347881b0dbe4d3449582d70c76183c4a4534da686037c06e94bb0c694d0ea9b934d0d1654cc4c186730d1e206c3f693430c36261ca5d934ca6873de49a1898300ea3cfc2cf85db0ab2261c309900eaa73185c9c6d38d0b2554d6913827327d5489e30a9226aa67019c49e807500ee17242e9897f0c1a4d3499a8f790aa223d433b9532a69b01d403b9535269a4cd42b2898712fe1724033893d0baa262c4aec067127a037c066807700e2257433a84c924f20fac229553592560b5c06680dd05c2037c06d89832a6a231c2ed85e10a660ffc91c5537918e262aa9ac07700ea3dbc7b1859b1e2d54ce89688e0aa631704a7154298d8e50a2a56c6092959523e304948e804b0074012533f8bf24cfa96cc60925b138761b38e1ca2e303bc8b8515b888a456a89fc0ed227d440e28f9102aa1b185ca8653918cde4e42230c09b08c1421e0359086a08706c482151f7836a47da8b1c2ad22c5237603588dc91a71a0446951c38b36420c0cc4f5d886e010c0404823a38610c48018823002a00147ae552f80aa1e02a96c2df05ba039aa95c51b0dad159e2b39006aa53014c046552786d60f32a92c6850c661b02a34d4690d1d42ce08790b2aa471b04162941f06be04b40be552183d6546a48bc9170d1d547e1e4951d857e4a12a8dc38d0716039aa14c3652851313e303860f189d5466150829f05ba09e2a8bc27b06bd) (q (ReplayFast.packedGroup 6 0x2327dfc109012137de3058fbe90e7147c43949938d4a1a8448e496d8972151a4a6c0a30142027c1b186670a2d1a4634890311f6d15162a28df6922b181448a8992928f25b44a68519128d25b628d851f12d957161a0832cab870274050910ca5cb118c30592e50a0d570604e80a10d5e1ac414f55bf855e421a983c8cd052d4aa630a89149d2b058c74a4e67806210926fcc0a301424c1a6f5d2a91bd5366e6cd8e67031637e2aded02b03e9501e30b9154a0e31344284415f8a421a940e9940682bb05740af9070ab770bcca7f4e6f86de4ad26cec18b1b3937ce7378df2a3c714848f155b98142027c1c993ccab6f06240eb55b5a132105273ac7a11ce956ce050809f2b61434e050809f21a556c61b2835eab5f0b8414b55ad8d42182c29187d8a91b1824a4653ed8d0a4fb293fd2d924f21f94327927eab5755e428b55a98d565612a4dc36f29352a7654e85210a3a2fca54ac51f0a462a52a53c55f006a09cc17d9227231e4054254817908dd4fee9fd94a718d1569e05080a3231d496630b840524b1569613983671c3a568e14f8103016556861ac8668ab3f1a843039210ab3b14843ec559b8c1a18eaaccc1070e05565e28a8feaab2b18449a24149822e0522101c1fb04060bfa957c677255d564e32b82fea8a318342bd87e50eca51447fe549baa5a526aac8c60d2689563e1a78a5aab1b4464a9f558b84e64922831d0630ae95626153823eab071e5c3c7551f837653c2a8ec5532549539e07b8f5c9ff718247fd49178cee245a7cfc04d1f3d52063448332a7af18542b285fca76b19eca40536b9e4e39641848f74a4eb156430d9274a6c70e1ca3f8f9106ca1b1ca8f9428a30b159431485fc9d7b0dcc7db83a304c24ed22e5c4b7245d0d3e2e593d714b23af452f86c31392278410f86b5069e297446187e50eca29644e489e1043e42d41b38a0a869f3af452f86c30b961ad49eb8a591392278410f85650c5217f47c8826106e20d3c50582e723090f961f2851108e93af64f093d714b2560cac593449a1f0cac19781cb29ce054a4d7c387079121de75e85168f9319a42e790512b11172e51c85cb2a3a134c4f0887727ae29642aa8a4f148a20fc3e487df0f5e27222e5ca392b064f5c52c868509be4dac52f936308020fe41f585cb13ee19dc93c88778c2a29722e5c3eb0cda21dc2e58d0f29be536c33489af0aca148c7fd8a5ca6c74dac52f84df07d650bc9eb8a590c2a4d8c52e536b89be4dac03084e0ab0f18647bc536ba7ae137c357914f22d628e451584b70986296420383d72b0e2494270936b13924b7c4f0821f1df3342c2198ef8ab0f1abc8a78a2b096e561c270558b843e2722ac3d3d714b224949b589c92b0e3bfa8b5c02122d55626163831f0495561e10f89e0ab0b087c9a25583a7ae55fe3068a58a7af54cc9eb556f8c523de2a8ec51b09a6293aa89c6c3229d4f5e51c8a2b096e4f5c30792cf14be50bc7a054fba16a282a9ebd3d7256228729ebc2d713914cf630b858ea617041c0f752cf8d86234a91ec4b70c854806257951ca32f52242bd4f17895e129c8fc4eef839253ea770c6850c52171a687c0370066537c9eb495d84722572458cee11162343a770cee104b2095c7774ee19dc2096c78b4f0380d23c0a174c2e906013c0e035806f19b93bf67818efd092a3be2781c49309363c0a899c6b3035143ae01b802f005200841b4944aa053081490050198e66096c3ab4f558cea40a2768c117036644ca1fbc3d308ce4c2c1fb4e9380c2137a41fc4d1107d3a4630a827306be0d6c332812d219a18022abc0ef002e002439e86f30e72029c8b882270a4618342ab83ef25493a3e05082c521653a2e0c681871b0d39fe24d8ed09cf303ac0414e75836a03ec3834e6d895e18d271ec2c504f1381624f84229c033bd47aa82551e4d3686700818b030e3682700cd8f031a39b26f9cdf31ae537b66f68d669bff008c0464df79af237dc0c48e049be337c40c48dfe9be738040c48df29bf7126c71e4ded9bda06246fd4e3d87a210ac8e14e3b88560f441008e1b8936470a3acd2cf01cd1cce02087328b030104040443f83b21cc43ac414184a2093418d9050804b455421f802503a216040a04ce38062101a2c0c6cd0d66153c25091b3079a018435e8ce3006a535c2c0840699c7018409f443f804a074436681410a9e1284052813b06da378c35a91b3087e42da3dfc0d1098d10fe0e48527070e1daa0eec11b028d00961cf8535004a03b40ee872f0dd2386c0e886cd0a9e55bc213844b087e4dc429a839f03ba1cbc3df842719c635644958d4c9c73535c09f4e379fee480271ac11b02d5386e87781409bc70db40d44d2f894e34ba0a0c0ed004a05040228535073e465c0ee414183a21b340a0854e883b129c97f4141aade0294a8980250282107401e839f19a2386c71a8de3036224f2668c1b31279107670d8e37199210fc4d34141814a544c71a8427083a03b4ab78025073e14d40a081b103b21cb43798cd119223322668c0252ade0294a898cd11c3638da668c39f01da009429a956f19a2050271bcccf197a13a44d54e1b839a33d627084d702a533a610685af049933460d881d90e5a1bcc648c03d014d0506213841d19a232fa012c18503120634abf8025084e050420e8c911c6a33466fb84331be532460a0956f030a) (ReplayFast.packedGroup 6 0x32a46b6825b1ad60f041d79663acaa358ab30c0e12cbf58ec1264417882e35c28ccd199287f073c6b7519999520814b2e820d1ad2083c1b891991ac606f46b08363287d466665482052cba359402080f300fe1bb43ad9143233159766b2825b233335ec8cc8d6aacb70f84272531586324c52b2cc3072aca35a4158809901c2092c1028d650042094406781f7195241b46bd849b0b6a35cab2acd7b195203cc6b781af01c201a4b2a8307119a55941288d651ad216d42d78d731afa126cb1486e92c621602b2acd7b195203cc6b780e32caa359412d8d6b1ada46646be96571ae616d4aa3519981c6033c07085af05c218d494d836b2331595e0d782b7093607246b0925d012e421ab2acd7b195203cc0708205260a4a4c6b985970b5e35f424d91f324ae35c2b29c7331ac9593eab280991ad14fb6183824a828708346b48099040a35946af964f058e073c0fc85970d7e35f424d965327da35d40a18d7724d204446b18d6b04b641b29f6c0d3041a083c2b4803727da0f96288926f07c9594e6b28d5f03f200bc014802101ce12842538d771aea050cb28c1f71951050e1ea806f008243fc36c879902861b4ab27c20d1ad208146b2802f00520ac46be964b232559362e095d0ac970ac46be82a51ad658ecb1f415983960562b24c2a9056e35ac6be81110946443a9a0d5651ad14c56125803302a9475e086912aa363124489bc3d308cd414e16484ad0c693f7e00681449b8f35ecb258d73226e35f49a08d791b8e124c6bb84511fc5371e0838fdf1ae246c46b391371afa33a48eb93151b8e1e7c6af906120a60c1c89496491ac9592e22491aaac9307ec11e8255268335b48648d6a8833165c9a08d77058235a403580e501a258a484c8d7b0b6a35cc20c9647884e131a9a0c2bb1ad60b24aff52f7837601ac18492f72136429c855801304854bde006800f26811c5e15182bb057a359c6b782010612090c38b92f6aadb095cab6564187421e9439587050efa0c1c18c837d22a2357c1a18d61210e576c08a962c864b06cc0da8d5f064a35baa72c12929c958fe0888d772c8a03a40848ca9022235dc0868d632c82359c068963f1ae6591c126563f821a358c0848ca90366026403481111aee03a421885810dca1ba43d29629056258fab23c03701a61092b22c4910926590e6ba955d1ae5590604c81b3055a095c836935b092a58feb0d8d6eac7b57cc7da963b8b5e35eab1ccd772c6f11146bd563580e20424073563384f635a2b18c4331af158be1a1962d830a05eab15c1b505521e92b14c099055e426ab13d2690926124424a8d731aea55ce6be95732ab9589612b8d6d0632359a92ac3db24a9588e03a873300fe359401d8205008600e41ed8d70ac4306ecb0fcd6d0632357a93bc02103ed1ec693b87b11ad5587631b961b8d7e35f293bd1e524ee35c408480fb092207dc6bc801f233a1ed484c954521da357a3d8c7b1036606c46af9619a16235823d8cce900de026c24880fb0f4a1ec407d84911af2467493b9617889e50ea674c2a3054a0a9c1558d691ace33a46be56138c6e35aa8d4c10724d232a4afb825b008257e271fc247041e0834102829706ce0d6c8d4820d040a0a5c123802f00ea38fc8918d769c7f08340198d631ad209241a181f9092603ec71f8d7d0562584a71fc20d040a0a5c1248e3f1af558561d78d6cac2701bc04c90db213a1bfc0d9961182b2357ab07c4951af95836b0680212c160232b06c0d32c02582e2248d7aac0300dc80355e1a00e034c0464dc7a362359c153810700de3f7c6bc8d7107a235b48948fe90122359401d845103f609546bb849301fa55146e387990f3e358484e873920c208f418383091ade57841d8924b1ad146c689b8d7d059216bc12680211fd144de30c96011abe44dcb058d6aa26f47946b8849b23ae35e498a879f20c244dc6b291b1057658128d8cd67056a166c0fd82431ada0c241e091b11add582e083809108a257f2b00c1072c0258266bb960788a20242b00cd7d020e06fcaff8d6b1fd20074b0080e52c0b433cb01c3c11ad95806038910f2116359c73a8d68abff18dc6be55fd8c6e35da8ebd5fb23ae357aafdc4e91af157e607b8082abef10bc6bc55f5863235b2af9c3151ad940c62219030929f02644a755f19ad2492c6b055ef8132026c6b48d75093a497aaf6d08f1af557ae12a82591af635946548637211e35daaf4c0fd056a0964af3c4311cfd57960dc85151ac141a6001800f20d155ce2d68d7aa217442c6af5083a53635a281bc1af02ad39d66bd8fbf084e47946b8844908a235ccab9859b07a2420c8f28d710212026415a806d0b3620cc24d83d1060e414c6b18d6d206e35bc048842708a2105473a8d76abc7166c1e8849b083557860fe822521b64aae90c897e887f450c1d081b5087d16ae2d592aaabbf110472a4f9d86de02bc0d64d45abbe35142188f9cabbf10a42168d54abb31a84aec55dd8aa61682aedc0f303a940561b39014abb31a8c3528bd8abaf575c71484811aed575e24384771ae954c625695310b8200dc21255d5836613a40a555bf813256fa870c0eb21c1574e3d987a708cd57462568424ab9f4a6c94b829e905b148441655cd8f36237400a8412ab973bd479382571a75405680a81c706b5572610c8e1cab8f04b40bd4d47886210a46a3503180ae))))) (q (q (q (ReplayFast.packedGroup 6 0x35ccb3f84971ae959fe31a85f58bea59f635d8668acf7009c016814b01d20c8c07384a31aed406e013802d0296406cb3cc0e90646039cb3bc4a11aed406e6be901b2c8600d48ca8d732aee170c6b3859b00da049c6b080972c1206e43829061060e39cc12182411ad207ecaf5960dac1a3592b21c49b0932590a80dc6851afa049c6b081b906e2170c6b3806d012e04ac0949609022a00d401986690aca57d46b48201068a406c13485e91aea597c064907d02da14047f9565f806a123c238501b812e582408a8753213a41f437f816d093612642808d73203635d2afad31904f1170eafa965e8b7716ec2e18668ace7052c0ab564d806a5932b2fc03304955826b3982a30066092cb39965f1afa0adcb04565face60a8c019965e8b7f16e42df56758b5635eab39cd67056635bc15a961aace312bc6be566f82a6357aae9c495096235d4aeb96690bd20f4cae9566d806e4652b35c44522f5598e2ed8d7aa41f0bd490793f4aca7125424d84991aee35cc6ba80a3104d3fbe15f8fee8703358c0d9830701d2032c6b582c9029601e40898d6d062a35bcb2483a1070235ec3bc85af0dd24a4cb2950e583660454002925d2c5a4392b1dc1bb0dd201ac19196291ad21b9400687a50566359cb1d929aa10706ec03583232c7e595c37286e90f2e1c440a2800d002a58646be95311ae6124c40c96290b2e420ab2bc3231eba35c41ed8081084e10c46b98d7b0b6a1082b1fc1bb00d60c8c0018009000a01040a28d650e361c5494b87a10b2e20646b985c11afa586624a82b7213558160368d6901321b943d295b59ade54de0dd8d5f03725862149c14b02a5075637287970dce109c8ec8445089635bc6b98d7105660f4413d8d6904020a4c08a81d5057e35f424d859b0829075613d8d6923b235bc37587310dca1d340a591cf1fba0e7c6b190db04c606d41a18d612c5a0752713c2592a6d0f962cb966280cb35c46b983d1092601bc05184270646052c25396051afa595c6b1806500e20424b1a910f21160af46b38d691ade166c0da95b52c51019605184a72c0a35f46b98d710962052c65484552cd6165c2cd8d67252e0aec8878e0f1aca019494d8f77049a35a401980372c7e0f947138d5eacd7124c19191f2acaf12c46e38452ac0b35cc6b882bf2cae58146b156578296129c15f96351952124c19196570b2e47cab2bc49300de0c8c77986bf1ad235bc04c81b5055e595aab9c7a11ae2052cab98d732a8a18dc6af8d7d25ce054cabb8d6d063b0bdc095831caae718dcab95669864612c46ba95d7092212f2b33c4ad02960afcb1a801d105235eab32c45102220242b12c2552bda359286cc3d1093610ac2cb84150f421bbc0218e3b1ac643646b3854d2bd635aa86cc04307a2126c2158597082a1e8437790d91ad603d404050d98856010c71d90d91ac538ee07980808a9b371c65481110296359c71d82571ada35941e0828b851e0a2c2a64e3b8c32359c2cb8d6d1fba0ae49eb8d69101238ec2f48d712b0235d278bc2bb05c2124c253874f1aea43fc3cf87d11e2e35a415895cf8bd2189a78bc2bb094e35d487f8799213a573c3d086ef08620dac191827b2aca08341408d651e2e54640208385010635bcb1282b71abe06ec36c55cfa53609346b481f929db0ac4a76474f8b2e1d3c6b382bb1eee0b841b595cf0c2e176c19a8d6c8e9f165c249832300de052c2cd8d7d095e0afc31a86bf0bca35bc7ef908b01ce35a404f82010e9e35827efc2b300e6357c0dd830926720e7c1c087790ef61c547ef80c8acc7166cb30d29b1acd237646e8412acbb042c0485659a0c239ca86ac43b1af13b0e7ae8d70829735e40a58d671d8635dc0e78d6f039a357c18481c31ac6072492e83230a7a435406780e1073e0e841708d6aacaf426c3748f5ca2ef0f5c8bb432381ee03ec1915655a39a35eab22c081001210528cdc42923353b0e6bd8ec3195250fe22880cf01213b0e761943ea1bf09ec6b24ec39d8607346af4ec38296359c76190df03923582761c14b1ace0c2415981af01c21c643be90611d8609646b591cf073e0e02761c14b1ace0c240d7935b1d86417407a961f9aca35a4b06c27b1ad54c5610a8278a4ef15942fc85c6a35b09e423a83432359466607c80f50647358c6e38ca88297052c07093151ad9052e1918d5f233235f493b814b2cb2587a93bd2771af55826af98d6ea4ef49dc8cc8d7d1abe5824070960d264b16d4126414b9abe0c8c0d780e11952587c0798d79264a052c80186eb010e01fc21980411af635cc9828d64a3335984067802103ee4662b0fc1c31ac54c96654832301c235e42748d730392070ca988d611ac635ec6be80f3260a596487c80411ac949de06780e126490c8e06780e106464c94b0f964524ee0c8ab22c0e10496008406781f7064549de93b8d7b0b5e16d46be96099ae6033c1838dc71ac6582407d9657287d49de06780e124ee0932191c1af01c232a41919293253609446b2965d1ad20c1c12d96251afa02641588d6b1abe35b4b328315239e59546bb8d632c8a03dc0de925d210d0c8e6bd8ca900d206bc07085970b5e16d42d98d7d1ae6126cb318d5f039607140df8d6f1ac2358c15b809701e647cc37f8d71213a0c8c125956503f2098c6b4432381b6035412496250646053c92a8d64acc7073c0e19662accb) (ReplayFast.packedGroup 6 0x92a098c01702b604c40198d7b0dfa0c8c8cc8d771ad6431c15d9665239e0bdc1968ca9078203cc6b146fd8b2e35bc6bd85af1afa16a437e8de98b6e35cc24d894f8b6e35cc00b8d5f012e06dc08a96092bf6429a37ec5b71ae635f424d80171abe06dc04b806b2c12045401a8033060e406c6b591990496559437f870501ca35a438f87d1068a05b4280926f08ea573c6ba45b7a35a32a473a85970b6e0c1c00b8d5f2c1200d4013802d238a359c1848d6f1ada1bf405b81b3036e358c6b084ab0762492c8a38d691ad6080412c823f20ee1b947f346fd802e357c2db91c51ace35b41848d6f235a32a47618e750b2e0c1cb048035003e009c016814b23ae1bf46b583af073a1a14a16894f04ae35ec6b285a70cd204bc1b38de8929f00b400b8d5f0b6e0c246b796091cea165c76191ad1952475c183814b1ada1bf46b583af104e35dc191894f1ad2492c6b0809720be07ec86f46fda35a32a47618e750b2e582401a919904b24fb42569007084e41a437e53ed9af635f401a86372cd635da8ebc2bd058635ac6b4919904b2253a8e2ce750b6a35ea8d6d60b006a007caf04ec38b6e005c6af91ad1aee12546be8ec31ace46ee18495f4a35b00d424791ba9c4f005c6af8027005a052c7134e75806a4652713d1a1022235bc88783091acd16de2558035200e16dc80186eb235a32a47138d671cea35acb1b8d7723323d746b89161aa9235ea761c4952c9a35f273ac033029639d415d91609c4f46b465485b720061bac38c9061084e58247138ec31ad602ec73a51ad8b6e1c6c3db84271b8e111c2218d631aee35c46bc853d2cd255cc6b58e752cce583a761cd7b088a11047618d769c4f09647138007047916de00b8d5f235a03140db8d61025a04bcb1c8e751ad600d421285b72bfd46b600b8d5f022a051273ac0171abe01acb048035235a0aec15e82b91ace35bc6b481bb013239d484d83231aee46eeb1b9006a35b005c6af9609022a00d4013802d0296039cb1a80e9021a32a46b181b3028a421c801809700061bac6b08081025a04bc21390011af54586b298d7d0b82093280dc2bb00664fb273ad0ab22c239ca392d0a70a9b0c1c12742418e4a1d54b414017806a09046be854d2d02005c1208d7d0592359c73a82c51ad2007c06882bf1ad6406c82e83072ce5406e12c96509ceb005c1208d7d0592359c03681271ac20b2c6b782c51ad20d1410082bf1ad6466480d80e5012e582408a80350e7a42ac84e871f213609a40b684970bca46b22a6c2411afa04ac09496748483406c00b81271ac2025c09581292c1209046b582b9057635a46b391bb238a39d46548d7b0a9a16c46b9454d9ace01b424d86ff064603cc6bb8d630a9a35e28e2c017048235ac15d8d67024e358415e8d6f057235a41a2812906c647146b9859b141d471600b80e5006a10928ddc1271ac2005c1208d6b057a35bc15c8d69068a0aec6b3820120360394b048115006a427438f826902da17942f491ad8a0211d46ba42418482359c6b683192ce50906af5824099b346642cd8cd91aca18dcaf68d769fcf021c2139006848300d41208495093635dc6b9966b1af509068cc801f048232a431b8d7b1fce35da120d01b024e358404b9609002e039401a814b235a35cc2cd91c5048146b621290070b2e109c37e501b802e039406881271ac204ac0949609006a009c01680b7036206e46b18d6f2326371c8a382c71afa32a46b58d6704b259fc6b985c3ac6239fa00bc02d004e052c00b80e70b86358c93496771afa475cb0945c3a03635ccb428d752cee35f42e18035235a1254b21965f1aee1594b358ee0a35b049c6b081b12d0e5a146ba96771afa46ec01680270296005c07380e90b86359c03680972c12045401a803301921c1483e87d1129e189c6b485e523595a1e80d8d732d0a44966ba85972ab9406eb3b8d7d237600b4013814b002e039c074901b1ade170c6b381271ac258242cd849b22495a16b3b8d7d237600b4013814b002e039c074901b1ade170c6b381271ac2582424c96851ae6166c892d6871ac606c4892568781d2371c93495f71cfe32a2b42c017025604a401a967f884a1a1433485a71af5449604b8241060e44928ddc02d004e052c00b80e701d2406c6b785c31ace01b40938d61012e04ac0949609006a35ec8dd8d732002109c2208445089235c46bb8ca9008609646b591471ac606c471d86e50f4a1afcb0751bb805a009c0a5801701ce03a480d8d6f0b86359c03681271ac2025cb048115006a59dc6be859b2bd6126c6b59635228e04446548d631aee06c46b680c90e0a1b648dd907d0fa235d41a1816d0a02189c2f28474acef406cafac6bf1add005e00b83232ced53368ec8d6c802f406c6b780171ada0c5c81b4017891e034c80d8d6f0b86359c03681271ac2025cb04801f0e0a426c8309099095e35f4afa84a5093a35cc6bb859b299a005c0cc95eb1ad6585417054cd891e034c20a8819299957d60938d61012e582424785c31ace01b42578d7d21364264069801f1aea12ac2508d731aee166c1ea90ff082a533665484270119406e80d84af203604ac0949675006a406cb3d81271ac2025cb0481b90b86359c0368129025659fc382875506e200cca6695f51ad25a0e1008262a99b01b42f286bb0cd217dca668d68ad0357446b9567faba2)) (q (ReplayFast.packedGroup 6 0x157c2c9429380820aac8cc8e7f0106359c37280750e9a0a4a1c0cd69036a58a2149c14b0556494473f8d692a82359a0eac4331cfe5982033c293021632a40ea8d6b1af6128c6b680670702359c12c8d6323320f9404386ed0eb6450cafa43e587ca35e21c0c0d10b5e094418c83811abd0a4e2518d7b02960a4c6bc8d7b1ada07546b584172c0e32a4153806d00ce358c8cc84a302960f9404386eb0dda1cc43ad8419089635c40218469228635bc42180e70a9a027c0d88d608a9b128c0a580e72bde04c484044698596450c6b74419a332128c0a584cb115e22b429a80e7059635bc05dc1b50175105e251814b02a2359c12c96251951019e251814b1b8e043c654806704b20a4e6b38151859216bc97140679af2043c8cc84a300ce105c6b486e50e9a05446b382c90525105e6e38ca90946021c1f2c439086635c46b985ad2399054600b814b20ee1cec82e8597060e05446af83091ade0b2c1d886350bca458a033cdc71952043c251814b01420b14747912b00ee019c6af8d731af213a404391192a7e35d477985f90b2e560420b4293829601d42d79541252618d46b48d650bca4942134c3d72bbd07566bd84a3022209a426385af1ace59946548597084e112c6b880431ada43248ec8d631ade03cc71d82b30dca075483b956d1ac909a615f91ed2976473a129d6031ac5090600b829282db0aec37e414d8c2a0a82097c3d509321e5c20a859b1ace165c037878d0e9a026c00b814b025e35a47d885e90a0205346b582bb049a07e41348343068a1dac6b0414d802e052c8cc87a5037659ba097c3d509321e5c1f2841481770e840ed402d9ac632a4016812f1ad6189c05d80c700ea359c6b6830923a235941479380805b04c40a5802d057e448a098c017005e007401880a31aea35ec24b8d730b5a11147ff412f80ea04bc6b3402d9ac632a46b5802d091e052c073812f1ace1afc1c08d6f074232a401680bb018e233480c8d64825f4e24afa402d85920b2c6b393891add005e01a85b71ae604c46b0812d025e005c247849b092e35f46ba85150bea11d200bc1311ac2005c6af9609022a009c016814b0b5205340b68d7d048212bc07382531aee49a48978d630df235aa129c25308d2358a129c5b71ae657dc0b68d7d0832371c65480171abe582403585a9029a094c12087d122d110660b68d7d0832359c013802d08d2358c6e39201195209646b54469829a05b46be824104a616a400b8d5f2c1204540d9879a82db053412985a9026235842db8d73002e357c00f802702da35ac8978d7708d2358c411901f195111a60a6816d1ad616a400b8d5f0832359c12996090b6e35cc2cd854c82db16dc6b984191ace166c0a682530b52005c6af9609004e00b4af5816d0366358c6e39121195257a46bb414d8b5210646b385b71ae6005c6af960908d205343928d7d0b364bdc6b782bd058635ac6b495eb0c6e1cec6bb87450f424a34af18d751faa35c20a6c0e50b5210646b385b71ae6005c6af8115016e0c8c8cc8d771ad6389c15f82b9029a35f46b487190b365962392c5a90832359c00b8d5f2c12045416582c51ade35a40dd8309223511a62d484191ace04c46b080171abe582408a85151aea026c39284691afa0b2c6b781bb221111a639281311ac214546ba85010b5210646b385b71ae6005c6af96090b364bdc2348d6f0bd20b0c6b4472581ca16a400b8d5f022a02dc19191991aee35ac71382bf057205346be8d690e261e9c4a745a98b6e35cc00b95fb1abd10662db8d73002e357cafd8725002e357c2d482bb1ad646641638d6f037610624a7c1311ac216dc6b985010a2a3ec46ba4725802e357c2db8d732bf616a415d8d6b2332005c6af82c71ade06ec1608d690132582408a80330e491f460dd95f48b5304c46b0812f006a007c013802d0066092c1268d050b5235ea38bc4a72b2d189ea668d6e8a9b4bdc6b78d6d075e433a120c1311ac200d40198099013635a46ba84a90bf209e40bc847482db481caad841a826305b42a68d7d0262359c00b8d5f036e025c2db8d732c120454013802d02960afcb3d824101ce04446bb84932376421a120c54d2ce105b600b8d5f0262359c0b68309048105b66b5816d048335bc2a6961a82db05b48cc81311ace253c2db8d73002e357c013802d0296123c24980e71aee042c9348ca92712358a0b6d1990a9a35f40988d67002e357c0db85b71ae6045401a80e505960b146b78d6906120d14120894f02da125c2808d750c5e11d22a6c1311ace005c6af81b7012e16dc6b996090b36126c2a686271ad6466466c8de919520c248eb8d6e8c4f15342db8d730262359c2cd80171abe0ae46b495fb0e2d153612985b71ae6126c0988d67002e357c0db809700d6582438290610a9a35acaf58cd9033232a400390808a9b005c6af81311ace37a46b683091ade16dc6b9849b036e582404b806b0e0e1e8438287d10dfe1c7c2a6859b022a00d40a583af073a0d0c313816d0bca14047658ca905c2473c0698d7708ea43fc6ba454d8b6e35cc24d80171abe06dc04b9609022a0c1c8438253804e00b40a59678826300cc09882532332381c6b542538262094c019854d129d094e2db8d73002e357c013802d0066052c247849b092635f46bb82c92166448c12980e702160e046544131806604c416386fdabe6) (q (ReplayFast.packedGroup 6 0x4a4c83f88cd06320aac2cb8d6f1abe06ec84d90992c621052018c1511aee01d40a5849f01ce00c46bd85b5088a0eda129c1511aee01d401d80651952052c250954101ce35a40338d7d0bd2094c21382931aca4a4c6fc88c084a701946549631115d05466bd803b02a206662d795fe82a300ec167814b2c2659c4971403b9ad635ec01d81511ace0aec2da832482a305446bb8d6b007601dc0a58253033212542488d7d1aea0afc05180e68333098c12981991ad20ab404c8065195235b40a88d77064635ac01d807707ee01a40a5909b215639cc18382b51afa0afc88f80e70ffe0ebcad942b59ad60fdc0cc8d69055a05446bb832300ca32a403482630132426c8558e73060e094c01d8077002e052c15a8d750146039c15e859b1add0ad66b583f7033235a415681511aee0c8c0328ca900d2098c04c87070efe573a131cd6d1ad6468cada42539ad612ac01d419980ca32a40cc82572c1906666b5803b00ee052c0cc84ab211506660a88d771ad600ec03b83f71af6052c6b4873b2156094c0cc84ab01cd06666b480a3117a06646ba42539ad202641918065195201a415f82bd1afa35bcada96188333169c2d686031afa17a446041519ad635ec8ad803b87ee35ec6b9803b02a2019c6be8199098e112c6b883d100ca32a42258d710086109c24d84150f421bbc12941998dfa35ec0a8803b1ae60194654828b1ae210b46b98d7b007605441458d7107a2019c6be849b07ee01946548069082a066484c94cd04c60b846b78d63057203cc1c0428b8896131a131c15100ca32a40a58257051635920ccc49b238644b410096331ac9059603296311951054601d8d7307ee052c6bb81991aea05446b480a12116443c6b3848f00e6357c0328ca902ca1b64159826282cb06cc0dd837c82a335cc1fb8065195235dc0cc8d7521fe1e7c83086d102a2359c1568e73056a1b6418390371abd054636882611ae60fdc0328ca91aee06646ba90ff0f321e9c01d8d7b029601d470782bb0eb205448878603249235f404f82b10bd23ec46b086d902ca2472368c1991aea35cc6bb86d10dfb432c6b346d187ee019465490ff0f324274100911f29da35f20cccd731aee124c0328ca9064600ec03480170296028c8878d670332123c6b482e1223e0af46be8d6f2b6a58a485588330b6f0c1c2cdc3092c21123e0a593392115066601d814b0146443c6b38d7309260c8c1fb8065195201a40cc8d7d057e039c01480731abe0ad46b485f904f20e1c7ef8d6e856b124c0328ca9064601a46b683af1ade56d41849629215639ca0ccc49300ca32a4218832307ee01a415a819904ae35946b683c1075e358c6b781b504f635a4b02962921325912131d6151add06660328ca90646579a01dcd730332123c0728065195201a400b814b0b361acc1708281051e35a46b2809903fa095c6b38d6d1fba0ebc6b181ad1ade03cc0da803b055e1c147bb90c70eaa38fc13185b68b370394392419987ee35cc0328ca90dfa35dc0cc911f095235d487f87a10dde166c0208d65051e1b42392c2e10da3471c6b64199891e35cc1fb806519521bf46bb84310646409c3688d7d0332359c78b8d7a8dfb039406f80d90296448a2cdc4312bf10df61be8d6e87ef1bf46b38d7b0e4a447c6be859b1ae60fdc8ad8d7687ef1c948f78d7b0e4a447c6be86fd1ace166c6b985970e8a48d46ba8065195235a41fb90551ae10fde2f484b10932010c21b95d707ee15c42ee4745884e35ec392911f1afa11142208d710956052c03b908b1ad235e42cb955d1aee052cae985350a7a07d46b142539c76094a392c59702960b743928d7300ee12ac73380e68e4b1bf46b382dd0e4a35dc3a78d7a8e4b165c6bd814b00ce35f42cd8d73093e209c2228031083d1bf62cb82bb252e4a6c7bb86fd1aee473c1b5829f0c2e4114b3146fd8b2e35ec37e874f1ae51bf615d83248df34144126437d876a358a032c0651af505ee1be817a80cb1be46be80651ae611a62248e550046023a032cdc71ac609046af85f51aee0c8c0328d6b19d235e424981b3085e13a423480112b991be60328d6b0bea57f2234c42f08d1189e22485b5249e108a032cfbf23ca17d46bb8dc71ac611246b987b100ca35d22fac4512cb916de0bd8d6088d306cc27488dc868b124c2149156864f18dcb3843259af659b4992403b9ada00ec6b582bb064a03cc1838075063211a46af8d77064e56fc897925c864f044415d814b091e594c88781311af900ee157826101320c94079830700ea01a400b814b059e0c9c12d8d6d1af63594b208205091e0d1401d80810b6e35c403185f48077123c03a80170076010c6b885f5a9e655246ba84971ae50d161d086e5068a1ddc1bec34306f916de213842d1ae616d48c84345802e052c37286eb0eee1cc48a895db2c5a3582193c325060e35ac8cc8017029657cc6b783a1068a0c9c6b6831906360c4c6af962321ca4a621a2cd6f1ad2027c6b093cd068a22aa193c325060e466400b834305e60df43bc877d0dd24224b1183271abd16a67bb81111aee15366b68469860e0c6418a831b0626357c8418d6e883309648cc86e9010d105e6af81bb2215075624d8d790556466421981d51ad2026420b8d672bd639fa20bcd79086641fc7ab8d6f0632357c27481bb2b990756155919903aa4a6caf58d6687cb) (ReplayFast.packedGroup 6 0xc4074817b1ad608ec1cf8757025e00c40748065195201fc01d8003047908ee0bd8d6b025e04c411d823d006209046af81b31ac649a4b0e8130807700c41208d5f0366358c93480e900ca00ec654423d82f635ac09782411abe00c407480d300ca32a403487a5213642049bc86e52156001c043823f084e103c2cb84231ae508ee1208d5f006203a40328ca90132025c05e8d691ac208ec3a1417b825e04c41208d5f006203a40328ca9021a358c0d987431ada0c1c1d781650132025caf841658482357c018810d1ac606cc0888d7701d2019465480690f4a1b9401dc03b1af104be1208d5f006203a40698065195201a412c82571ad635ec6b28111021a35dc6b181b3025e1e9484d86e521323d740b28d71001200148438239103245dc6b94165806203a40328ca921aa0202098c2411abe00c407480d300ca32a40348d6f037605ec6b581111aee05946b3830923a235ec0988d6482cb05ec6b581651ade083e0328ca920ae359402080310b5209046af81111aee06ec0748069218e55946bd820f1ad216ccb1486e92cad05ee0b28065195205ec12d8259048e35941028d6682f700c40748065195209046af8d6f037605ec9ad8d6682f705940328ca902f601046b28199840a00c4068824a82f709046af8d6f037601946548069006203a484081651ade09046af803101a20264001800f1ad205ec6b28207048e06643729077047a23346b3423d861208f2123c03101a2019465482590496359a0ccc03101d2019403f8ca882f705941208d5f1ade0194654825b02f6359c18488a682f7593c0b2c2411abe35bc0dd803101d203340328ca9002e0c1c0b28d67048e026404d800d1ad235d4106817b1ae255446b282531aee04440cc4253802e02646b4820d013635d401880cd2aa2359400683070482357c0dd80e900ca32a412981999ad60514835873282f7091c0068003060e09046af81bb006203a40328ca902f635ac0888d77086e4a64040417b848e025c6b080991ad2003418382411abe06ec01880651952005c0a5819924d2358c1d0814521ae1c640c2877d02f506666bd81992535091e18382411abe06ec01880e901a2019465480690f4a426c372872b21321c5415a8253052635ac6b8824704b635ec6b29305252635cc2cb8344856b09046af81bb006203a40328ca900d2005c0a58d7724d204446b18d6b20f20e848fb8d612c5e576a149c2411abe06ec0328ca900d200c407487a50dca034c06680cb002e12c41298d6b022635b4189831b04c635948d491611ae5098e102925484a701942a68ca882cb0c1c1208d5f1ade06ec01880e901a60194654806926b6474412c8d651af635ac0888d77026304bc3d2909b210e1b94855800500263d7404082431ae210c42cb91cd1ae504be04c9632807710ec0434031806205946bb812f1ae601dc01d82411abe06ec0db8d6f1ac2027c8c995fe806305946bb8131025e35cc01d80311ace0a9c0328ca904b246641298d71008610dc87e906901364492129c131025e35cc01d80311ace0a9c0328ca904b2466403483d704a6426c04d8d7504c6165c834828b884e3fd2131c12f1ae6026c6ba84a52ca9094e0978d7304a6401c0b28d77025e35cc01d84ad2bfd094e0328ca9007600c46b384270831091e02184372bf107560d98d6282cb04bc6b9849f098e04bcb1b8d7282a305446b9413182ca04c46bb4165807600c46b382a72332019465482590482105c6b7812f1ae601dc24a84911afa35d40519192826304bc6b981311afa12646ba8151ac6e3fd2098c03b0062359c153919900ca32a412c8241082e35bc0978d7300ee04c48c9412f825e35dc0a8806780ce35f20a8c065195200ec0188d67054e09648cc85c2825f00ec0188d67054e019465482592332052caf483270862124c6be812f1ad2028416280e700e6357c3e8883702a104be0188d6700ca32a401d95e91afa04bcafa415180d21e943728086825f00c46b382010132124c0328ca900760a9c12c919900d2005c0a59537213642ac2db823c806300ec01882c91afa57f401882c71ade0b046b482c91afa0a8c01d919900ca32a40a8842702ca35940978d7b1ada11142258d731af235c486c81d4825f109c1608d6901320b1c6b782c91afa0a8c8cc8065195235ec222844b1ae635c424d8043010643f437281b9036a04bc6b08d631aea152c38b4165813201a4020825b03fa020c37286ed0e9a1d6c92890db05b60dd430e87a482a335ec0a891151ae5054601882c11ad202641638d6f059235f4151803b233201946548069093605440b28d752b020f647ea85e51cae101caf280630e0a35943aa925082cb00c41608d69059235f42f4815101ca00ec0328ca904a6091c6b281650525094e0328ca904b63594123c20524ad05460a88031058200ec16782471eae0a5a123c065195235c4216804302a200c41648d7d09360b046b48099058e35bc151803b048e096c6b281d51ad9091e8cc80651952588487e415180620b246be849b058235a404c82c71ade0a8c072803b233201946548597048e0a2c6b8804307a210b48fe8597093646640328ca900d2005c0a5825b1aca495c6b8842d082a42640a9909b0376357a018c075007646640328ca900d2052c0a88d77211a35d404d80311ae6094c24b83d504b6019c6b28d6d1afa)))) (q (q (ReplayFast.packedGroup 6 0x24c607592ac8107109c04143a5874a1e0c3c2875f102e24c2779c37307b92f1e5e3852115213b861b9957c9d8719647fc4ead8cca0cb2753c21f264d3a9633282f728b92d463068b1295132ddc54481d316a13a4613c82969d1f183451d4e7f85660abc7844e7986de496471c49af935e297273ac6610cce4c520acc12902b11ee633286610b8e0c7c36044eb8cea134434687b909d539ce1f584e499f706c467d432385ee0c8a733c1b12a2938fe1b38e909c4f0db4a0a483f8a3620fa707c36d242d381e070941c82d306e40b44de9892e4d2a6e3c47723611b4603886d09afb124c8cd45c18b82414a6bdc5651dc135e607593709aef00f473c449d893a48da6bac1872a7535ce03a95409ae3184c8de4d6f812a55d20c1c1c5030535b608292029ad70e54a914d6980e254ba6b3c51b28bd35961b495069ac70daca8c4d618cde4c826afc675278925ce28f89729a970bd49fa4d4587ae596a6a1c66b0cde2dd26a0c10126fd08ee28a823a8f03017c3c04cfb81da56da67cc13f00c248e20eec1b703b933de02e83d9080d071e0e3925e99d3197c787416d82da3514219842f0856350a0b6c16d19d210e421a8d4899d33e5c21d8d4082db05b47cc4cd9827a04ec7584ca9858e09424d7d3971441265e335880d0fb21f8440a868f0c96193c2ba93e51ff1263e33586d724221f7c32592d492db1f74335851f25aa184432887d8905b074c41647a38a3e25b221ec7a30879168633e840f0aa608e42d0494f8fb212ec4c748c18cce144c81048bd8cf62572457c24d252e158c2c745418a824dea456d2110d1a194497043478c1e0d1a455c249042d0fde30783f6914f18147e8483782a6047c09584e090671b341b6924502f5209e343940d05e60e4c99548238a3a058ca324819a4e61a3a39ec5532769155e1cc92fa82db05b47d041359ab60fac9de88151176204a036c25503f601b402380950e7a155c37987390da644d48b8822505d6148c30781351ff11f46314861523f11ec634391e08f3f15942b482788f3706841de81f08f0f026485741f5821a07d237cc3870c523e42197c21f27821eba196c32d065e0b1c37c477fa0a2538a3bcc3870e2d1dde28f84b929891d6e0e9911687cb184c1f24759843e1d12160c37105811d5e3638365135d1d5635282ed101d1d3e31b85428e9320143f593b48e8b19bca45474389e24dea25ac51f09691cee24988228e6706cc0eb472585ce52d2390c5af1d2d1c5e36383cb07921c1e90086c08e0b0f8c80346fd858e469a376c0d123691b660d9918c8da3041c96045c3893a11ba2dbd17920ce49822d9c0e3222107ce06580d503e516a636b86510ae9168e1b38273294e52f49d3459b8c2a4e522a6c12102f9123e02c80b28833087c95e44178c9a484220ac60109524bfa1fbc4b7222d0ad610f82b506090ede1db83f719f6095c75643f784b6095467c43b79d4e33dc12c8ea487030d5c7e2437d80aa023a1bac61504e60d9c14f4347897218e21a2cb290aaa2c92193cf3f1e0e095c6ae4325870e51fa191d3b924920e14093929b06650c6e34782d70e910b6e3288fc2858309841a342b986de069a15ad2bb0af10a9e306958485271e1c31d427d86ce0d6a131c6751485094e25b92a6848f19d43398c52848300d4011813e847f028c2539282847b183c3068c3684770724a3e420f85e654220eac65f0cce0cb20ccc40f0b4505ee366836d132d05b66a284371a9505962b2855f0bb10546341814ba1620cb20a2c60d0aa618e434d8574828701d413141318c0e5112097c61b0c71031e30b8592818704cc7d2407f85ae4e0a033c11b0e41019630a82730c0100ee332865d065500c61659286805b0db41e6401780ba53ca002c017060e04bc6b382411abe0014018802d20ae3594b259340805b01940168005007600c200bc065005a00140188017007735ac08982ab00cd005e0978d67000a09046af803100fe35bc00b8d692c963594102816c802f01fc6b7803b0482357c0328ca9005a00c407480170262358487c804121bd01fe01881111aee04bc6b3803b0482357c0328ca9000a031c06180e9056e58fc6be807f0dca58ec9b041319f3a4a2a097cd6d0482357c0328ca9005a00c4074812f1aca010400282b31ade0a9c6b583af055a35a401d801704fa0cdc18390f91ac206b4945412f800a0a9c6b582ad2c6500ee0028065195200ec6b382a7055a095cb0f403b800a031c01880cb00ca32a40a5803b1ade0aa4b248d6b1aee1534107403b800a031c097402d800a00c40868d6b055235bc1528d69055635f4153963d1acd001601880052c4e001403281310062044c0168d7500760542016c2411abe019424c802c8263001401d8d730062034c068814b0222594c6bb8d7d092235d41ef91751af500ee1208d5f00620194249849b1aee49a4016c02d1af90016098803b1ace0014097d5f30482357c01880e901a20194654824b04a241646b2825b1ad635ec088810d0b6a35dc6b18d730286208a002c2411abe00140ea81310076359c09781651ad600c4b0e9268800b04c401d8d67025e09046af803101d2019465480692102001402090871aca0c1c0cc412f8482357c01880e901a2019465480170296026404b80bd000600346b48d6100fe0d5c94586e523d61c4430a81451f3a4b1c8c0403b825e) (ReplayFast.packedGroup 6 0x326a443c85b0d461a8460e934d10bd216e351887b17c61a8460e885f0c3218a460d8887183e216c1c9888c90b71a8c3508c1d10be226c0e4827310be216c1af489b91365252443c619110d226e44d86a30d42185460e489b8d8a216c35a488d97162c0c353865105ae42bc9da48878c921a8c43d8be30d4e206416b8b0290f7006c42f86a10c921a9c35186c706ca0e1cad9887b0a4e14b42958c1d110e307c44686c10c3218bc073881903d62542446c87b0a4e221c351885f0cc21a1c34286d11716306c7da8b030bc208e464d488780361a8c3508c1d10be0e1cad993630df23e4419a8c1b1d2e2c0c5c5823919361774440d4bd1c7d21ee43c859b10be0e1c43c86c7206e329c43d86130bb23f6c9ac487ba7fa217a43cc6a11461219e30a86b490bf1a94501485b8d4a1a8c1b38bbc90ab542c0d6484b8a3a5192421c1b5103251a415b849501f643c203bc6a31f9501d618a956480e704348f7402b8d1a49c47014029a9ca054a00dc8550052006c015807500e63dc419a884b10ce217c421904f267601dc42d84e91c82087c43c85d71c9d216e015801b1ee20cd442a885f209e4cec03a934f0bae3cf203bc029003601dc03a8ed9043e21e42eb8f34909f1564948401b8036210a184c3ff07c908d630890d681bf1b341b6908481b7181ca1e401b90be006c42a402980521b1c01540cd9a32342c12a8d2a80e30104668402785da08d41bd830a803700ac8aa802b0d9a0c2443d802906d6216c06d807700ea01cc03886050c2e006c1e082810522492401381a91d8a137c2a7844b01be0094a828d8312ce374a013c8a111365614446401b80561b341848029003607a41c4802c8037185c03a80711162176c34486150056036c0668027003602cc14b93cf252900a6015836b003600a447c43098612213a42dc85b10f2221c153884a90b7006c013818510b521ee184884f265200aa436c6a31c61218e44f8edb1e22096c68b43bf8c2a4532184d343110e4d9440b8677061219ac01586cd00ea01c42a784b110c6183c86b946910da0b3c91c844b29b90c26433802b00ea01c40f4887b10f20c24996893e8613183433b802b00e60b3c1da83bf28d2185414883091102218c6bf848724f121ee013801b10b704fc90f483b84ae391a2f4d38f2055037e03a807101bb3aac68182571d6d00ae421885b01be0374066807500e200ac884887910760b8443d88b104320a1430a888108e20b5c7648f670bd23d1243dc85b1086217c87c82d70baa21ec06e80cd10760b84884887900ea01c44c386151102186c7648f1904ae34c241dd0f9118e3f4c8158f7110be442487c883b06e221e4421885b0d2e175443d860d05ae154c36086190c76200c3ee87af109520ee41d88549fa719fc87c483b9086216c87c82d7221221e4306866d0a4e21b4351936906de3f4c28e883aa2133dc442f9479068143fe1b49332a1fb185c7e850f986823dc2872c6151fa1436633990d8a1bf1f743af95930f5d4366303861b1031435e351952a8a8313c42a050d587d648e205bc0b70101432e362946e9ee343d444388670cea3dc491c886d10c6183c3518f738a3638c27b8d0f5110e217c433867507d60ffc43c8863275e21ec86592791101394e3088e308613394c03b80751ee20c2472dc4e91e49394e0398e5b1ca613a47b94e5b80ee01d40398f711cb504be303812ea19701dc03a90c98aca431e31493349f47096c68d4e7580c251826a6c61504e648541af86650d6a1ae49134d3d8cda4c7a3bcc365070e50dc3bc490f9a7a355c4878fa295cf19cc33b8ae69a8f0b0c73a4d3d9a7a351c6a650b3a90642be400863a890b121431c4e038c1e4b424aed4d709ba1e02370c37312ba1b849de481188fa20426f5d2d9246252b26cdcd9b1bd5369e6d3818b0312380a6d3c005030e369a6cdcd9b031a061c6c250ab89d22376ae6801111b9364e04a809b1b25424e04b9092a14f19a4288c511094e53aa37dc49108fa12f437d80aaa113026404a809b1b7942068408532a10f1b14a9244db8cd2136c26c8038a10719d471850818d8a1b027d8c60f1f6141ae0e1854ea0d3146c2ac861b25c9419e35986af0c0a0e4ca04949f0d8141863399274a0bf01942549226a0bb0b3cae450598c1e0fc424450578a3e4f6a826c201055a09927c6c6150ada09c42fe4d0986ce09cc88645eb814234222bcc553043e15e2242c48508ee17aa368c3870be70d941ad45dfa09a484c098446ba1da0cca0e0cf8d2a9e3c9a018c15b0da211ac01885f3258e0704293956081b3177c7c5403182b601c408386d108d60364051803120a718542fe446b8a2e198c35f860281b3036423585172326198c30146d1820e01c405086d108d6145c8c986630c2a17ea81bd42f146540d636383870059409e10f92432595406e10c90b4a033183c4124fff8aa64b527fdc3992a491c1638285ce9fcf0dbc4db4fc78c1a3f1a5a3c6a30d4a2d1a7efc66d0c1a367a7eac66d1ff53efe0e4817e882f105c4114fb18972190a773c66b1dcd265e30689969f4318a48fc498f8c22263a671c01d19c50b06358862925f60b049eb4f998976478a7cbc4a908dd3d7630389e69e7f18343078bc89e2f0dbc35981071b7d3c3e306875899d3058ca4e876c858f40d4abe41d583aa0b1c6744e55888a39520b4c18b02d1)) (q (ReplayFast.packedGroup 6 0x1ad436c887d071242dc49dc52b127314b479a46d986da1b1c35a86d90a4e24ea36cc29101bf0cf406f4217842e28522b9c36905e60e4ca5594a52929085e36c82170ae61b0c97c860512722764512866d0d864be430a867f132e28a40bb84d307ce19a41718b40932f1854302836902ca435c28d902f203240cc4cb815b281a2d4c09992b913dd265e6b3899718292d4e1b481ab284a069c14493a8932f359c86e8c22927305946108c0b0a3e2d6c33789388db315cc36c8216914f4acc07388e5223a261a36cc5270d864be430283690c2a1b6433688a702662d544cb94b30aaa2d4c5ab832f16052d4e28d8b53065e2c025aac16516aa30446028c151f9a146c76149978cda181433f81650dae209481787ef132e30745ab85552572419c5c549978cda059441587cd09a214240ad940d11e1229e296852b0cfe1b0c1b492b309c2199ca0f80e711ca3e7236cc1651816304c60c8c2716b6146c41f866f1f9115ce50a821706d227644538a2d0db25024139821706d25024130839321fe40dc306866f02ca28cc9be93450d263a649fd88150ae61fc42f8847f1812146460346d9914e085c81b86d90dfb4fa48ee46d9914e130c4ec833b042e28b4306866f06d206140b28a3326fa56149a286930432088c40a875f132e19dc95c81330dfa2e241ba885b1c3a4bac2ec82cf1a7639647c490e70a761b625c4c693102a1d7c0b293fb1d3215545aec3eb26ea34724cbd4211719229e4ec821706d2453430a88a70d0e0bcc1c9940d21625712453c5271452229c4a8c51b1449229e36288a7145a05944a88c0f1c662e224a8c5270d8a229c0b28951183e38cc5c549518d8a229c0b2866f0dae40bc4a884cf1f9a28c24a8c16509c2265c09992b9171d085e10b8a2d16ba254436189d905ce3f4430a8b4197762d045808ea718192d06306816516812eee6118ea716092d0628f875913812546306816516822efc4a8851f17752d7610b852d0a5643d429386c311e24b6c5ac836f1c9e39bc7ee92be96b30e6484348119cea101a10bca2d042e204430690371f8a134c1b794d302663dd2408ca2d042e0594270813310222f045ae8c2505ce18347fc851f181d204610b903710221a1c10b8a2d09c204f409984df080e18341ed82e316b1204610b833b102241ce270813d09be3e16a6c84069eab14647aa4f7582ca42147ba8a3296b30594349943d102a1d7c1808b590a3e2d4a7bad43d19ca2f4a428d34510a2279a74cc1650d2650f440a87dd25b2308c28c8c1c926f017420348119fb640dc7c546fda49a558a10bc6c5042e04cc49b86fd0a5a04ec40892fb1d320b24a244e99842e04cc49b85270a5a14ac72748118d8a085c09989370dfa149c296813b0ed6054c09e852b0676178c7ba8e591d3201ac0dd811b012e06147e886151c9e511c06882a31f0a02342638d3b1f1203dc24887a520e61bc47a388110512372249bc8ff128624dc46782e70cea412a37ec52d0a56149c37e83991c9d42160b28b5d16a62d5c28d943c8dfb085c09e852d06761bf41ce80d1057a02342f194dd1381085e845852d0a4e14ac362836f210a4acc270865f0d820b241628216a11714b4293852b21160e64842508b8a5a1b1437e839d01ae0b0c10b47058cc6199c382421786de1384331866709aa3b140d5916f0162085c76c508586de4acc7274fef870e1b1ca3986c09fa71984368495d930e14b4653401b803625727e5c01b261d17ae00d85ea89b7006c26d477980361de23c0c01b0f011c1e00d87069d4b006c7524cd9803633620e3c01b038d20ce00d88328e2f006c38b423f803608fa758c01b1d613ef600d908c802f006c00b4fb9803649527dac01b2aa13ec600d8fee9ee3006ca4d4d05803634124b2c01b12c93d9e00d957a9e8b006caa94f3d8036512a79ac01b2a593c6600d951a9e23006ca904ef1803648026b2c01b1ac9349600d8d249db7006ca794ed98036536a75cc01b29bd393e00d94c89c8f006ca164e4180363ae26f5c01b2735246600d89189ba7006c9604d838036422a6bfc01b2509353600d925e9a63006c8a34d1780364812472c01b11c9340e00d919299a3006c8d04ca78036448a073c01b01cd327e00d8fbc8073006c01c4c9b80363ee2647c1d326bd306e16b8fb092731f64401893895df226c913498780361b1477845cf9fea173a34dc69b068d24e649c8fb092cf09e471e82c30d8125463ac8aee927707a429692e892730b5c58348f988c637aa1a4c3710691231e2b286290c05228608284c6911b0d9c6a6488784e64fac032485f80ba0dd20b2c16510be411a43dc89b0cd121e60e987a290bf217c43d805f00b20dd443c487b82ca21ec42f8887027e05e490a8878910f0bec09f487b803621ec0b2867f256e134c42f86a102ee477409d813d110e19a4a16846d1461221e95b889b07cd21ee0b28527003622840b292b709a6217c26f806107b250b443d836902ee22349cd487ba06e21ec0f88c8f134e221c50a48a182ca134c42f94af0a2e05e467c489b80364522446c01b28720d8435e8214910f074c515485b8c524d320b2c1650d861a8c3508c1d10be210e30a922282cb216c35186a1183a217c60f884302ca489a421c6490d1e207c3c586a310f62f8c49d89390d4a1a9c4438c1b16060b5c1d183a7193e210c18382391eee) (q (ReplayFast.packedGroup 6 0x1484a1e51358cee1a3440b9134a2e32a1c719412f897604ba490ca870fb111e64908479025d45a691c89f4a26b1824350866b226a41cc36b4f8389be139c91c84d502663fcc95c8f8313b6118c4ef5163a77e267a885cc9b04de4c720b7c15502ae04a40b74aa7a2162a9a8b0c3672299450e4d8939f143d0f861f084de977719bcad6439187222eea47ac66f11e91b8633986e089d713c42754c9181d6324216dc64905b53d562788f54a0c3181c8304d9381f6450a39dc0f30e75221e1b388869a8f1a844f34175806a05d21a9c0971b250c861a98d4682b30c840ac48bb8cde22ea0aec09702b9208e35288229cd71a847354415882a17f20a8c33502a116a633685a89ad703846b5515b8c1a3f0a457c2bb115d0b6e35382daa2af03e4b15443f81f210fa8a8c51b25c9452630a95a4a28f1844aaa5143892646723b0c6a50ec13cf6a1b8f3c909f19e442751358d2620543af87dd0d422d762aa8b5d25b144bea5092d8a25b14745b047058cbe1c1288cc4f314953a4e9fd92d9155f4fe49f84877a2322aba238c8771d2611c2895c4dd0cd144961f592d8a24714642908abaa24338cc5d5511d89ea0d3a88dd119157e146c55751198a3a148c61d51159c6219d433b89f2958f501456385231885444629395d8a21f19ac36b8e310fbe192c33a86770aea2e72886c3871719358628f8d60a21352a452c508b8d0a136a292d2390a4a42bc1fc847095c319dc5704aab9556148c845508783d6421c07350ffa1fe4424538510b8a322aa2884c51b14e943fe29190f98a3a2c3a878cbab0a422a3a589ca790a462c4a25fc4bf09823c642969087193d3a2e33a8677173939a62008ded80be139a5d7c6770ce62eba6cecded1d1636747344af98d4a1a8457c5057a0ae2c442908a70958f50145634a7d962e148c53e4ac58a462b12873c51b0a3e319a85bc33d0ef125ce2318972a15f21dc823508d867a05ea555cabb0a362aaa845c51d186d42165ee851f179141ce5a7851f1695419e1fe8ed89fbb19d43398b6c9f3b4a6c7ce4fdb8ce630c27e9c68708d53f2679a81eb2a4d2bb602d805f035929be5378aed02c62bf27d5c687171a1b0416483329eeb0ff47ba4c539862146c91c8c52865b04cc7e541cb8d9a3f3a01dc65d0cca198c196811f02a603840e5803a9f5303449014f9d849a0aec14c43b3805252021d4c3a907653dd62ae84051a093c1628e8523187100ee2b1824d00753b5620289648b2b0df4a1d85949d870aec0a04ea789e2292274cc3f91db13046308851f182130363528c0c9d27129c43bc4d310ed39be26986689ccb058c6fb4d059936341266cc39901cd17269768454871f0e3c1c880e68b8f198c66c84e082970bcc0a593188acf17242e384ab0acd396674984e09bc7063c3b64d83a16245fa6b3c1cf01cd356664f8986830304840c04c2596b2309268ec4af1ef133a628c854092ab10044aa4cc78a3a33a2650c2f307260ccc29690b102a60d8c019931a984f183c86b4c25930e308e2968c9e98430bcc1b4940d072630668588332982b0e4c87f4c13895e3dc2319c6330c62039a439c60f10e5304665093ac981b1a845ef4c0b9d7219a25aac3672a692a7e5aa8a9f1541302619e8f8a858f058c26882c6980b11b42fd4bbf8d9a07a4016483383d221f4419462b8c564c0425291f88b9f173c8fc4bbb85e6072498c4b53a6460cca516c66d254904d62a986730cd604d2038ca2d16a601c25c7c3872b6614b433f86c706ca0e1c6b580e703d6559c3638365079a04446538d831fa635aa5c6ce6d0d812e2e3ed87ef291d28b6516816513823c3c4ec4b89993613825adce3116af19d45134b558a3a148c603407180e2269a54fc51b153d2d4e2918a2495472a8c291852118112a8e551851f153d250e06980e303d9085e0c5883080e3085c363836d0d6a01c45a98943064a23e24a1c217128601c25a9c6fd16a5250e1b686c70d6a1bf44a18b53870e1b1c0f481e503be2d4c0ca90212b6219842f586c096a7138432f8fee91f340d41c395b311f2378c583c1711e69251e0f281df1fd617ac0bb95b0928750a481a828128120cf247cc38705220a2481a81972b61215636381e503be0ec4a3f952501cd208682384e109ae1712408c6c7076a1c1a038c21700e24114363836d0d6a18544e08a2d13b227bca468a308db314b43b545c590aa06aa29fd04709c2139c26b84d5080e204402e885480e31b64261821706da1b1c35a839f030a2c1c09e853f0cbe1a1c7ed90bf206e137c7d58e6522d637ac7d480711bbe11f4512407186624bac14a8ed51ab201c4782453f8a7e4adc2698b07027a1b6410b836d206e137c83993e9080e0c1c1c4851707b61c5c29785310bc64b7c0ca90b106263cd4410453f960e04cc36c821706da1b1c35a860511f2198c81b8b530a7e17147e28de28b8b1b1c0f285c5119f50d436045c587623c6425586bf0b8a036229fc943119e251c29f4b53842e0db436386b506620a44584c02d198e0f3a47cc6d9042e23e48398f79095e3fac29981c91bc523e604e88f909bd2c1e9c7904709ce085c1b692b311f206ac0d695712a1523e61f5821706da1b1c35a861525d602c414a8291080e53641ed83891ef21c5c30c85e3062622c45838b01161223e45814b418a5614b44cbc38b1c9d1b6610b86c706da) (ReplayFast.packedGroup 6 0x568c14c4e4b9c9610cc66a4e8f8c1e3a3a81bc51d1f2b148461a4f938cda4e8a7c3c6a30d4a2f6a7b6c6a30d4a2f52796c2970542185498a45d98bb23e0268dcf2d1a3534e669c8ddc9e9f153c0888ea38942131a717c4331be5377e7c38cc082d33db47518f4f1f2a38bc0b48dde9cc740dc6ab8f931ed6398c89c8f3aa06f12ec25b8b108077157401d4fa3944a12e45154f879b36095c6ce4d39887610c46e84d359a6a34e27bfc4bb096e28e27bdcff525022662390d5650e42395a78acf151a213cbe03184069a6f40dca178d369a6734cc7bd4d139a2a10ac6894f2d9e5e346421c8f2c9e5f10ec21a8d129a733dfc7c38d389e2b3c7c2188f229dff3fd42d689989ddb17f42ff80a311353b7e11c8d9c9a1b3b7c9a88d0d04b23bb276fcf151f463b7a77dcd0d1dfe10c477d4d1b9a363cbc21b8f38a217442c68c842f1a29442e219843b1e6110b62168d1a9e67346c79984311e7110b6797842d1e6507be06880e103dd430e803816c9f1300fc01e80049a6f297c2778a4c9a6b3e2469b842f1a693e2621993529f0334ec7c484311f010fa633283e89ef7430c7bd42498492343a843c6c70a5612fc2a7906b0762421a873c2bf0c693c4636386850a5612fc38b8f110a9d430e69c842d1efd1d263a4834690d321a42798860954b30ac28e8aa49873439c61c851918812ab67828aac9573147c28d85231571422e4ed851b13bd418e8359172a08713cc523480f901e148c8964fcb9f96148c28d8a929f972f1428e8a909f0719d4131851d0a362a927b9c4d3031e0f6428b4aa98a3a146c5544e3d94ee14745914bf1a412523c1e9849926192d3e339867517e12a36546851d174527ee4fd953881b71a8406d4ac3a842503a540c68f0b53205440b87dd0b51296e050809d254528f61ff938c93f708ac7e549ed8142027414f49bf8aba422a4ddd22b295a482415894549233198471e83210d81245e1b990b8910b319428e8ac290ff147c55c48398c16430a407ca810a362a123c3c3731dc2061c48b47538d4215542ba94130cb51d46350855520c5117e30387d884cb2464063418f89a650ca013c18f13fa063c0139119146219dc34788150ebe205c33589e7147e4ae40999047243e295411a8a62831f063c013826513e613cc4f783ff0c0e48e44fa86750d423dcc4f84265831e27cc33a89f90c121a844e989f124f2099428d83eb22d10c36823923902660fac93f4265a21e528c773418f831e009c33b866b0d1e2054132899f2b5a276a132c6770d1e20543ee82e5209604cc27383eb25b2099490f830d17760de651a84f314490c364d584f3134d09964d88bbb147508c6304860b1475063e013818f0cee1a3c40f878b10261d9c40a876f0ebe1f7440b836f0cd608c4132830d20e6278a186c68f102a1f1c93c83eb24720b564ee89df107e276a132c36f05ca4eec95c821902664acc27084e7208e0fac96c82650c2e101475e82d5140a282430590d685ab326c333910b04de08bc9b9827c84cb28ec6138a508463510433b868f102a1d7c3ee92b90266139ca17912f07fe44220c7c9d705ca0dbc33b8027046241cc0c78a1e846328742788a18831f1a3c40a86a10cd6155493c9413101d009e0c789fd031e28844e786770d1a204c3b388150ebe009c50883732332279a013c367031e273c33b868d102a1d7c4f3837714c6185c8a686770d1a20543af868b067e063c51089cf004e279c1bb8a630c2e4eec10c881f0f1626bc0f8917e804f21fc33b868d103e1e2c4098767102a1f1c3b7818506f2284417683731dc2498c4708691004e0c341d190430462099408d82d50ea21d4c3c3871520fa1cc451f814702d6075c22f8fb286f319dc34688130ece20543af836f110a279c9dd92b923320ddc10c813306e2298ca9c9501080a35941378f3c86ef087c9dd418f831e27b4349881713761a84345833f0cd6181c1bb89a10dae45d428e89f70a4e27d21bbc2d70c0e43644fd947506de0ddc4fc8617229a28f44fb84bb13dd0dde4e985550c12087c9c2418f937e19dc346881514b6181c33b868d103e1e2c409876710361b7c3f688150ebe205c350866b06ee1b5c8ba837910720b5ca41863b07460e9c30c8371031e4ae486589e4907346044dc437993c2272495c818f26bd0dde30386770d42267c41e899d10724d7c8cc93ad05ae51d429d80fb06f20ddc7c1863a94b719ac4d295ad142d28f62e98f8a937f26fc5a786070cee1a3440d87ed06de185c8cd948328ea453451e8a5b069e12e425d8a2494b7296c25d8a2e947b54cc52d84b91479466e30b836f0cee45344e4959f0a3e270a8ccc67727761b7412a944e969f26fc5a7919386de41ce30b914c969f19dc34688150ebe567c83992b90266411c9f949bf969e26fc33b868d103e1e2c40d86df0fda287c6d489cb05ae520c36283a30c7629841b8861928dd3e0e30e906e969f19dc34688150fba4b641f5875f0d160cfc7c149bf969e26fa89ac09125d64b7ca424b4f8cee1a3440f878b0d4236a45a78e33226a2964a3a918d8a764d7a89ad58513c22d7628f89da969f19dc34688150ebe1f7435089cb16ba26e24dfc9bf0cee1a3440a87dd169e1a8489a8bef0c0e543c5f5931316952d3e5fe9313169d46064ce8bbb138545fe1d382cf04aa0a64ab28eaea2ef04f409d8964a2eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e16583cc81870c8c06191e10aba031c2e7868b24b20ff475c86890aba0d041248f748187030c19186fb09b60dbc1ff94312461136e37d80c306461a2c1b794312462101426d487987fa101495b8eb902ea25947374877a02617aa37dd19301850d761798c1906b9122607886fa88f3380c24481d58c32262a061c0c303aa50bc1ff923923de030c0ea887706462a8c23c93dd158e30e47d4905690ef1a8c350939d28a511e633586ad1c621e2c33a8673169e2adc62d8c8f163d07560618aa323de0c8c2e7868b0d8a14b42938c5522e611e41ff921f09be049409f90950682199c3d8802103a911e623c8c1d1c6219d47ed44798cd611e4347864d0cea19cc1318ab717a2399463144798cd6205c56290d71541030e55191ef06461a4c061887708e211e243bc0c30d262a8c8f783230b9e1a2c43b847988f22ab243bc2f30d0e358c737447990361b7c40a87f10cd626bc43b847907fe279c5639417244921de40e87d7102e21fc86b8c6917f221e455f40c3954647bc2e786c50a5a149c62a95d9287a3e0c43b880f1f96030c90f4c558d0e0bcc1c98fab1b0600a2551d1ef18a926be23c8aa303e2130c56389af287a12dc6464aada8c619ac349943d155a205223cc6a108f250f26b1c3e72162358a556caad154d358e1a08d6291eb134447a4ead8a2217ea6cdcd211a2a341a6c6c66322ee13926b1c6631d5934163638d1d23ae14ca62ac6070c1e28fa191d037064511c6857904724720f64238477989c239649c9432386461b1c87e43a99a3a1a1c9dc81711ece1de2195c01f027a1712191c3231dfe173c1d4855d05be031c901861706d60a7c050855d018e1a2492c83fd18aa3ae48f5832a878b366c6c68cc1285636721d4c3231dfe173c7bc82bf1cd90c8e77f85cf064615743448d0506da185c14c82a1018e4afc058924307fa47ac75c83a91a1e0f1487e43a98d1239bc6878689075244aca408183057134162e783230d12157430b836b0542031c95f920300ba0ff475c8e6f229a404a62ac26f1a0922ae62a92248fab0bd445543238d160c8c1b6861705320a8405880a12462136e1fe85e10757543476c43239dfe173c345861706d60a641d5861706d60a84191865d0bc24cf2194d4d521da0ca21d5c5e10faa54346b14323a49209bc30b832306ca56ec1c282f31f3a2d4c26d805d0fa90cae1d591c706553bfe8f785cf1e961a2c1f283ff0abe0ff4ad384051dfe3414314920ea4ab1b341c48f791a3a14b47e491bca49f0e243438716a487185c1b69242a48b147c917440388060fec6b252439fa2570491883fd080a3b64137829907563cf291bcb3109722c5a90bc607242d34964b38e3084ef09dc6925067a4b2419a91ac68b067948c606391772a71489e28f8e30a42f183c5e6459187fe1642909c617039548263638fcea40f2ce471852058a563e84900c52725fd036e06d89e696f346a45bc45918ba616422e7c617201e173a8fed225165147de5b48163150540de1ff84df0cc6031a62ac24108e121fe40b90d7102a1a84ad6887f0fb1307655284f3153d2a8655084f315652b1640b88150cd6435cad68c1d09e63152556d463206e1f6223cc479158921de346881724222a7c8fb8877155a513455251f78cd6148c613802b157a186c55f441584e610528f6c52d01cd217e42f914895470594551943c8b9f009c8fb8f4b0e42173a863c55f23da431a8fcc649116547de01391ef9e960f94345919aa3cb11748f251ed8b5a3f644cc51e58c3226625a9cb5326313ea616b90d89ac7358c7d48278a03f4a6ca2d4bc7ab96407c7004a95952a2f1a0a7c687029d243e487845588aa01c263ecc6118e231f441f8c4a89db19d427644db92ca136a8f1c0cb01ae0b84ae151e18142027406580d72b5d448e89192dea3af1a1c070839b171947461cc8faaa39b18a472b41d583aa09320a7c39b029e0cca166c3990599430e861807080af015c7f4956aa38b295c2318a40a25b44b44e84d159a42345412a8d26a38712e44e15087872a0d6a2e7c55f0c261a1431490870b9d11ee7aa847b1f652e2e5c588c2a02b40540be51bd8c5e18b40734c039eee00b24b3cc03292d085610a8966a3771b1c1c595249bfb19dc1768dfca36b18a4ab293d696a3183c3068bea9563183c5a849bb93762b0428d8ab09377148c28e8c3c82c305844dd51b187de26ea8d0d1a1141546b6961834695c319d457048078cd6201a843ce571332174cab292769dff3bfc2f14f11a10e3c428d4d365278e520a3adc2d70eb5469e16e83c12347327c2a751a189e2281a8cecf4b07ca466e1ff85e0a25b272427889c49807146428f8b0e959b31ec56681d31805448e871912d03ed22168918884a33318a430a8c049eff18a49eb90cb04da3dfa853c6850c2a15948538fa09f47524436b45d98bb201c26f8d3ff2ae256aa6d0cda11be200127bfc52d07393bb620092249bc3452402c83749ba33dfc7d14dc59bc2371465c8ddd1ba257a46dc4c059dda028444d8c050071460633a867318b9444e95b9112a2ff192c7c951738d461a945045169a7d242ba89cc66d2a39444e44d8e6e9853137c72c9112981f30a46078463183d44be2aa91469a7334e465c512d8982153a835c44b0a9d07b683581ed0a9d22b632488ac89b305dc26c846d0a2d0fa633383e8a21f) (ReplayFast.packedGroup 6 0x481a3c3c98f15be19dc0168afb0d1e20543b78a71004e2b549b78a5d0f0e2bc24c7c98f1503148c4ce498f931e29f63088a6b9276528c455498f931e148c535498f8c2224ec1f58acf1c661a8c91c8ad692bb0dc45aa4947805a1a2c4eb81f10676458c645493b8cd62a043258649254924661798e6e915b13d4308898f07e222b2452c60d1149231675f920308a522ae77386490ca6412a452c60f16c9212e2708e5919b6137a411cab9154d1f561098918829f0bdc0a745698ad21f52403c519155117ce307941a8b5312bc4a3458d864a2e3a29fc6a3109514960658fc888ab0dbc29f43a98d0e30821a4c87d12b90b7e3528d3c843706dc849415d85ea3a92016c6c702ba0db40168fd10522086c0ef94d08437057410d8f79005a0afc34582df07520d2422a84859a3a14ca22acd1d10fa14b472743498a624adc7d8402d8d8e086c1c4815d1a3a3de40168e2703be17ac1a491bb1a2e0a5a1a4c0c302ba086c1c486c71c4e3de401681df0bd634745df868b0bb6552c07382c9052e02c40cb914111623fac7bc83890d8e389c68e802d03be039c16491bd177e13240ba8fd321da199c75c8e630a2e0f7c1ec845484370d2435f815d06da0d241c38485043649f43638fd1052214940d4421b818605741a48387090a16a41b8836d0d164afc78c82211b52086c295944709560cf42f9822f2aca163433a867715c22ce47458ba1043e3b8a2f9c5c72669163634788130ece17cc2c6944f158517ceaec9114843712141a483870186057411095d91b521a2c2ed8ca901be0cf4700821a8b530db40f28e0f015e44cc292c1ad024253d2242c349070e05741b6848505be49f429792b51e3112160ae836d0d164afc1a486c7090a14bc78c448586da079419e83ce869305741b686c70d160b2c16e8349090a423429285a90c620cf47f583ca8b531a2c0ae86c705960b741a48e6d090914963638e6d0c6214c495b8f70890b030c1a48da90d16057436382cb05ba1b04338908d090a1494aec8d250a4a030c0ae868b0d8e0b2c16e84850d821a147bb85db05be0db47e8829106560cf40fb95ca8a4b057434586c705961b0433085f305024822242c6c70d82197c298852f16de3dc21a4c15d04431854904421b92ce2b9c71841efa7f238c20aec6c7018619ac1b5815d1ef218641108ab10436415c1c88349101a38c436f864b0ce6121431492a703de48da242cb2f068e2c521c8cf790d0e0e241b5958b24920bcc9dc826b1f3639b4124c5bf06b9086e0618221156205747bc8d1d07121b1c2968527049222ac10d85252bb22294335864d0cea098c539882315e50886242860d2b0a05742428221072218341b586c7150e219c4f38b490aaa07be7bc86191a3a0e241b586c70cd6201c73582cf04c20f3414b81c303de345a110c48502ba3de468e83890d8e030c2968527043608842d448ab86d6185492a80a1003a443a2d4d5850a4b19ac5a3880f1c62193433a8263168a208c541448582ba3de430c80c304924f641c884850a4a1924884943c8a4b1a3c718881b0d4a1b7c5ee8347179112163078a3a872334747bc838906d61b1cac595b924920bcc9dc83911e6a09ac2f58f9b079a39b408385ab0b7e22c2124cd1d1ef20e24363852d0a4e2aac10d82211eda19ac718864d0cea098c5e78823156908866d4895324a9086eadc92491f9217aa0aec36b0d8e030c124815d20ae2ac410d8221090a0d264338af884432ac41109057070e38fc1a48ae90d4212165708e3086932ac482b86770d1e19dc9b78e330b5204cc35186a107d647f2110d05706d61b1c56c8acf15aa2c5c25c8677070e22aa10dd05701862b9471986a50d422bdc52e8b3282bb092429282a7090a092429286c70cd62a1c30694bb1692279c49d8b3d166a2cdc53f88c509724a9c91782db1faa38c435686190c3e187416c822104360fbc338864f0eea05741a486c09277092429294bb090a2d243069170890b030c1c38e3f1b520924292958501860dac1c38e3f1b5209242928a8713ce121459e8b37167212e436388ab8d1e51a440d881d059e1b7c3eb83cd068e07443a744858d1619dc8d49279090a2d9c34290b6890b4d9440e87d710361b7c40a87f1235215541c386c7090a1864360868516f22a845b6452581864f6429294bb1b5230347458e308a4b0e1c71f8da9070e4f64363866b14c61a847188e330fb219c45d58b97100646b2124c0c311562ac45898249127652dc57c852515c222963478e31102a204c7e58a7d0aaa2a8c93c42498d162b3c56a8a6b114a19dc291868f102a3f7c568838704912c4e5588b1315ca24ec33b90c515ed22ae5a782a7115530666cf8b42915724ec59c8b4f018652dc6d48b4913ce49e41f58e311156203a5a7c0c312763a2ca5b8da9181a38c42928aaa84930dac363852b0a5a3cd4124493b8d161d5c1c395b312752c5e82b8acf15a22b5433b86a51ca52c1e2938aaa958f13448a84757867a1d5a562c62921952ade2aa860927092ab640a881315470fac45d4aa189e23e3a52ec2732292217c6f0801f004648944d78665202a48524d7c06520be11ba292c4d30a4a37c4455498b9b5238c243fc6930df720743eb87a28b9f500452e44a984e6221cad88b5509522c1a26dc61916a90b6e16d917f1c610c8e8928b1685970db4124c33d0791)) (q (ReplayFast.packedGroup 6 0x21e0798086991b01bc04d8497213501b60fd806d04aa5622645c5d12679318e06f802698ab18347d14303870e0c0c71f4c39a42a19940324c2184321d8202dc05b213e0a542a44c1da2d6495a60cc5ad2501304e9578bdd8432030a5c7c49108ee405a5a0c0430102539c0798eb2907720ec5a08b8f04aa34542748cd4971f341c2748cd29683348412d825926b920ee5a084e91c8620ec66b4b8388a62de6255947a96ef556452248c7918e3fd48644b6f81ca44120fac1f501c2433a5b1d5651eee0a5a237d2f308dd2d3e0488b498216550a5a3c2bd1f212d0668a8ee8967b32a474b8f90962f330458b84311be5108e211842101a637fa194c68707120ca2567c65f159d2cd626e8452966719d49d04b2f8ac62c5426f456984de15a2590c29f00e60a82214cda11be610a458bcda71ce2369c6ca8df486b74a6ca74835a8ac7185c2b182290b252c56331925919352c4e4c088030f5a11e2586c6a320792c1e33a8b6a95f73b546c64af98cde2b6a0d3c183212a069a578c3672819172e29185ca95d3087c9d24ae786d6493a572c66705ea0bdc72c84e1151204fa21ec9c9138a27344e0843d13852b861208d4492ff058c4bf4385805240b40a9415185e60e140a893b895bf4bcc7f94ad9827a39d42724ad5827a3bb2568c6a50d422842567c6630cce343a561ce59151110f61f8843d1ffd2ae625b919692930bcc4a44ab785e6235c1b3941f07262e3255ac12f1002213a411cab910452ab629780e69047208c4038f9482971a1c1c9814a9553560c7d64aa7851e0582550c79f23d6544254bc26f21d50cae058832a951f18648a34a8da74a279a544ce991e892a06345836d0d8e4fda254c6c706da0e1ca55941f18261b02181c4a91a11037e16d836d0d1615c401682191ec21b1c06f8a81241245bc302861515122084099830328812a263498ab7102a279c3ee85cd0af604cc1f592250b892a06363836d070e0b2c13d86d106be19840e481771fdd037e01682db0d16482414780de86932a0416e8348950f00dc96e4a8183d221f45df8527206a2d0253bc81d0fae3e3a538d1852aca35ea52ec5531abd21fe546852110fd257671e852127dd21fe28c8a8a85b715c416d882582c21bee10c959085b71bec54381610432229416d46fb82c20864452898f05b50586061816114760fbe3078161018625749ec8a710cea38c43508a6301860584016895d0c1e4f6443f8a5d14e219d471886a50d461e1441286fb07de319237dc0c3005a05844ae93d90c1e1bec9ef88aa904b209454b4a7181860584307802d12ba4f6443f8a5d156a1e1462c81d326be2c7237dc6fb16d529765f78bfd23ce1a943508bb91802235e1798393129121fe0b080c312ba235c52e887f14e21a8c6328abb07df074c1f74a718186058474593d9297d21fe43f8a5d018600b40b0895d27b2183c3458a71067607c48a18c8a94e319ac36b950f205e4f845d5487f94ba030c016816112ba1bee5bb8a8910fe13c437d495d82c2030c583895d14ee183c8418a7094ef05840618527290d29c630781610186317c3508a811c6125760b080c3160e030c0b088d712ba183c3c28a470cea38c429388251ed925764ae80c302c2183c2918a711c661a8c2938a5094e3058406189f894bb030c0b08a4692bb030c0b08b0702c2030c547860f02c2030c71986a30a4e2aea4a3c6631d59235e061802d02c2287a43fcb6b0e862dda3a7d2a70fa61d3a412c2f30f0d1fbe36282a78a5a46f497d852b19b105860b082a7128e1fbcac288d720ae561449d88ab07d604cc912946310fd1fbe4a3882502c20a9c5438b6314ba279c35087ee8f0b19ac3c1878523f21f624a3c0c31b52235e52e882582c20a9c306882490ff38c433a8b0c904b2094ac2905714d520965a18a8716c61a943f7d1e716bd0a9e15388250fde0bcc343852d0d8a149c1c992fb06ce2d4c98c8d6b1cda3eec2df482594ba1fbe0b0860d0fde5614538852721f229aa3f7cb430d4a149c5af880f21051e1e4a490491c3905864a382a7072618440b0851f0a4629743c38a872b0a29da3c3c51b0c221b14293826325f6446c4ae868f0c32155423f93c882c3184449d83eb0f0e05821f7c4f110fd0586308893b07de0fcc1f582db128e0d0c3358aa113ce1a8471888250c9a19d43f7923915062da446b846302c237da550ca5d128d257688d826324f1251e4a3895d1542146c5518aa708e22ae2553c52704c6446c34792790aaa2ab2550c95d128e18443359585115624ec09983eb244a5764718864d0cea2c845798a731cca2c62540c64d0cd6149c7e6826292bb251c4f38b49154218443358fd51c620fac326867524722d145b491f71bed251e30889472b0a2a044ae4aa39f96149c54a495d8c2229ac4a3caa10c2a1844335893b07d6251c3528e310d5a193c33a877524723f748c2826123ee0d2a4a3c9471c6219d45a24947a4722d1a3c3cd4f11550a9e3c382a72b522a82153caa3128e1e1c0168027054e19dc3478815103e1d7c3c58377154e0dd470e8103059e447c4ae83a2954f030c33588a518310a9e1538b369547251c3c3802d170619dc5a58def06ed251e3c386112b0a251c550ca87131f149c40749478c221e1cac2802d004e030c3458339131e38cc65185db128e216c7bf498f805a009c52e8b350d4a) (q (ReplayFast.packedGroup 6 0x14f400b8d1101fe476c6d94129836a06cc78d80bb82b23922023c0ff1b66000c33086670196011c0228ed71c16048c6b4401784263abc0018661014e3c8c06980cf00f201a40948e4903663c9429e82871e3e0f5c80384410d3e02ec37286eb0dde1cc43db9183030a0b4c79081151b66040c00b94dd041227441f789c2822b063408a42d3814e3c8c074809b092238f43d2428789d21cea00bc0031c4a034c00b92ff024604b42808e0b1cce39ea094c003025243b2109c2871e3a032c06980d11afe3c340678d171b66041c68880030cc2199c71280a71e4635e4372874d05a611f479083d91ac6515c73d85e51062062c705812300c200e43c082131dae4944784428781a603440678d171b66041c6888e25014e3c8c24390e083b714047548f20817734447128d79010e36cc08194dc80070a1c6d980a71e46040c7868e43014e3c8c1ef8f1f09260a1c6d98f25001234440808eaf02063c3471280bb1c76021c001849b00d206d48ab81da8177029c79182871b663c940808eaf0a7a040c78680e90dd61cc435f80bb1e350f7e1ef8f1d01a60f5c24cd00708d3110479343df9e4a002468882871b66040475780a71e4614f40818f0d1c4a0fac2fc8b410dde1edc31b8b8f1e523c841ef8ff5232a16b422d4287850e002468882d39c4a4382143c0cb01a603441438eaf1afe398c78642878012344401e8f251c4a029c791853d1c761b9c37586ef0de61cc43db8cfb1cf60b4c78e828708fa34ba143ce25014e3c8c07480cf050e02a425e8e0b092224c2169c0091a223c9401e8e251c761bbc3db86e70de6029c791853d019e121c8ae8b8f050e380208ac8351c1500260538f2300123c7c0848f0d0c6e3ca42348f26801303fc6d98095020e3abc0848f0d1e4a029c79180e91cca3c74004847d1e420f6420e8d630a0239ec0c481b105a605ac08a811b21da3922169c49300de14f483e871d01921cac16981d88013029c7918493020e3abc07f8db31e4a38940678d930f6a1ecc84c87a70de60a1c705854d0012104c27484988a9b03fc6d981071d5e0a1c70580e9019e02a46e38185031214042a68e7a9ccb041c75780ff1b6638940538f23090e01246c987b50f263eb2731c0a71e4611f479085110c6e3ca4973967c9cc339ec697cd2f1e41371e07480cf050e02a46f48e008bf3040475781031e1a03fc68880a71e463c7c249806f1c4a03a406980d1008647cc04085970dca1ba43c686371e521afc31a8f1b0bca06d4b148dc71e1217e47904e5fa1d2392272ec50125fd390e31b8f289c7b38940538f2301d212f423e84771b663c740818f0d05563ca41348f269c4b029c79180d3084e3c9421a842f1e3a45b478f4e0f80d63922700ce0b126320d479040ab8c6e3c32053c0e9022204140858db31a2200f40558f29014e02044988df71ea537fe60c8f269bef10e42198f1d1e4e09a478f40a78dce1bcc0878eaf020a36cc0538c91a27e382a053c6e70de6042c68881051b6600f40878eaf01d2033c64880a7106b06140c48e7b024220d26fad0cd1cf532467908c911bea3c7a648c6e501563ca40858d1100d204146d98095021e3abc0888f0d092e32426facf210dce1bcc0828db302223c348fa8df1aa7a3c726f0c6f3227d32468ab849b8d7e3c6a24cd0951c9102ae79280e9021604146d9810f1d5e378478e8d11007a10e471d86e70de602ac73d8189014d02ae37386f30dca378478e81111e1a0aac0858d1100d204146d9803d012a043c75780e909321e940d98e490156120479092c9030a324224cc49b09323c7c6f7d2f11e4137860888f0d0556042c6888069020a36cc01e8095021e3abc074953d1e3e126c79284331c761b943d281b10366341e73d90b11c9114de336923a83b71cac07a853d05ae076a1f6cd070a7614dc1f64d078d563d0429c9116864f0c9c68388b09b9f35342f59080911b05dc4464da784f60b2a6d0c66f0dad36563378d9e9b073ce47b482591aa9359e2d782c9252520ee41d8d0c8a930144148909f0a91358e28a95569abf12846b34d4f8042472269cc099235d34968858f329a4304f464d4d158cd61ab49e58e309a1f0b8c13e485fa97a217c1f24d0796de439a679c6c321f933b6013940b20c133863618fd099bb0bcc80f835c99b715c40384cc9950e26ba03fc07f101532ce58a822901850d4633482a184de2c520d5cefb1df210ec2178d0680e7343c49285d5054201cc0f88943235644ec32f86c90d3a135c03890ed1f360cdc183835119b633240d58cb9085e32ca664ccf3085e33b20d5ccc9085e33840d58cce999333240d58cdc99b735246aa8cf1196e337c66684e9031626aa1a8c3511a2a336c69c84331b9d345674d84331d41336e66d84331cba06ac7114cdb9cc206ac7154351887610c469c8e9d1cbe38940d5c35122ce41e2039c4e7124a17546878cdb0cce06ac5b780731a6209f422a41ab924a175468784d50356101a150c4d5231106ae68789250baa018c32f845506de0a5c15081ab06ae1abc858869d066e13142d78f909a1f336c26a865f0cc651e42e8941109ae199c34c84e70d5e050c85e4cdb8cbe032c06a801d0ba256f200ec01d005e08b48f04cd98a5614b45ac80e699af1b142a784df0cce197c85388671e2e2e0a66ac22b045200e2669c3370d060d02651cf890101) (ReplayFast.packedGroup 6 0x3c840628d11031202ea062c049018902360248f2300ce3c7c7928fd71a2210cc0248f231fae34440018d6d1b66019c78f8d790dd61cc43e08f250006042429a892b1c92047c87490cd011901260338048811b39ec67d8eae8093000c000804907b23c849018db308fa02240468d1080933c7c0468d111e4a10bc02480ff1b65023678f8f25085e0624513844f1e4d019e0308001011a019c688408d811a54f4791408d809236cc1eb808908fa3c84252849881133c9421d90e080cf110c046405b9e463c9c24f900080930004001848e808f000c084853503b2539c87b90168007042429a8185008e36cc02c819f03363abc73d81b100923c7402d8f2301f6075c39786e929ce000c688405b80923c740238db3033e3abc0cd8e7b036204240c285350002001c688804301e6075c39786e900ce0202003c0010942001c2634049808e36cc0cf8eaf033639ec0d8818502120124a9e805b010f3f5c688405b9e3e14d407981d70e5e1ba402d8ed70b0210cc7924049808e36cc0cf8eaf033639ec0d88097030a042429a8f2301f6075c39786e900923c7c037849320de02246888f15010e160416881da81133c8c0248f1f0926011c6d9819f1d5e042429a818501f60004792842f01110126000804920623442024c0471b66067c757819b1cf606c40848535030a3c8c07d81d70e5e1ba40d280790092021c2c08ed7052a4da414694dd0882472a024c1a11e45011e08481850a6a012478e80471a22051c75781951e4607dc0d0c43b1e4906560238d1100923c7479281852a7a3c7c2198830828f011c0248f1d030a04240ca81e103d239ec72f854b1a2203ac03480951e463c9c0d081470926124478f8f2108823fd20d0cf231a2203ac37886e524ce35e479084271fea3c520a3c1b70e221c743d2907924ca0a8c1bd830706860e7478d4047808e0684791810900923c740a380011e4a061429a81c51e3e10bc2498089802a0224724401583661ccc27480150e550716221918a834301240b5cfd71e39051e07880c59fae3c8a024c04901d603b40238d1080930124792406791da3c9c24f90ba809300040338e49009205ac73d81090a6a10e46bc86eb0e6233ec8748eae8093019c724811f030a00040e2819d018a3c7c2158049090e12047918f211f7a14543b5946704ea4f8c3a04049809200040a3816b81123442062c1951d5e027c0248185021214d400081a101521bc437b878d0e62075c06281b51e3612ac97881c71a063c84464913680cf01240c281090a6a019c2748f1f02d6065475787330e5a1bcc05481a1890237ba0b5ce7b023606dc08488330092061429a8c971932084c05486f50de21bdc38a871d0e6241e40b592650e6614047578fd903423c848a68a170a061814779421389023c842938fd880cf04240248185050e1e7437b821301523c7c2408f211fb214049788e7b036e019a143c185021214d4801873103ba1ccc73d81951d5d084e1e8842b009214d4aa284131e4603142a591db1d5d051e6bc80eb2381021668880851af25374ae5828d1b6500563cb8711082600540a341f781f635e437386eb0de61cc49338cfb1cc1076e76b828d1e190766000848702b3123c6d9412daa523442084c1db1e3e04241eb81d9231104260fb8d1102123c8c79281d903b63c7c78e923902b2539c37787b7171e04b20fbc1d9000254a20edcf2502123c8c21781d90312289a0eccf2502123c8c2138f2703b63c7491c82131e3e06240ec81f71b65084e2248d1129ce1bbc3db8159171e3f6479041f783b648e478e8f27084e3c940848f2303ee3c7c2248d1129ce1bac3e0815909f107de0ed8f1d084e3c940848f23081235f4229879d0f8213e429e8eaf0386067c98541db9e4e109c79281091e460fe422784411a223c7c07f8db306623abc29e8189148903fe6bc86eb0dde1cc43db80ff09d239248748eaf0a7a33ec6c98e7b08fa358c79040ff9af21bac3e086e50e2202ec27c8f210a7a3abc8748d6301fe39220eccd7d0092121c554418989d243bc72441598a7a408c757412d9fea3c82094c00121590456a138a428213000425084c8817710cc05d40ff83ba39ea05dd58d1af1029ea9e8f1e808f438c7574017827e049426f40099e464bac003c4511e4d000e0fb8001800638940538f2301d2084c757812900023c740048d111682010c37286e70dd61c743798731008e39ec003915d127a075c6d985350206404c7868501074205ac78d811b0175001e00b8db304263abc0238e7b030e382c02c80030246001c09f404780023c7471280a7042600246888b410dca1e3400380031e46033c096817d219a076a00bc0011e3a38940538213001234445a086e50f1a001c75780031e46033c0c481151cf63c84096817d0a023aa2003c18500023c740538f23000e344487d80af1b65001e0c280011e3a000c1098eaf0252199433080a71e4603a4067810901fe3c346d98049090e457437b87310c6e3ca435f8f1b07420aa40ec84b30052383c36d40019e4a005c68880ff1b660424786800304263abc0948e25014e3c8c07480cf0a7a011c0c28189022a39ec79095c7092212241a183590002001c2068f08808f005c68880ff1b66000c1098eaf0252029c79191790e6a1edc0ac804707ae0f6478f8f2108fa364a0acc0a71e46084c75780030252)))) (q (q (ReplayFast.packedGroup 6 0x54fc0038eaf0002070c00a85eb1e12012402686bf1e36012c73d817d1f7e007c01a83651e79012e157839f036e46da024c1850096012473d404b830a001c75780031c16027c0cb8ef11b663c3402280ef015101260038eaf038600042f58f090006382c08b91a50935005678f80671e420f5424b8e49001600fc20d80190e261e9c23385591bd21c643be953f084e00540018e0b022e01bc04d8001192e326479488c90c4a16642f387031dae012c36981ff0092141473d404d800e016c757404980de019c790809b0006382c08b83d500961b4c0fc80071d5e125c3d384670bca37a428084270002012478d81bb009a014402dd0911e4610bc79240518006382c02586f3000e3abc0c28197015a36ca026c39f06fe0d0caaf950a80930d5ca77401980ce3c8478f8e49001600fca9f842707aa125c00a80031c16045c03780071d5e026c00094f102920774a8f81af060e39ec78d87031dae012c00c84670f521b540fe8f090702492c6e982c306ae0ed41d683b90a5e1af40bf8f2d0512068a00cc001013e340c0038eaf00ce179400c403f8006382c0338f2107aa125c0038eaf00021e643ce87a72006119c0a481dd2a3e17941838e7b1e36027c681801991920e04925835707721af410a40159c923c7c0338f210006382c688803f0032012400a953e8093109c78a8031800e3f8c75740199c92396c78f400b9c92001c757800100163c8c250805a802b1e743d090030dde02dca78400b8006382c08b80671e423c7c1ea806f000e3abc04d847d08ee36cc78e805d1a8239ec0db800b01fa3c3413f828d1e4a3c2476b84e9200a07f400c400b836e3c7c0038eaf00ce3c8400a8715191a0a8c0e18d17095e3ca415582b100163c3200ac1b70006382c78f8e5b29e1002e13f8f08801300fc71d90a92305001e0338f21000e125c2488f1f1e46004c6f84007800e00240448f22801300c47948f25000e37dc688816b00623ca47928007084e10ac6ff8f1e800f001c78d81b500ce3c8404d80031c160024688803f01e638ec02686e7055239fc3798f0d00d209fc6d9400980623ca40038f1b0002014400580091cfe17ac00a943f1e4d00560018e0b00623ca400080071e36014400580091cfe17ac0e48e7b030e04640e68e49036a3c94791853d0b6e005478e81c51e3d002e0338f2100d6002c0378e491e3e021479181c51e3a11dc024408580de3c7c001953d088e4c448bd4051895e03ec07680f91e4636cc7868549251d00260038f1b036a3c940338f210136000437f86f300d236cc0288009030a02ca004c1b500ce3c8404d86ff0de61e9439580691b6645e4004406980063242026c069010900c60268db30062000c70580ed00263c740038f1b056e06d40338f21013654f478f806f1bc21bfa026c001009a109c0448ea31e4501360038f1b056e06d40338f210136000c705804d1a2201a401f80f3010b416c71d404d80263c740038f1b056e3c9400081c51e3e01bc0268f2309421134263404d836a019c790809b000203ec29e906f030a480a024c0671e420f4c0018e0b009a0fd43c787950f1a1c3c23281390a0206140c393231cf5004e00194a0800f3c940338f210006382c00081cf009212846a68f0900263c7402683d3000e3444034843901e6023437286e70dd21e343c883f5090236cc04e8d031e5234e480481b10366140473d8e490306049c1c78154800f001c02440138092021c0248f25002610cc053401381e6000c705803f009238ec37386f3002647ec6d940138dce4194372874d0dd203cc0018e0b007e01a40e7800109423534784837100ce3c8404e8d6d1a06357c66881851e5223241518f0d29da34e41339251002606c409b40499e4a019c79080031c16000479180311b6602746818f290092344401f843b1c761b9431b874d1e1a09fc1468f091dae07f4a764049806236cc7928f2300ce3c840018e0b01563c7c0428f1d08ee012405d40859e4e113c04240bb88ee3e7a042c031010902ae000809d1a063ca40e784ab01ce0af405540899e4a109c21a842f1e3a462c78f40318006382c0c68030810b4bac6d940678a22000c270405b8a961322024c7930f6a364a023d1bd15dd010e00090308063000c70580431e46000c70580451e4a012402d80311a221c2c6bc4031808e01240018e0b008a04e4384871d07b2000c7058d63083a515c73d85011aea4bf475781b900623c6a02dc42f05163c7a024cf2301e2000c70580451e4211f488040479e46000c70580451e3a457437a870d0272000c7058043822e0464683400380ce3c7c0248f1d0006042429a8001011200d40918125024239ec02d81291a22010c0238f230176021437587310a96123c7578cfb1b6502ee24f84452001011e0948d110112019c78f80491e3a011c24a85bd1e51016e0928123006a019c78f80491e3a3c94213843500b502260248f1d1e4a00040448427087204b2044c003017639ec04480c51a22014c09f40c59d5e012478e8003021214d404686eb0e6233ec89e8db28113012478e8003021200042a58f2303b2438c688808902b102ee02480031f36137a046c0431c75019e0248f1d1e4a000c08485350856137c09280671c9213a449587bb0f2e1c44a9f81dd1bea3c82033c04909be049487640499e4a000c0338f1f00923c8c6b68db3011a) (ReplayFast.packedGroup 6 0xb0c64f42958d5e2c84a7e428d84323452032d5a700c9019e33c806680bb0dbc02e428b9eae2d8a143c3ff165d09fe1b7832a838f1b340e342778a4e1b6213ac55d1915099e0db8e3484bf18243a942378786469a119c0a104ed084e029912283fb1a1c65041f783d216a20f1d0c71af5077630a841483b7147c95041d98ac627ea0e3c0cf0a49071647291a28177174405d41b9961606e410c80c300e106e65698b0b160205940dc860f1a2906e6580851f0a362c0c2938b04836712e492241a59ec205f20d1c60f0dbe1eb43f092d507e2154423c41a18c2a33820cfc6c324650666361867f156d06561fd919e83130db43638e27079a070c31941839f365682032c06510bd05be5b791b282d708640b0403b868200ea0b3c3f10c22087c9bb837682b31744a49415783960a445df4155818628ca0a4c0a7097e153a0a3cf0f165504e6638821f165504de1b58866825b17943378a57016e134403b412b843e2742094c6a12149049e22e815b18710496337802a823f4abc4f940898d8e022203fc60f1ac101be08b802680d70ffc037402b805601a44f1402b805627a433f806b28f240ac96789d9098637444ee9191248e2792001c337167a08e4001406b80d6276c01589e90bae276425b85d1024a049c1b8807f13ca27644dc884d13ba4644207812880ff26e430789d700fe047a094c1cf07120e2c59e8f310bea329c6cd412793b600ac4f4806b024a175c4ec85d113ca183c7c8861913ba19e40cc87eb100a047c1a389d7280e2782092c5d113ca26e4117823913a6049419a8328824b26e42e889e50472274c11785d713b219fc307884d13ae047c402880b0fd61e2c85c8371024a0f944ee9191080a585c1fe840f1d72366c19990d1106d04964f289e7109e2772035c9db005627a42eb89d9096e17444f289b90d8619fc30782190afe161c2c4812513ae01ac08f8803100a202c3e387470f1609747d7825f045e08dc11989d300fa01ec09389d526be42e40da83711f22186409492251cf21ad2094c6a513b6183c42489df21164a9c32385070a12059c2304127a7a20e4c17984c502563f4a092c02b13d2161c91f802b13d217442eb858906fa41147ab89b913ca274c11c858713aa276468d84c30396149c4cf89df1f7e058c6738e7d08723a0a043c6c7266d01be2e98d7080d302144f4808700d201ba07fc6ad245e1e2c25883a703a2559a037c08513d21b0c33f89e100de49aa042c68b13b602144f0851f01fe277c4f4860d21aa24ea07fc08513c212e44f48f5513b902164f4860d13ba149c042867510da277a034c06913ca276c82789d90a4e277c84586a30cda275ca6589b880d3154c36289db00d227a407f86731a7e185410c8fd102c101a609289d90d8a213433f869d0a4e422c19b80690a5a235c15389d509820b7c1f58cd6824b275c4ed86111ffe1f74401811f896e01ac32140878ae2021c4ed406993ce351c034811f131e14dc819852705a9047e0348555109a27744ed81190c32149c56389de823314b47c885270a560e641c98e4e80df2d7429a806913ce235c30a89d50d4a14d44eb86c30cda18343ec87831fa201ba034c9e10cda1a8430481190c323de404289d70fb2200c034411993c22d744f086090d4219b43ec8803068e276a08bc341029503fe4f489e70c121a84042908313b903dea7c9130810f021c07f89e2810f278c4dc8087022e274c07b89d907e2275417686110cda277433e811913c252dc1a4884b13ce133c3a8411993b2275435286110cda147ca21894e81ef1b1c8a789e50aa603dc4f094b70a4e279c4ef89dd0c362b1a07bc6c7229e27942a9867f0a3e1d2430c86c106e203da08bc84d02130cd4573408793c618444f480df005a08649e189e52ade279c2aa80871f8503fe1b5884d01fe1a1c46b940905e63de40a889e704c212a430c89e9171608641f740ff870e1b1c4e980df13d23e444dc861901fe0fac1f889d9229e48e44f285530e9227841a4858c81ff0e1c7c886190c221b1c07f89e5229e1be44ec912f13cd03fe39e924126d903de4ea8fdf0ed222f44dc40ed9002520a015c02b2326277433a89db13c2510453b868c8057030c01580c587fe487c02f80168057276c4cf852313ba19d4307868b0cd6276425b8b3309e6205440d802b1b3e1b7c30c89d50c860b3c03589d71ef21d5a05dc67f205502de8e28a68815b53dc2c740ab9b5e36ec12b8cba81530bcc5a940a783d6078c8dd852b01cd023685f947102dd0226309922080cb157c03282290456529c236803880b30164090819b027d021e33a89dc810b276c845851f0a4e2782037d16326be26e2035c2d7137101a64ed8c1b1371019e208855b0b390176058829c80b71fb4a414051a8760df41f2404d8c1a0b5c787946d0ca21eba025c39306b9012610c93488087100c8cf403f8c1a087c3ac8653269100d630d82d7216500c6220905480331d14546401585ae0fb2009d0e70595002e8af8d76800f22c43bf8f6f1aba096c78340018006000400984691e39000e00180311e45000e0338f21000e3c741e980031a2203dc21b847719b63252003c00107ae401c255800080070004021800309cd00060038eaf000206fc0018157159e1382000cf1f1c92396c78f80671e423924005803f00321c4c3d38de90a021c643be86f30e3e)) (q (ReplayFast.packedGroup 6 0x21a406182d309be39641fe858907550b4e4348cb285a30b4c16882d5223619d434788150fba05ac46142d585a20b541698a832b5229ca169c2d105a60b54559851b15490b56291851d18550b4e16884f30cea058454f8aab0432487c099880f25de1a3a168c52705630ac48239239026600ac1f5942f0b9e0ffc93f910885630ac4527851b14710af63b68a0a8563147c2788a34855f0c044f342ab8bee18d2154ca7914da0b7c53d42a79a1a366c41d84f70f761e5ca9f88628547041c0f6429d857e2d1a146c3b710762dda0d1ca6113623b7c4fc40fd9d563adc12a8ec081df47fc07e80ef196d06868f484e0828b147c80c41258cda454a028c12500a2183c5024051828a000c0288a0b0a4e282450384d1140a28248b9851b1f9a12dc406807714224a9c22e86191332283430a81a2828b01445058527141200d442c9479209e28345078a0709a219e45028fcd053a2842028ca07024a0144508860715a205144d18521006a0a340019479141a068407c428d89de253a0d0c051142205144d185210341014601a8925140a00d41468a0d0bae014429a8035051a28342eb84c30c1e000c25d80f90ba2283c0a289a30d8619fc34e875b14020cd44f587210472346c82a8d24851b05144d18521006a19b414685d5141e03e450282a722e60a8a153c5530c1a0514857923908ba0fac3fd90970ae90a8e1518c54851b2814001860d0cda15c40a289a30a4218540d1880d22d245ca0d0cae9005505160a28a11034200d20a2c28d028a283a146ca07006a0a349678a0c851b28142aa80350d86453c00184ef25aa1f8c3eb84b4828b05145048a0709a241a45024145940e051401a9479156a000a0a2ca0d140a12e430d90d5028907fe33584b903661924a34411b8cee22ca01aca130236149c504866b140e19d43478817006905563358c27018640bc9d9411b940e046c506802b1426030c10c8a0b0e8620543e3875f060a0bfc0998653208e2814504847b2a1d046e5098a070cea00ac0aa8a0b2342046c06f8a050676304208dca070e86205442b885302362824823813303fe173208dc3070e8620543e3875f1f66482c67484d109d613b41ea907902361c4c38f914b060a0ba411186d282ab19d433581550d1d07f628d8e3282ab205c2938a09006b309c50240178c0e00d200ac01709cd001e30683f11571000e01581fd00e2000c5198165000e0a340018154800f000c5198bdd01f2001c5188613000628cc15386b50d8e1b1450a801514550a9e0018a33054e1d9440f8b570d1d0a9e85a83671405057e817881725a60bfa001c0071462166c0af8071259e28bc183800301f1057e4f78a15005619bc0038a3102ca185407c82d702be289430781b3229a28aa0afc15f03fb183c512415f86de269c07c80071462285416b802b11ae280c337816502be28ac2938a9f01fd001e003819fa56201c2003c071000e03e450a82d70c0e07f40b285d1145e186c31d880310161d7c3c5802b0cde4d7c3ec819f06ce0dbc5018de3134d067e0cf81fc800f03e450a82d70c0e07f42f282a7145e156430d863b100620143af87f10fd617b4a41826113de1a0c015829300e20dc430b8595000e086485a82ff1a1e280a003c617267a0c9c33188af000d0a9e03881fd10c2185ca869317054e3dd419b42a79c3e07f2151c21f005507fe10f80f883fb28cc0b281fd0c0e2d6a0fec1fd12a228a20fec5271456147c51241db97ba34520eac93f01f104760308241027e4f9c2be94d682331b2429390ff023a22d40ea868120561a741a483370a5a14ac7fd95691c9e04642d781fc83ab149c08e90ff116a43d44928349066e075467985dc823b149c87f86c90a3622e487a811d06920cdc0ea8cf325b5075629688370a561b2457281c5036303441cc87ef1f55047649288b90d92453c2e88349138255a459288f1068a2a3c08c40f981f2270c28f851b1392149c4e3407f823a01fc01589cb13a2273c18680f9138e146c4e1411d93a203e4355802b00fe272c9a282190c2a03e44e181610a3e0dbc8a689c881f301fc4e589c30c2200ac07c8a6b13a103e6361807f1396270c308802b01f227348a789c107e23f544e7861510b6068c4c089bc80ff01fc4e2811d13a219d490f81330d1e2054061875f043204a6182802a80ff01fc08e89d10cd627144e08b33102e149c4e38c2713850476a3c802b0cde04744e6807f0a4e271c4e1851b0c1e271426886a3138212dc83489cf0abe184c95381d500ed047605d807f80fe33cc03f89c9133a27140d89479138212ec08e802b0cde270c2618129139e4b3c7bd89cd081e32942f9412980fe51e44e089c9097600ac3378521023a04a20d8c60f1385047603f94791382272427789c480ff44b44e8802b1392030c10c807f138503e64e282a30aa619e4308866d1082165c4e4843d0a3e470c15389c70d46134469e8b0d0366076c9538f931f8e01dc1f980f905561f340ff90dd023a06c423042a78aa615c442284d32472411c1f58f51028a1f8c30c86210c461f5c7c8867f21ea24948938e3720f6112c2a18d3d192632048368c88854719fc2b885972056177429389c709a2211c83489cf0cf20a7633f852d0a361a8c36186110cda165c89c880d1f8e01dc1f586df05c6117423b84df09ce18e45bc86630426186430184531f22) (q (ReplayFast.packedGroup 6 0x6ee33f8b78835f12ac8ca85d51fe106868a090e321823b140d4418da15a139a065c0f9208a032c36586810d3200ac0c681370baa289c0d0948d13e506865d081671865063606586cb0d021a642e88a4681974114065818d28f2032a0c6c427005627cc52481bb148d050e015821f1475032e8228a27056e27cc11c8b3d0196108c82a8142819741144f982b70472063459e8a270342032c96f965d05a90686015904513e6063495c87630fc20adc1f585792562291a0c6c2b7208a27cc11c81d91356289c09982d905be0ba40d784e71ada0a2c6dc818d03163ad474181bd03410b7e2109055262106be0ec8a27135604cc16c9047056e41144f9823905be0ba47f681ae85d341145138b3d1a4906be51389ab02660b640d782e91ada139a0d7ca27135604cc16c90450d1649340d080e101c606bc1288e4b29e21c6c3e191d309f50ba60998e2f19590b7e82380d1019e09440658d251ada043c6ce8fbb09c10b66a1d92eb0122108cb2e84e3019e041c8f4842885ab384470984351c190ade5138b6d208a2e7c618816712223172151d43b04a74b7c27341f78aca16b47ec85fa83b30764365825303ee453c5b641f784a6076436589250bae175462e860d043e0d246188c5b0a3e1d845e88fcf064a0e1c47c81f71f21094e4928a2703b2411452485d1005627cc51a8167148d07662cb81d9124a177436586171f9d08c66548c0283db585c27341dba86e1ffa0ecc9250bae076490441bb84720b9433d8553043e1ebc3ed87e50ece1f9c3a5830b061e167caee825d03760adc31082d911b9076601590450c2a07645ce8b9117622e843d783490c361a6c4fb41d98c2a00ac0ec8c5f185e0d242ac861b0e9231620ecc5530f5e1f6c3f394831495060630a8fce8287381468d40cb885a344c21c84331e5503166548f770791022e065808b06d61ac43598fd103e2250c08a80c5124a19fc2a5811d02d9032e82384e7083a0dac35886b31fa2250c08a80c503e2138437681c31a2e01cc6df810f0bd2006433185fb0c020a0c06585dc822b2b8480340c580321acc0628fa106d61ac47e8894322760454acc92290682176208ac0c5022a186435886b31fa20dac0f8852706ce05844dd8f871482050c35980191f424672065c01906d61ac43598fd103e207b435d80cb0202043414b82710bee39e458a84e08287183c9c8825300e1045635886b31fa200644cc8947109503161b586b10d663f440f880c50146006408a85e1028648141f241438d621acc7e882830452162472b8b1503b240742d541158d621acc7e8836b128607c400c92011ae103161b586b10d663f440f885e323560d04038854b1f01021669887068033045410c86b10d663f441b581f106ce44440ed80c509ce13841f58063099e197c33384d509ae0b540f690ed0196050c66a8407030213143d88371068202148a7823100321c947e58ffc8033203c00c42318462279c5bd8b7120d22d92118caab0cde08c457b903f177108c6555876083030dac013833721ea00ac07c8a6914ca52344ff40c58d621acc7e8836b03e2152c35886b31fa2045402f801506d6250c0ed82a30302031441741818d661ac47e8824108ea0d9c0c0836b200e4f9c2c18e7919a61a1c013823083b71ac43598fd106ce11c208ac6b10d663f441b586ed128607c41b38115256e14a46bf8d17052e411c13c803319f1045616f811503b61ac43598fd106d61bb40f8836703da005408680211d210b7e35886b31fa20b561b59090822b1ac43598fd106d607c42a5811483ab34f4533411583b60d9c35886b31fa20dac4a186ed03e214d423982a3022a07b4086829723d609e401990ed05aa0d040ea42d5884e05848a7916505a70a9c07c42b1aa06279a0b5c66d15f104561b586b10d663f4415181db06ce250c0f8847302c214d48b6816b03da043414b91eb01f20a9c41d8d25022a227a118c36721ea3f9c69a8230854707c435882a28463303c5e08e95183d076e35886b31fa20dac37689430386345a0dfc1e709c24acc33388e519b247420b5c1bf21d233d2094ce311a2a2ce2042cda912a60a1a034c2b10d4201a404281292212030c10c86071a2a5102094c2b10d4201a404281290006410c30381db005504a603482b1025208c4350808505a605ac16a42d382521b1415886a100d202141a48fd1004e18142968e31210646044b182d285ab34545838e30856301a42e7911914c6000c094c0c30d8a43f4062406980d204a452a86a3010a0ac433a8e53147d0ac603489e7010a29f46194069810a18247ea83eb09ce04cc455806882971a1cadc82f3029612a41a0425f8d0e0d9ca0683932812072443b86c082531a2c094923907fe097c293910884bf48e48238f7302420fac099825f25b21f943b2852719f251040bb876d2341097e29385ce8253149c69b40858562149c12f81290a361aac04242d396b23562042ca3f146a155433a927907d6139c0998085083203e2168d04300e1097e094851b06f204a428d82b105a2097c06183ff243e0864099802b255e0c143b2881f0d1e19d43398b91128a3094629425f8252146c51d41298252098c52a92790d1e20543ee866b1026097c3ee88c3009e0fac2aa87f100d221ac51b88bb05d611fc8d8412985a22944131868f102a1d7c061821905a6487c099812885a7) (ReplayFast.packedGroup 6 0x49c27a916b2ae2185476d889b0bf6180430c826104662974127826717961a445cc42678fa2318a127c62917d908ce5f28bc30d222e420fec66309ae134c26a818d135e09fc01c412797361a3c40d87ed185a2e5409385a11621049e06f8c6317361a3c40f878b10261d9c40a876f172a2fa42f28c410496216c505405d83fa017406f812709e22872093c0df00ba049c119851f143908ce06f805d142d049e06f805d170a20541198be9024e2ed45a5860d1b2908ce06f805d170a2874119812785b6037c6318231102a1f1c0fe805d1436482c0938fb2846718440fe868b2a1e1a9401a41fd80ba037c50c405d83fa27cc0fe80df05b6318c127823106d250c44fb89f105b6318c0c682730c2a19d402e41fd849e0b6c11980df18c608c40158a390c22561459186110d4607f2119c2db01be093c1b4943118c608cc1398266846709b451a824f05b6056c136867701be318c11887432416207c3c5823316c109b633b80df05b6318c127823106d250c40c6861504e60172133c36906c2099c333895484cf0da41b082f9151108c61b494310461017630884b928d20b3c02e8a88849f1a2c01a826713e61a9412786110cee489c133824f0c2200acac28b1a84cf093c30882670d4a543c01581352b1d099e3458034849f093c51a8a05277a204c3b388150aa619cc63185e505b606141338b370c1a04d2133c76f0cd60dcc7db8ee111c21d546fe904d09a21c8c133424f946a281463186750d1e207c3c588130ece20543b785e513e2092e7db88e1122e202211bc26d015e14c4556423398c60b6c37d810384e618541b48e1d06ea1e1c4f682cf020602c417d86dd008e0dc4a5c423195aa13640bb82331c8e0d820c8c1910f8a41c2109cc2102c107ce015876d00a107ae15e802a83b7063411641af87ae4f9a0c6c0370c2a15b40d740a1814206320ecc615045a082c0d7c271031902cea7f80b3007106b69e9822c835708541c986c08347087c78041a1a86207ca0c6c5fd1f2e180206ec2ff0055032e01c9431027d00c6a1e865300610236a7d802a80b70fa475c403185fe036a012c025006248e487a808d0762016c0ef9494811b2444365803109be1354012808d229e130c15181aa811b063402d803109be139c09e836d256a3d1482286cb04624c74137818d00b600c426f84e7027a0db495a8f45208a1b2c118931d1f9e1354065808d01f206841409195107500c602d86cb124a00c42c28fce8063411401886cb01ba453c59e40dda08a00c48b580dc806343d402d86cb0062234c8a78ce310aa411487a80cb004a00c4365914f00b6234c0d186fd124a1a5467185c72ae20db40d686671cb239041eb92f92c2e063407c808d10760a4489983af293106b689583db126e06b20d1c05b00621b2c469914f19c6171c87a89250d2a4114ab8916b05fa44ac22a4031a1ea2494b0b8695031a016c82280cb06da023407c86cb006220ec1d7813705ba2e320c6c05b06da1b2c0c681a309be162c35a41a3831a016c365865f0d32161c7e7418d80b60db43658f61150e4a740c684df09ce197c3338fcf22de0a3c0d184a90341068e01281a3098606ae038918902d9068e365914f232a1b2c02d84df0cbe0db47e786672472068c1e69133095253d20d1c45324723fb20c6d0f5253a2a1c7b0805b06da1b2c031822d040e082410589250d2a39bc00d916f25ea1712059c209040e4054812405ba1ea411401280f90d96015c02d84d509a6055c05983bb07820ebc8e3949528fe3e442d98291246604dc14790e7229e0a8c861807109ba06ac58b8143134200ac0b389b08167009402d84d31c0e1b2c32f869909aa41140c688cd049602cc6a784e6831b009402d84d31c0e199c87a805720421b2c32f86992026135426b904501f2063410c93b721e6139c1b59233026e0fac9628c1d229e2e341d881a303b200aa0c6c6cb0196055c822957701f202cc0c6883a82af06bc8c440dd967a46ec12540b381964114abb80f90d96585c055883b167a234c8a791bb22d6092a055c4412311016e72c84e1027e137c365867f0d320474a6b914f28f2166c81640579f361de2012d0f50d96015c1de9233208a009487a805706921b2c425865f0d320ec41de81db014e177202bc349004a4114365854f0a563d3c26380d1020a071ca0386bf1096197c34c85dd0e0a559498340258d96015c2a7852b28f2009494e84c106d64e541478f1907990096109805b0d96015c065904521ea55dc82780f9004a41ac055883b07760ebc0ed80b281571b2c82280ab09cd009610981eb00b61b2c02b854f0982032c82290f52aee413c07c869908ae197c27080ab107600941d78157091d02ae1188d4f049d009606e80250155084e36580570a9e084c2fa85e883d70fe42738349048102ce87a852d046d016e36580570a9e0b54a9e83e080af51e40f581e9208a413c02b805b049e0084059828a80af1b2c15b805680b7411487a80cb01f2413c365957707820b6416f82b700560ef41d8883b26d208641428605026e139c7348f3d07d6014485a87250ec627e4531805b14c10b7e01b8023150e093c7f4883a85b30adc6a282d58d9606ba15bc1e921ea0f0482286cb019655dc82780f9042609046a7882f049e06bc41d425184a20394aa3405780ae139a0ecc72500a106f6ab28f770531))))) (q (q (q (ReplayFast.packedGroup 6 0x3c40a810b0c1a1dbc3f8922b02aa00ac0048d292b0a22a20aac0092b16279cac288be8237279c694891a8217205495887f10ede238c69489132b162644ac385ee801f042c08d800e8217064c44a800912661a84303892700d2420c8ba810a8237235c08d400f82aa20543b7800e8327055440a87f10ede0dbc08d80090126003c17988d7298224cc676826f24561fdc4978b1524a50556004868f0cea249a08dc8cb11de00240138193125e046c3b8800f124601940aa8928832700244778677004e025c04d82db0d1e248c40a876f0f8e003c44689290a361434268892682f700240a2c0690d25042e28e8232817b1b0c12f4009817a0024085814511be147444741459112042c36180bd001205140bd83672466219c88d8aab245615543f987df0f5e43fa0bdc8910a3a242a0a2c097013634a4145877302661f3427084cf0a1e21ba085c0bd012e026c08587cf0a1621ba085c88311121b0c91187750183030402840bd805602f4444800902f61b0c085819311fa0d9c0a24193832e042c0cd81930e5240bc9f0419b817a222400485270cfe1b0c0cd8a0b11ee0d9ca06940907260bcc46b81790a26060c13581ab1fa616e45c6419b91121b0c0cb80bd0a42220c9118050832f02f444480091122149c36183671132051635a826d110502f6004883d017a042e2938874817b02f40c9872721460306694802a817b05ec42e400d8cda4832004c00d0a4e00244ad80c10126026c04a8979017a146c3e587ad0fea05144cd94bd04e606344ca810b0c2202c424683f1151225020a2c009030a3f9c006922b20e62652085c0bd206600244ad851b0d46025404c8c8320310306004891f0012003414887730f9a02f42938978817b002404b809b12d2134415b400d80122634474800d12f203043e78775017a34a448f40bd801202f447d88e9131a00344bc85190d4619bc06087cd1056235c62740c1812e43744b4400d801202f447d800d182a247a006c00911d219bc4c686a5001a34a205ec00911d200244c680bd0a3e256a05ec0090cde02f44cd86a112b6182c90d40bd801202f448f82e5297a22344ca89790d46216c3fb867b0c1a3f1c69e8ff9099e4f9205ec00902f624d433780970d4a0dccabe800d92b6428c0a2400982f6002408580bd001a025c04a8099018207240e783531b124cfc7c840c1817a042c006947d0cfe0d4c3b5925b1f8a00cc3348533012a026c04c8dbd01ca12bc255879f01821fda085c0bd001a042c33f84a7288e11bc139819706aa35ba0cbc375297a2d549738cc88217003404a80bd013602646de835306ae5262060d1f1049a36d205ec00d06de02f40bb888d06a606a49819419247102f6006836f017902fe09e8c04817b134c33f86c310ce08546b7823b211100361b780970136026400686c3017a02fc35a88670512220c2458e87093a129c7b98e891dd63a1409984830516240a05fc6c3001a0dbc04b809b01323f444338289288e3a1a05ec093001a1b0c05e80af06de14c497c82890a5e0d7c1ca80e6817b024c1b780b1015e02d4361809701360264a238e8705123f4205ad21504e60bec1af8397008d003e47e8d2911950036361819703360dbc87286b50512003427390472805003604d80991d763d344418539208e252c28d896a801306140bd80b5001a02f404b809b013214d4364836f26d2003c14480bf1d0e066c0cb8e151d76093c2a784270012075c691872f089a1c349308f48817f55a428893ff09bd003eab4800f211200462939446801f025404d81e106a60dbcab49369050a36b41408dc10d9214d40c281c90022372c0078dcd017e10fc6d281e70a9617ac6ea86371bb502fe04d809504aa096c6da8cb50c4e3762007c3530392025404d8dd70a6a06140078db523d605cc05f8da50a56153c21f8d7304b6042c65a40bf816a030405e80bf013602542a591d51baa360421790aa801f14d40c2809b012a0954007843f1b4900461c082c324960d5c3418f2c801f0d4c0e48011001e026c04a81e70a9617ac6ea8ddb085e386a0f0c36f2ad24da41428281001e025c04a93ab057a362c0d48d851b2207840f3823f23d6361c12a85eb27fe365c6cc8dfb1b1d08fe0f3826b047d0af6ab482bd02ee511a15ed5690a2a4cc49c5876a849f065cab3852b114105ee012817b22aa093a0bdc17b1146220c291895a82f7093c0bd94b7133505ee474817b05aa265491587f90eea34a415e42d5a426093a15ec387123d05ee474824f012e026c293897912d213440bd891f1a521dcc3e682b78a1a146c4ad417b812605ec47d82a38d0e0bcc254417b849e4d0c0bd42919a5223a2145d2191a5109b6290851f112d093e127887484cf16bca71424fa01e220c28f8864846724a4293892c824f15c402e812700e208cc28f88ac846715c402e80df18c60b6c872836f286207f426f916b2ae208cc093861107d6356c30a8b9b14161a3c40a881f0fba1dbc3c5857b0432093c5ff8ebd1759093e093857100ba037c63182db21ca0dbca1881fd09be45acab8823300e22e6c34788150fba4b542a886852599049e16d805d18c6037c2b8836f21ca50c40fe84df2ae245ac119812700e108ce1198cf71f6a0dd2119c2730c2a221c35c85fe824f0b6c63180df06de50c40fe8e5905b6017406f857118c60dbca1881fd09be) (ReplayFast.packedGroup 6 0xb9c17280da809b43d401286c3229e01340cc8336809b01340128afd0cde2bd43528b0f03662c8c08c80fe809b0094361914f28f2042c6368bf7043e0134a3688c318e643947828abc82170094361914f021651e4528410ba6aa4ec417382e528da036e5db8199170d031663281b3186d02de12e90b504060acc1c1873f048502b6343867f0679025633f8687067a4ac404a86c70d0a1a1c06283cb0cfe176c8a2936a812b025429386c70d0a1a1c06280010cfe198405b932f1f9e181406d80df015a2e745bf86a52a1e2e5a06dca6717662bac59f9027170102de04a86c70d0a1a1c062800107920f2c33f80b717662bac59f821f0d6a176c1478ef4816f149c0e886870d0a037c0568b9d21e2150204ac6c70d0a1a1c06283cb0cfe02548a280b70bb64dac03280df13f102dea038094815b31dc59682391755025636383cb0d0a1a1c06286870d0a02b406f80b72562025462e40b78d0e02b406f80b725621a1404a8c6c816f1a1c05680df03a21a1467492b1012a31da056c67f0d0a299c9588095a046025204cc67f0d0a197430b859323364cf204ac67f0d0a176c35d81c0812746ec556407f8a5a3de41c48d1d2492071c2f5405780ca297c015866f00fe29a4520860b0a3e1a8435687650126134c04a845d0a2e411c02b813323ba07ca04ac06514be290403f8a690d4200ac337809321aa36aa049c07f012a29a2032c07f0a4e02dc52b8a41012626dc291806514461b34534888b280e29942aa8099149a13440a4906914cd026600183f120b2425c7a8409380ca0d245114089859e021a03fc099043200ac044805105ce4b5c03f8a650c262904049860f0056022402886a51b41026604c8a5f00ca52dc511409980fe299404c89b70056022402886a50cde1484520809b8972183c1f283eb1b564794953408980fe29940328089144501fe0328a23013201fc01a83871c7d01fe04d89ff013226dc0328a230d8e01fc31486850d820dc4520802b0a4602b452f852714ae0b1c52640ad8a461a94306866f097240f494f800d030e1dd4abe407f8056026c4ff82e500fd026e0328a23005655bcac58a6700a20b9c9aa89d080ff299c9aa807e813301941108a22812f0e1c1b6830304e62d54057835f039246f2049c0651446148c28f89b70396297a032c09314d2019404aca570d4600ac3378a411dee4064819883f1499024e4e880651dee00ac3378a570d46290430787d910061ab43c58093006a0b5c85c863b06e2136a049c0651dee2904015809314ca184409587608127019477b8a410056025410c8092812b184c2af8ef7148200ac1f2830907d6000c3078d951625024e307876080cb149c52f802b0cde290428f806514d21a8430586ad0eca2904534860b0a4e024c0154065812e00d404a806514c9025e2938a5f0056411c0998a410a3e183c94f4095948218442938a5f0a3e0e7c0158571012a134c04b84e102664a7c01a82310df9025e52086110a4e297c28f802b0ae202548238057026633e40919215253e014204aca650cda29a43048a5f1482147c35086ad0eca024e5208a5f0a3e29a4526812d09a6411c91c8f731cb204cc090813f02ee07ca007c80f01b50026007800901362054085868f0cea025404b809911ae241c45b896102aa2362007c0950c26002404d881502161a3c33987f70aca19c404991cd1f4209c400785d302ba02b431589bf08dd003e004809b102a1a3c5ab80950012026c40a800f0d1e19cc3fb86290cea1e0c09890cb06e242e445b41318012026c40a869309ea1a3c33a895e8217026c40a810a8137025409888d70136042e004810b0d1d04c604d876f00121a3c33a88d91a52241a04dc02b01361dbc69480090ebe02540498903028a0bfc9dd82e311d65654098855f018649641148c9b0d0e19a20a2c76f1a52026c0048219018604c410f88a8813702543af800906ce1854049809b111a1ad40b0821927aa0bfc171921502f2444c35b8aee8137003c40f878b0ebe025404d82190f0e199c1718665060207747be409b812a1d7c004811b0f8e0bfc32b86590c9e456c04b809b0335046e42f821905fe0b8c060c0650b4502560bd88150182046c4ab86110012003c1cf8027012e026c04a80990fba1dbc3d5814507d6356c2ba848d0fee154432b851b0d120d2c4ba8919123505163e384df0236255c04b809b099e134c4ba851b0a19046e060800924561fcc40b8144818303043fb817b102a1dbc0048099032e418408d419781821fdc0bd88150f56002404c906111ce0d9c8a689892206255a060c17b102a1fc43e3876f0012003c1cf8027012e026c04c80c1132204c417986070be2065c32a819b8a1e25ba060c76f0012003c1cf80270126066c06082f324a60a8417994c11f360d8a0cdc76f0012003c1cf8027072603020cbc17b102a1fc4004800f073e009c343809b0132134c73792530aa2264430385f083271a8422f410b83260022007c009001e042c0c9c6770cea23ca085c00902161a3a007c0090216003c0a2956f0d1e19cc3fb4155843e40ea098c8e31a52244a085c815001e002408580df02621b1c473900c82631fc404d80990bca1a8430385f1026217bc32a86570fee186400480df0f8e1dbc04b809b01321b1c34286c106e20e1c287834d1216244c29390fd141601a48ba88908217)) (q (ReplayFast.packedGroup 6 0x2dac091810282131a3c349800d00d219d4327867102121b1408c956f158a0dc41c9812317de2f3c58e886721721b8c1604123958a14ac29386291332078c18f846e8233003434791810212149c13186730cea19ac061821902be309c61841098d1e1a4c339867502123a9c62d4109801a1a4c88481038d2601a4035942e801b1a4c034868f0ce619d4306800d16da216c34786750d2601a446d864d0cd62d14a2087ef0a5a149c131808923ee14fc541400d8d2601a4081885b0c1a56143498069020618a46fc85650d1e19d432786490c962bcc7c6905304c200341808133294628b45c4904704fe43fa006c7630eba1d943f090a3001a3d448c383eb06e2432c273923909be34844ae41038c1a1a3c33986752b0a2c7a07fc22b018503b627a947681b7345432486532141002600486ce8193002406440bba512093205bc52b1b9d025e7ab81bc80ff158c1f294ee80fb03b4097407b800e294405d867f0d8600944788013084e464450d8a531486103c03d8b6f10e202140b7956680f7004c4e382d7005619bc438852d0a6a1b0c33f84271ec6327441b8b4f1ca228dc693860f0b960fdc03d807d1eb63b4420283fd0afa385c75c912a800f00ac0098871000e286c08489f5146e059c4e340078056001c16b89c6800f004c51b8007043e271a02ec2d715ad010e01288f0807f070c0434013809a00ac01f80130086017403f80c30432025c0b28c17180e183c28f8d14812f185c1b380c314b608ac1148097297a009c3438393281235941358195049a012a04bc0c304324abc04b8b9317462e1c571860f01b5025e1b38341104d01fe015801300ba01346a1807f02ca2f8c60b81b9180e0b5c3bb407f8186086403f868f102a206c3af86df216a282c5db8af518362f1203fd533048d017601582630d8a017403f90fd0186086413180970133569c14340978d1e20543af90b515262f645dd8bc480ff2ef4173868f102a1d7c5ee82fe80bb185c8b04043809a00fc009802b00e2010c02e807f06ce1b1443388250296009a03fc05d104a0dbc30686c510ce009c296807f256a468c0d38ae5011233640d8407f8d8a0dbc433802700d2098c0e881e700fe04cc8748fa5012e24341b88ae519b23eaa03fc6c506de219c01384e725660fac03f8cd91ab62f5a04bcfa5074a2eda044c0d101a6393a02ec26317ea017435386a91eda521c46b8ba5255e1e1410c810302c101764b8805d17aa30dc307807f1556084a03fc6c506de09fc87280691512009c67280330a5a04cc13b8153057214ac0df405d86ce25c41318c370c1e01741df802680bb0d9c362852d281238c4135852b038a2aaa021c04d002600ac6a1805d17ea319403f8c3727f2183c0449487018a50f416b80428113183c46b8ba503fe4174957407f98ca3db46288c370c1e543a02ec071009a004c015860d00ba01fc044809711ae22ac49d83eb0266243441281fd09c9025e04b95d900d23f0204bc11700b90226038805d00fe2f4c46b806901121a4c40a87dd1d25022601595910446017404480690d2620543f88bd30a3e0d9ca04826117e24fea044c60d0056098c505868f06ce235ca0488152b2231a4a2982610fe20494111855524f217c423f8bf080ff18340159585164600ac30695850d4a010c4b38fc0808713c458c401380560134009803504c60b9c34788150ebe0bfc10c802c802700ac026838721a6025c009807f01be067c8468043050e31ba021c26300d21a3440a80df050e2aec5dd8c36802701340cf838721a6025c1b580130086198436880890132402c04340998d0e037c34282cf04f6026407f8c6d174a46a463740898cc23bbc299404380260e1c86986c70d8212bc0448f3500860724ad84089870e1b1c4678086808709ec0b04013870e434c1b586c700861b042578013237606247b881c92a2e00b2009c3870d8e1b0425790d30546025c0094043870e434c15180df012e2a5c36386610cba1a14368902100d209840b9804318de177c63640439b4e099201fc02b009a25ec60f803f02322f6c1c3812d152e010c32f8ac28087048c1c380b7025a2a5c6358c750c0e1b1c4bd86c10c3212bc61e8c45097202243ee81311022439c59588f92626010c63841318d8e25ec1c382a3059502263e988030a860744044863e825b048c63580b718ea181ca1186c71a862b04564959d0d5a1fa43b2825f17520b94595837729060bfc6388a6704321642091c07f17520b940984119809a00ac60f8119025a048a098c36b12f60a1c6388f1114ce4d54595412d869226ea091c0b718ea181ca11929f02660dac4bd828709ce31c478883eb03a90466026802b183e02dca118c750c0e350c62286d70fbe0b9c3b08ff90432046463893131655046630b8118816f25ec0918c71012e3e1ca5b8c45028d025e1c380971c7d00fe0268c1f005600fc05b412b8ebe046a01fc03f12f60a1c085ca871cd2076201fcb2b0c2a0c24638803f0256042a01fc03f1e1e299c42d8f86816f013460f802b18ea048c638812d17f62cac16b8ec9291a4c4c30d87e50f161d2c3b2935f217206d405b412d809a00ac60f8123027104ae1b789ba824725ec1434119826628f2085d14d188903fe59490d9164d036e16b81fe809b28a4015804d28f208f2026c0250d86453ca3c804d138e0b5c5fb8bf526aa) (q (ReplayFast.packedGroup 6 0x74c25d84f509990126009802b05ca04dc0608c7118d618340e984bb222e0b3c42d8e1d0092299a09bcc131655027605e8a8b013a0304560409d817a2a2c53a8137150a04e454d800715764b3c55e809d06e2220209bc139153629d45458abf002e2af40038159157502f63438393026e0bcc05e814718d502f609b80bd10460e4c0a281491a86064c4a48c7482931a1c1c982f3028f3e44578827d015206642dc8182828b1f4c00984bb11ae051453a81d30a850516401878309760b5c9af864303a6181c55f40bd827202f45fd4137827219ac006881511ae04dc0a38a9d03262fe209bc66b0272003440a88d706ce00ac0a28c6919da04dc098895c828f01a4009800d103a1f5c40a866b0976051c355947512b9051e0c9854703a62afa0a2c19318d104e601280b4826f319c0818c648263087c86f40c182c20864957802a80770bcc06083e702f22594202803b244904a61b382f30d0e0d44a0440ff8c1a0b5c86f8f0f0f06200c8c68642815f02bc058894905e60e3c90a905f02e6226a06dc0ff0d0e030c08182290bc2326c2b08c0a816b00fc02b409b8cde183c610809a813b19ec85c90412071011e957813101b500061b480870bca061401f868b0c2a52f4446827310b6011c684829f252e176c19c8a871e8e372400082ad0402441c69d805503b1011e1b4809d015e02c405a817302e2011a071c02b141655fc6ca40df86de0a6c11b814c818f30343ec40a591ae14b429380890fdd02567ae90b5242d024e20e8998810f00fc013404b85e6092201fd2b10d8e00fc1b6804b03be0e341e580932469012e02580870a66024c0438095014a031c03481d101be012c36380a70d0a1a4c40a881d0fe21f5c0718c65187e31e4a2c8c7681c71e8c51d40c7812a024c540803e814f12bc36040a5844200fa04ac03f0d8e06041c3803f0126021c0348693102a037c1b6804b0d8e4b1404a8e8b0ebe3db4410813303de07aa04ac0870126037c02580a5012a20548848692812b36a43d5802b012a2abc6ca409594162f545ef89731791021e049803f06da012c34586c710fa07a404a852b1e6a021c4cb83cc812b0e348464093807e34741c4809310fa24e45df4093807e0e24343836d00961b1c24288cf005a07248b781a880e3058410c875f0cd61f6445290b51e7d00fea5d803f0126037c025888500d20dac0384093807e024c0258d04807f024c01f804b0d161b1c296817f012a1a1c68e83891ef22e3487380690bb60b140688161276e20bc0b44095807e012c04a4093807e012c0498389012b037c5558e8b014d024e049816080e3012c038842700261a8c36380df1d16260a049c6c701260dac03491bb0d0a00fc0259075018e037c5558094818f1b1c03486c1007e012c7df813704321a4c40a875f1ace046417180dc81271a1436386c106d6031c0498632818f4afc94e8aa713d9024e34286c70d8218c402581c70a6500fe3638365070e012c049868502523fbc360825f007e186406f8e8b059e4b1440c409386ca0e1c71f804b018d01c6038804b01260dac1c38e3f018f031c33090210da2058413d803f0349031e3638d6b221902567b692c5287901c602580711ef2037c5558093175e029c04a94b72731029e7b6898a80e3024c675807102c2029cacc8a8726123cbc48740a7894644ea038c6c706d6031c04980e30c6a12b40538ceb00e2058409c8fe10ff9038e071862d02c204e494e8f3482730dac36386bf0799038e05386c706d6031c0498ceb0096033c0718635250205840c68703028e08b2053c6c706d6029c063c2bf018d029e25180930c6a52dc261409582c208647b681392879024e049852b23761a14675804b0d8e0dac094814501be025455586c10ace05240538939079e41fc0b0414981be3db43358915255218f44b8889d00d2105a0a2c36b071214b40e380e7257e2a9c80740958096037c5558094825314ac8dd83872b66071c8f64095809618a406f94871b52058410c81288127012c04a80df110a05141c386c701be0dac0258f6d012601c20a2c6c700e21a1404a80df009622143608629290e0dac049d2c501250256675807100961b1c1c48f792ade02541c88fbf028a1704a4087d5223a04da0a2c04b19d60e44ab78389237601c488e8fbf154204dea708050812b34740259010812750f427a91208097024c02592b10d8e05847b08a872af204dc0c7409386da4adc11085310a5e4ac4293868b0d8e3cd40a281e51e32039c04980950596155c16485db02ea00b4264846b22522a1cae88eb9028f018c487414586da1b1c5844139914a4d1c098c60f172d012e1c3894d11820d9434586c7012a04c4360833d05e633742df804a8263025438b412f8c1e036a096c68b181104963af86a5216a2482091c6a3237104661cd814f1fa504266ef8df31982151421989c08207040c2ae868905e619a4adc8b15045215a2081c02b001a20543af80c3043242d408181092b4e264c48e8905112601a441c4109818608a410c802b001a20543af81188207030c10c802b001a20543af82290212569c0fe8102821354cc1b780c3045200ac00688150ebe086485a881b0dbe485c0848119962a040e2ae86891eea040c334410991fe241495f84b7059e190a081c66705c62424272400d8d1e1a4c33886750ce601a4006810916da) (ReplayFast.packedGroup 6 0x1fc7c88e6d05560f94014811d01f20f1441d89aa80ff149c7df85dd2536001c35f807f0126047410a8109099e01f604589b480eb19fc364807d214e027435f80750e0a06aa04ec67f1f2216942d783b280fb149c17a8311041e2b1498d4043a1ea009406980d12a96004414b8987066e01f402186170c2a02748278003022a05b204ec9250cfe1b240cc85dd0faa2e0a021d54b01a2261c008807d21ea009419b82970cfe010c04d8ae51705026e001919102d9022e4d990691351010e82780030a562494293867f02da16b40fb85a70b6a3e4438283210cd10046aa5802521ea14b4295809b01a2010c8a080108087336419b40118d92552c295852d0136022c33f804321ca004405890fd124a43d401285dd013a111402dc38500b60cda04ec6c9011643f4aa5867f008624942ee90f5004a2e0c57283368087022c1b7954b0a4e19fc296852b013603446e790f5004a010c9f1833680871b2404580b121ca43f4aa5867f0a5a14ac04d80d1124a02742ee838500862b940d8409d8cfe413c66c8f848137345c07381052acd022eaa5852b004a1b2404581052c8e026a02dc05b0361026e296852b0d920094045810501ce149c763867f124a450487a868b0a6a000c2eb8337229e11143f78557070a0b24169408ba0c6153a03ec0430a5a1b242a7867f0a4e249403e8003229e066429a841d011620dc14b929b000611042eb9617004a1a2c0e880032a960fac00386a308022b9400c82a7066606340b590ff15620dc45c482a907ba04cc50c8a6f0321022e00189250bae149c364841d0cfe453c14b929b0882585c296868b0a6a219c1c282d280fb010c29685270cfe01f41c98af106ce06647c88fbb009501f649296170a4e19fc296852b052e373c08984270a56149c33f852d1b9e0344364807d04f245ac00c923280fb109c364808b10cd01ee1ed93e680cb149c003402780ca0df401f868b067e01f401380872b4e01ec0328003045608a458a809b203a04b42c485e10b6234ca04dd5a7171101f6032800309e600ac10c811e80f7009c043855f2b4e019411481fd20ce137a032c0c3004d013616d94c3024d009e01f8001024e013416d4001807e287c4fc803f0d16009c33b806500024e643468691102609843b388e1045e231c19f80d8800301949cc86770d1a03040008a0b14ee2f22032c03f01820136a618026806b0ff42028eb8802f02bc1ba4013843e03fa003c013002e001c36190fd14a1004e0268057002e030c05a836f0c2e296c01a80270026109c06d85831b1901360268057016a00d4013800d102a1f7400989e716e252c45b0404d80ae02d401a8027001a20543ee8013009a2fd45fc94b117cd013602b8013002e02d401a8027001a20543ee804d18de25dc61d896d1ffe31a402e8c72809b015c01a8017002602d4013800d10361fb4303804d12e231444278c6d00ba319407682d7164901762968cd9022e0222026c60700ae004c05a8035004e003440a87dd2b0a52c4587403580ae00d402e804d15c6304c56b404d80ae017401a80b500ca2e1c9b288150ebe015c00b94bd01860864026406580ae017401a80c30432019433b92af063608bc11c81e316e5019600b8057018608643098b3b02be20141b7914d1726306c5d1405d80ae00d402e81272986005a02ec035164a2e9402b9365103e1e2c4098767102a1dbc33b80b517ea179402e8bd50dc2092a02ec0170002015a01ac017016a0dbc8f1805d00ae003440f878b0cd600d45fa8b2505ae0e8c1b889491eda029411e80c4806b005c02b800d102a1d7ca5e80c3043200d4026c0b5169a42d45db403580ae003440a875f0186086402682d70069013656b90b515e900d602b800d10361b7c01a8b610c1e013201ac0570186086400688150ebe42d401a405d8ae201742f180b5002e0dbc8f181fd002e0dbc2b880b5068244d469d80031f1630a49b3405d884e004a026d23d0025005e026801700f60192026c02b135a058410c8a370a4604ba024c3670165005e00b81391435005e5278017150a2da400984bb09de01744164017802e293c4d6866f0a42074c024801309760134416854705ae1f4c0c98af5164a2ca4352809b161d013625d84ef1632074c2908c8f0f121f5c2a14049800e19bc00984bb05b62f6c30681d3222e14843528fdf0e9d005e024811b00fa2c8c00b800718c9005e09c8bf3005601349dd821910be09d4634801718cd013609c8bf30ec61d7c36f878321720dc47c8804d0c32380c61a407d82720124003809d17ea2bf400986c3023602f4a4985d117ee01f44218bf8813b01240098427000e027405e8139026e165c09585dd292504ae04e8013028a14840e9812b0cde064c52a809d0236004c0a2852103a604ac3af93bb0432217a0a2c1d315ae0b5c1fb8b60826f04dc5b892cf16e504de0e985210cde04ac0c98a53026e216c637413782720562095c7d3002612ec2a1411b813a02f409c8b3b170e21fc5d18ae30cde323c3c1875f032604c45d3811b1749012604e80bd027204dc024814516762e1c5d18ba9191e0b6c3c1812b174905160608137009204e404e8bfb16ea31ac64787830ebe04c408d8c70826f04e46a1809d017a009ca118c7517f631ac30380131f3213bc62b4049813a02f409c804917f603045c340498026012443f8ba31752)))) (q (q (ReplayFast.packedGroup 6 0x1340068817002e134c02e405b89a613543318615014207f200bc017009b0134631404f8c2a0a6407b829e802f003440a875f0fba002400b805b0266137c1f592d9009e368a02ec235000d016e00b805d00d2003440a87dd0012184427283eb25b2368c4f3864b0ca2087c9d6851f0a360194598401789c2016c0b0836f0c2a27b400b800d102a1d7c09981f280bb0024308806910a1016e0048611001a20543ee82190aee195c3af80dc809f195c1574009807e0022016c1ad0059002616d836f0012318c1df81268013003440a87dd0012199c171804f00b6279c4c292d880b7003440a875f0fba04c4180813306461392027c00d102e20541b7860d0cd618548a6804f000e048c01581311621013e1b78615229a50c4872800905ee0bd43328667001a206c36f8571035a037c16794f92262566c14a8619017d002600688150ebe1f7440b836f00c619ac004804f2862016c0fe86870cd215442b5856d1ea20fac272813d0276032a02dc60d179a310c343812313ce001c3b684d31cde04cc02d404f80120dbc031860d0d16013cac8821900ce01dc5e681350a4e0174626407780120dbc027959104320294033c9590c2a27b2027c9e711aa0292004c00d10361fb440a87dd1026018c306866b0d42155446192d9009e019c03b8b4311aa23445af85270cea001c02f84d119b2196c5b382ef05e2002203bc00d102a1f7446192d9009e0fac2aa86a110361fb43af881300c619ac10e937500ee24045e189050a4e19d402f865b19b20bac5e58009909e186c0044077801a20543af88130d16183445d876d026a19d40998c31128a489402e4067801a2054335819307d601dc0158813102a19ac0338675117501de1f5923917a5019e40a875f102e2f0c616876d024604cc912800680c71a2c031806e8013019c00440638c2a0d9c8a688d7024d017e067808880b715447398f50809719d447a404980c645f2021c6070bca4e440218c6118b230bc006851f018e2052021c6070d4217940218b65189630fc5e4806919ca479c099904727f1010e30386a10bca010c505802b18f60b9c03486752422412c9ef8aae8087181c35085e5272212e428f8043214a01a45f0929f105604cc3e6904718f9011601d84b915e2056c9c38007182a0e449c8950f159a21ca021c60b0d42543c5be403b87262bc41b386870d8606647c8825f0a26012a014c03f022d006e09485832b721a1c09483931b1a02a200cd5b9007604a2008c3d70155002e364801122de004487a8925003600647c8800b253a19fc83f91d90a562a1c01480431846009416182cd066d010e6f6822d1fee1c142ee402988963cba00dc0110d9243f449285890456005200cc00b00222494364801911a651e42c492330506006c8c7851109bd006e25187bf0c69006635f800b0a5a006449280111ace186425880250a4e001c35186c9150e3d840a9801b000617743148c1d1b5201240be84df099e199c262931909ce04cc0218da90432149c00386a30052147402289e7245a27f2022c04500b61554764832f1695016e5e48cc716c9011628e80448053149c003802900b6146c022405b93ce2b2c0b389fc80532a640148a9080930dbc97486b515da0a1479e4045a2a2118c3228076803714b400890f5124a002c5438e55253a0094293867f0d92453c611844b0b8618bc00d805f00b500a631c82d710060a4c3af8373060a29fa00dc00b124a112c27340198a96002e005801100322a1c364815680331b2446994792321002e0148011124a009433f86c900ea018c2c4929d150e08b47fb820b2ace002c213801b22de01cc2ee400b805201d40088063124a162454395670cfe08b410282070412082c7b0929d07d614b410c8527000e1b24001914f03b62b7c00d883722de14ac042804502fa0124005801900fa337c6a48d511a3233c469584e9092e347c0db80ef11b901f603a83eb23fe01fc6db8dc31baa096403e407f80fe3a7c10b8e2880ff01d41f5807d00fe09647858e811e62393415281b7092e13a4380407f9c32085c746407d9b5243fc15894510ec22bda00ccfa71bba3a847158d830a06062c154400b802243d4492802900ea162494e8063045a08241038a870006082c33f801b0d9245bc02295670a560214012852703b62b7c8a782050032002a022c36f130e421c410400b8a6a01147c483370dda0c1c31a8dc509123d347b2800b1e6d011665c8ccf00fa354a00cc02900ea004403189250b122a1cab3822d040a081c104820b03f23d8494e852d0a4e001c33f86c90d1614d40ed8adf003620dc8b7852b1e06021400c818502fa13fc3de87c1213a1bac02291ff1945011603f8045196232ac6578db102c6436a022c18b008a1224677407f800a32fc6658cc5198632f407881b702c61244206407d808a122200cc8370a4e004487a81db0d92000c8a7867f045a3fdc2678209253a00940038337003206c4453807c80eb05b42298002805300444929129211e559a008c0110052044408695668053004414e802505c1004633f8011052e00a4293852d016d00a63648b490051010e87f816b254d00a602184c10022552c49290f5004a034c06780d1052e149c19b80750332393c02184c1124a004414b80d1019e034c87a8025066e01d42ee8e0503324a6c183810f01d2149c33f86c91f7e) (ReplayFast.packedGroup 6 0x4e44d2405582722872020c139144100f62e8800c80631754006401d82720cda008c00500f2007400880f9006204e40348cd300fa00f471b403180e23c02008c01d002201e400280691ed600c4761803d89ba116a018c01d000a01dc03480790626116c006868309ba0f6c92985bb0b9100760068011000a01a42eb85d5003a01dc018902925363d7c18a803d1e863d6413e829700a20164a67403d827201e45b782bb1d86093426e803700c500c6006813900d2175434a8f1316de00c403c866709ba0192018c00d027201a403b802b01f23c4c86883070bae1a5471b8edd043e287c01e9095006100f674791168063003472680690d2a175c71b8edd00823ce407980310dca1c44aea806f1e61009e1288b352a990076015801d04ae0044a63800d0272175c0138b510c85009e00686410c320c143af878328d642e200ec139001a17542eb8011003a009c2e687831006190c320860d0c322bfca3583a2804f2b7456d860d291249ea00ec13900d201040fd801d0e6e1ce483b86e7010602e48ac401d83f6010411381fb00820894006860d0022190c401875f100a01a42ea869500f23f9418083eb05c62e0a008c01104b203e2008c00500220034a3c806920522a1c03c8f3b0d2a1a5c71b81571669004600680f5000a03e412d8f011dba175494d8ee5054a007401b83f90021007600685d500d21a540138e5909be5534828801d08820c1c18c82670242391477e821b1ced009e03c8023a32a2cd200ed05101750046006807900d2096c7808edd0d2a17541268f5f00ea0394a3d4005801a249409c800d0046001400884e70882388c00e8a1901f20b5c70c829d2261008e00884e70882388c2278ccd1c5600f4075806b003b138426b8e2b09d243b46f340119c5a38ac00e80111c4600a4b0b8ccc802338b4008801d9c5638840138ccd011e01fc70c8e2d1c5638840138ccd25d6001400e8e230c4e38446428c870046015470483c700d901fe09c8e211c5a38ac0138ccd003a388c414802316de401a03ed479001901de09c833700d101c679d825704aa355c8df8f6a80df110426f406b806249b40004069a1ea0032033d5130019000e0018d9a80cb51ec03a4025801a00940f8828c80c7109403a400b80160032023c09f008d017e26a84de80bb029c8ef405b81a6033c8ef405780523b32027cd0119fe000c67e403b809e002c01d404f822e0544006404da8ae001a025c6871815011e0518006808b1b0ca3f8b8d01c2477a021c3f9098500fe00484e0807312848ef4031884e0202000c4270001000e2178002805b10c400140298866000a013c439000500762158002803710ec00140198a021daa003c517000d005e2ea9188801f002c2b94001800213f2006c00100ad002626980068003000401f8017001e03e4345861506de3f448f18009004e0ce404b81fd12aa00642ed8bc7035a3e3435b8ff6801300040068009001e00fc1b791e300360b4400b868b0682036200dc6150d16157c06d400d80020dbc007803f23c607f4006801987fe137a006c001001e00fc1b7868b068218548a680170012176c8848f8a8003003400780010abe569c30a868b01b6009a006c00f0132000600c800d10361b7c40a875f001e235c000803f005603e400481610432023485a802c80330004060802b001243c400c81608003003c00485270036000408581608037003c30a914d06ce149c003802b001a205440b875f02c2406c00e40198432011a00bc00f0c2a005c0048019000229c48da90c9088248e40fb4019801e1594344801b0cce006456286290d8a149c3e487b90c2a07da00ec0090cd62f2479f90d68033006c179801d001a205400b800901c6003c954861505ee0bd4171866710361b7c07c803f230a3e841308019005a1a940148070805b2f2460d8bb880531dbc3af866b0d4a0d2c3ec815b114a2b643b68edb0659007600d82f705ea0bcc1718667001a20543b78017001e159400493d9155e421401681ad06de013c13091990696056c56c401b801e4aa42b286890cd2135c73784d500b6063401c81611f7237b200cc28306de058200bc103004e01ac007c019001e005c043803f01f21a2c00e836f00361b1496280290a4e001c043800d102e204c004866b00be435c66c8bc918922d946178c470095006e034803f0012021c006881f0f16206c36f83070d1631e45fe897d0c0e0b5c9af9475217218ec0da80fb0c3a187c064877b07060d0c0214019801e005c043800d102a0024335801918f24f640c94019801e1a2c01f8087001a2054293806f001219ac6d48aab018d003e00d816104320064293800e8033021c081801b02c2086400b800d102a1d7c01f868b00320232007c0070d4601a4043800d102a1d7c345866b0052025400790b515461f6200dc017010e00c400d80c280630bcc1c995b9243a05cc57d81288037086400688150ebe464c0464017810e003440a875f007e1a2c03480170206030c10c8019012a006c043800d102e1a1c3358123000e21e491c401b810e003440a875f012a14d43358125152a00c200cc22905e656e41b3801906b6006a00bc0690a6a021c01f80f900121a2c00b8c010086300430386a117de14d40228bea802f021c0348017001a2054004866b0326298a00bc00d103e1e2c9af86ab0a7651d2004c66b0012)) (q (ReplayFast.packedGroup 5 0x99c16485af1ace41445c680210062137400483e5003a020c06790c109922cd2018c06900d6021418a807904ce4144018800f1f8a16bc03782c9171a0844106808b001600fc273808d0d663974300403180d2021418a807900d6099c1068d671a9e00fc273801d019e025c9018296805f01a40358317039a0072016c36f011100a60538092804301a418a953100f10076005806f00b9006e01580511d1e4a7a002c0052876094c002c00b004200dc01780771d7201ac0698005083e00cc261807522d6259402d912b007d0016002800b0985001603b8021006e00bc75c80331d62019400280d3019e34b49ab86688023013c00d802d1d9d0016080810f020e00140088075003a352c03b401d89ba01ca008c0d32c010016042800b00de177487e8062800700a40018d0c800300140348001015a01bc018801d00e2028400884dd1bca011430c8c190b560b8c8648da90c72200c3af8301005500a66c18d9b00520332022c069000a0004018801d015a01bc00880a100f606bc33283132669004603480ad002201c2018c001000a00c496f809a806300140348001015a002c0378071000f001c2ee402799fe015c769400780e2137400e80610b0a15f41fe86b50cd238e40ce82f51d720c446f580072b4e0032008d2df0021008e2c48e36802301d426f919109aa005a000c0f9002200140118027001643bc66f804519fe346400080310956014a018c0311aad014e212916500bd00066aa8d4908b213a4018800114921eec11c87112ba9011668c807d00d21e6c051808f003a02b404e8ae51aae34ac018825528f6342c59a8e36804f001403e806921c642b486080ad1a5a034c01393571c6d009e0118069000a00748a090e300a643048df807d004e01bc04283a920f63b148998fd0804f34b400a8027089e03f2013c0150056025422781a2804701a40028023215a034c06890c121c634b403393570281008e002801100fa01a481480451aae01b4018802700d23d7c94d80050046035c06880e5048a51ec03a80611512231414b402380d200141268141006e008a022cc7f190201f48148d0b059e0aec0438d2d0056050c10f877714b10036022800c814f0a7400640a582ae003200bc0170019028e09c81a08143234c006409f83760032039c00d027201ca04ec13903e9026609c8b6e812f04e486840958272450a007c00f0019024e09c8eca811f04e4981408d8272534a045d47f0019022609c9424810f04e48674085924a0032041d2db0019020609c91ce80ff453c00640799f220032038c699001901be361800c80db1a54006406b8d060032032c6810019018e09c81f080b3) (q (ReplayFast.packedGroup 4 0x25fc01f400980d2001c188809f01f20c5c0058021004a001c04c839b0002002c2054007800e0024000802121da1314270400980d2008403582f7063a0cca003c001004201ac3328333005e00fa000c069002a04ec09e800f000e04cc042806b005601440f9875f0f06002426f8023001a011c000837106224aac1ed815b00990006010800b1fa62b9475c8dd100860002006c08509be585c07c8021001601bc035801f011601e400e800d04d2033c04b807f0996000a00fc02b01f2002c00f4009801e07cc3af87830056014407c80210016199c0048fd3003f0dc485c805500821464303929e803742e402c40158482002c010806f002a04fc0308e590cce002408c8030802b09046a78007010a01bc035801f29ae00542be856f00fe0472003c133004202140358007212a006c00484df1cb2011c1f58033006a0fe4572804b066621ec2a883930276002c01580f900a23a3c15a86a505ce4f647fc40358bba462c8644033810a002403584df008e15f401a912a8037001c005806f0036135426e8031a3be00e405280d3215a01d200dc069010a01bc0358007003a0c4426f86690afa0e4c09990e50016201c00d400780d20084042800b00de01ac06a81cd0736046403c84c515ca18a400384de804301a4042800b00de01ac18a808b00f2) (ReplayFast.packedGroup 3 0x770042001c00690c900de01fc7fd803b00024504014809106fa0014748400180760144352800b000e0d3c07c802b001a01bc03f8085007a3fec001809d010200040048011004d00360348007010a01ac00b85ad07c60c4403c400180de001c03f8085007a00ec00084548007000c00084e6801302540098f0f0a420162001c00b000e03e4037807f0042002400684c3000500360428007007a01bc03f80488013001c04283d7002d001e01d80090002002c01f84e109ae001c1cd801900590026000808503da001c015803b00a20b9c07c83710002002410c82ff0eba1d7c85187830036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35252 : (runProg 6 (evenMask 217) (s35252,get4 s35252 0) p35252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h76 h84 h86 h90 h102 h106 h107 h108 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R (R Z4813 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1753 106),Z5639,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2770 u125 125),Z7075,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4034 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u86 Z1106 86),(R (R Z4941 u90 90) u102 102),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1931,Z6011,Z1931,Z1931⟩,⟨(R u121 Z3046 121),Z7327,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4377 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5127 u84 84) u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,(R Z6789 u108 108),Z2295,Z2295⟩,⟨Z3385,(R Z7559 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z650,Z4651,Z650,Z650⟩,⟨(R Z1578 u63 63),Z5429,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2592,Z6911,Z2592,Z2592⟩,⟨Z3614,(R (R Z7752 u28 28) u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,(R (R Z4834 u12 12) u76 76),Z880,Z880⟩,⟨(R Z1815 u107 107),Z5687,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2831 56),Z7147,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4114,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1128 86),Z4994,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z6555 u28 28) u108 108),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7388 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4416,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R (R Z5161 u84 84) u107 107),Z1379,Z1379⟩,⟨(R u62 Z2364 62),Z6822,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3445,(R Z7591 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z690,(R (R Z4736 u12 12) u76 76),Z690,Z690⟩,⟨Z1614,(R Z5477 u107 107),Z1614,Z1614⟩,⟨(R Z2637 u52 52),Z6938,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3651,(R Z7823 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3977 u12 12) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,(R (R (R Z4857 u12 12) u76 76) u102 102),Z942,Z942⟩,⟨Z1847,(R Z5733 u102 102),Z1847,Z1847⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7202,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4176 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),Z5034,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,Z6733,Z2074,Z2074⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7442 u52 52),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z493,Z4507,Z493,Z493⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5328 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6856,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3503,Z7636,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,Z5530,Z1649,Z1649⟩,⟨Z2658,Z6986,Z2658,Z2658⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4004 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4889 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1876,(R Z5805 u107 107),Z1876,Z1876⟩,⟨(R u121 Z2957 121),(R Z7283 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4286 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5093 u84 84) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z6760 u108 108),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3339,(R Z7499 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z606,(R Z4599 u107 107),Z606,Z606⟩,⟨(R Z1498 u125 125),(R (R Z5365 u90 90) u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2541 121),Z6885,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7714 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z788,(R (R (R Z4792 u12 12) u76 76) u90 90),Z788,Z788⟩,⟨(R u65 Z1700 65),Z5575,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7033 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z4818 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5656 u102 102),Z1765,Z1765⟩,⟨(R u62 Z2777 62),Z7090,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4043 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1112 86),(R Z4946 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1945,Z6215,Z1945,Z1945⟩,⟨(R u121 Z3059 121),Z7338,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4388 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R Z5134 u84 84),Z1358,Z1358⟩,⟨(R Z2318 u47 47),Z6800,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3412,(R Z7568 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z654,Z4659,Z654,Z654⟩,⟨(R u127 Z1586 127),(R Z5443 u102 102),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2602,Z6920,Z2602,Z2602⟩,⟨Z3618,(R (R Z7761 u28 28) u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z897 86),(R (R Z4841 u12 12) u76 76),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1819,Z5703,Z1819,Z1819⟩,⟨(R u127 Z2862 127),Z7158,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z269,(R Z4135 u84 84),Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z5005 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6713,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3182 62),Z7404,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R Z5168 u84 84),Z1388,Z1388⟩,⟨(R u111 Z2431 111),Z6833,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3454,(R Z7596 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4740 u12 12) u76 76) u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1633,Z5486,Z1633,Z1633⟩,⟨Z2643,(R Z6942 u108 108),Z2643,Z2643⟩,⟨Z3665,(R (R Z7838 u52 52) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R (R (R Z4871 u12 12) u76 76) u107 107),Z958,Z958⟩,⟨Z1854,(R Z5739 u102 102),Z1854,Z1854⟩,⟨(R u57 Z2938 57),(R Z7217 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4260 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6741,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u126 Z3302 126),Z7454,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4526 u102 102),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1470 u30 30),(R Z5336 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2488 111),Z6864,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3512,Z7661,Z3512,Z3512⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1654,(R Z5536 u102 102),Z1654,Z1654⟩,⟨Z2662,(R (R Z6999 u28 28) u52 52),Z2662,Z2662⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z4899 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1897,Z5819,Z1897,Z1897⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7294,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z334,(R Z4307 u90 90),Z334,Z334⟩,⟨(R u57 Z1244 57),(R Z5098 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,(R Z6769 u28 28),Z2198,Z2198⟩,⟨Z3353,Z7515,Z3353,Z3353⟩⟩,⟨⟨Z620,(R Z4615 u107 107),Z620,Z620⟩,⟨(R u126 Z1536 126),(R (R Z5382 u90 90) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),Z6889,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R Z7723 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z800,(R (R (R Z4797 u12 12) u76 76) u90 90),Z800,Z800⟩,⟨Z1706,(R Z5601 u102 102),Z1706,Z1706⟩,⟨Z2735,(R Z7049 u108 108),Z2735,Z2735⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z4822 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R Z5672 u107 107),Z1779,Z1779⟩,⟨(R u62 Z2789 62),Z7102,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4067,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1118 86),(R Z4968 u102 102),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u7 Z1981 7),Z6359,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7353 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4396,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1368,(R (R Z5141 u84 84) u102 102),Z1368,Z1368⟩,⟨(R u111 Z2332 111),(R Z6808 u28 28),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3422,Z7582,Z3422,Z3422⟩⟩,⟨⟨(R Z675 u30 30),Z4679,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1591,(R (R Z5455 u102 102) u107 107),Z1591,Z1591⟩,⟨(R Z2610 u122 122),Z6925,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3633,(R Z7787 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z919,(R (R Z4845 u12 12) u76 76),Z919,Z919⟩,⟨Z1825,(R (R Z5720 u102 102) u107 107),Z1825,Z1825⟩,⟨(R u127 Z2868 127),Z7174,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4146 u84 84) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u7 Z1145 7),(R Z5010 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z6720,Z2030,Z2030⟩,⟨(R u126 Z3203 126),Z7416,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z436,Z4451,Z436,Z436⟩,⟨Z1392,(R Z5174 u84 84),Z1392,Z1392⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6838,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3472,Z7613,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4745 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,Z5495,Z1638,Z1638⟩,⟨Z2647,Z6959,Z2647,Z2647⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3992 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R Z4877 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1863,(R Z5790 u107 107),Z1863,Z1863⟩,⟨(R u57 Z2942 57),Z7241,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4269 u90 90) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1189 56),(R (R Z5074 u84 84) u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u57 Z2095 57),Z6748,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,(R Z7472 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),(R Z4531 u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1476,(R Z5346 u90 90),Z1476,Z1476⟩,⟨Z2507,Z6869,Z2507,Z2507⟩,⟨Z3521,(R Z7692 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z758,(R (R (R Z4766 u12 12) u76 76) u84 84),Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5554 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,(R Z7018 u108 108),Z2694,Z2694⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4020 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u86 Z1056 86),(R (R Z4910 u84 84) u102 102),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R Z1920 u102 102),Z5826,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3018,Z7302,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),Z4322,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1254 57),(R (R Z5104 u84 84) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,Z6774,Z2248,Z2248⟩,⟨Z3372,(R Z7525 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z628,Z4628,Z628,Z628⟩,⟨Z1553,(R Z5391 u90 90),Z1553,Z1553⟩,⟨Z2560,Z6893,Z2560,Z2560⟩,⟨Z3593,(R Z7734 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4802 u12 12) u76 76) u102 102),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1724,(R Z5620 u107 107),Z1724,Z1724⟩,⟨Z2744,Z7060,Z2744,Z2744⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R (R Z4829 u12 12) u76 76) u107 107),Z864,Z864⟩,⟨Z1790,Z5681,Z1790,Z1790⟩,⟨Z2825,Z7123,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4095,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1124 86),(R Z4980 u102 102),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u7 Z1993 7),(R Z6411 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7360 u28 28) u52 52),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4404,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R (R Z5157 u84 84) u107 107),Z1375,Z1375⟩,⟨(R u62 Z2351 62),Z6813,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3428,Z7587,Z3428,Z3428⟩⟩,⟨⟨Z681,Z4703,Z681,Z681⟩,⟨(R u127 Z1597 127),(R Z5459 u102 102),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2630,Z6931,Z2630,Z2630⟩,⟨Z3644,(R Z7799 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3973 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R (R Z4852 u12 12) u76 76) u102 102),Z926,Z926⟩,⟨Z1833,(R Z5727 u102 102),Z1833,Z1833⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7181,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4160 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z5029,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2044 56),(R Z6727 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 Z3246 127),Z7427,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4481,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5318 u90 90) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2467,(R (R Z6844 u28 28) u108 108),Z2467,Z2467⟩,⟨Z3489,(R Z7623 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1642,Z5515,Z1642,Z1642⟩,⟨Z2652,(R Z6967 u108 108),Z2652,Z2652⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3996 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R (R Z4883 u12 12) u76 76),Z976,Z976⟩,⟨(R Z1869 u108 108),(R Z5796 u107 107),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4279 u90 90) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1201 56),(R (R Z5081 u84 84) u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 Z2126 121),(R Z6754 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z7494,Z3326,Z3326⟩⟩,⟨⟨(R Z545 u107 107),(R Z4540 u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1490,(R Z5356 u90 90),Z1490,Z1490⟩,⟨(R u57 Z2518 57),(R (R Z6879 u52 52) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,Z7700,Z3548,Z3548⟩⟩,⟨⟨Z782,(R (R (R Z4787 u12 12) u76 76) u90 90),Z782,Z782⟩,⟨(R u65 Z1692 65),Z5562,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2713 u120 120),(R Z7025 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4026 u12 12) u76 76),Z141,Z141⟩,⟨Z1075,(R Z4915 u84 84),Z1075,Z1075⟩,⟨Z1926,Z5839,Z1926,Z1926⟩,⟨(R u57 Z3032 57),(R Z7316 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4346,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5111 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6780,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3378,Z7547,Z3378,Z3378⟩⟩,⟨⟨Z644,Z4643,Z644,Z644⟩,⟨Z1559,(R Z5398 u90 90),Z1559,Z1559⟩,⟨(R Z2584 u52 52),(R Z6897 u108 108),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3609,(R Z7743 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z811,(R (R Z4807 u12 12) u76 76),Z811,Z811⟩,⟨(R u106 Z1740 106),Z5628,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2761,Z7068,Z2761,Z2761⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R Z4814 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,Z5641,Z1754,Z1754⟩,⟨(R Z2771 u125 125),Z7077,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z164,(R (R Z4035 u12 12) u76 76),Z164,Z164⟩,⟨(R u86 Z1107 86),(R (R Z4943 u90 90) u107 107),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1935,Z6053,Z1935,Z1935⟩,⟨(R u121 Z3048 121),(R Z7328 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4379 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R Z5130 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2304,(R Z6791 u52 52),Z2304,Z2304⟩,⟨Z3386,Z7560,Z3386,Z3386⟩⟩,⟨⟨Z651,Z4654,Z651,Z651⟩,⟨(R Z1579 u63 63),(R Z5432 u102 102),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2596,(R Z6915 u52 52),Z2596,Z2596⟩,⟨Z3615,(R (R Z7755 u28 28) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R (R Z4836 u12 12) u76 76),Z884,Z884⟩,⟨(R Z1816 u107 107),Z5689,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2832 56),Z7153,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4115,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z4995,Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R (R Z6563 u28 28) u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7393 u52 52) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4427 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z5165 u84 84),Z1381,Z1381⟩,⟨(R u62 Z2368 62),Z6823,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3446,(R Z7592 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z692,(R (R Z4737 u12 12) u76 76),Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2638 u52 52),Z6939,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3658,(R Z7825 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R (R (R Z4868 u12 12) u76 76) u107 107),Z943,Z943⟩,⟨Z1848,(R Z5734 u102 102),Z1848,Z1848⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7204,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4182 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),Z5036,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6736,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7446 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z506,Z4508,Z506,Z506⟩,⟨Z1447,(R (R Z5329 u90 90) u102 102),Z1447,Z1447⟩,⟨(R (R Z2478 u47 47) u64 64),Z6858,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3505,Z7638,Z3505,Z3505⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1650,(R (R Z5533 u102 102) u107 107),Z1650,Z1650⟩,⟨Z2659,Z6987,Z2659,Z2659⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4006 u12 12) u76 76) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u22 22),(R (R Z4890 u12 12) u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1879,(R Z5807 u107 107),Z1879,Z1879⟩,⟨(R u121 Z2961 121),(R Z7285 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4291 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5094 u84 84),Z1235,Z1235⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6762 u52 52),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3341,(R Z7502 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z609,(R Z4600 u107 107),Z609,Z609⟩,⟨(R Z1499 u125 125),(R (R Z5366 u90 90) u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2542 121),Z6886,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7716 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z794,(R (R (R Z4793 u12 12) u76 76) u90 90),Z794,Z794⟩,⟨(R u65 Z1701 65),Z5590,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7037,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R (R Z4819 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,(R Z5657 u102 102),Z1767,Z1767⟩,⟨(R u62 Z2780 62),(R Z7097 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4044 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u86 Z1113 86),Z4958,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1948,(R Z6311 u28 28),Z1948,Z1948⟩,⟨Z3071,Z7346,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),Z4391,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R Z5136 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2319 u47 47),Z6801,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3413,Z7573,Z3413,Z3413⟩⟩,⟨⟨Z657,Z4666,Z657,Z657⟩,⟨(R u127 Z1588 127),Z5446,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2605,Z6921,Z2605,Z2605⟩,⟨Z3619,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z909 86),(R (R Z4842 u12 12) u76 76),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1820,(R (R Z5717 u102 102) u107 107),Z1820,Z1820⟩,⟨Z2863,(R Z7163 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R Z270 u22 22),(R Z4136 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1139 7),(R Z5006 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6715,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u62 Z3191 62),(R Z7409 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4442,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R Z5170 u84 84),Z1389,Z1389⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6834,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3469,Z7605,Z3469,Z3469⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1634,Z5488,Z1634,Z1634⟩,⟨Z2644,(R Z6949 u28 28),Z2644,Z2644⟩,⟨Z3672,(R (R Z7844 u52 52) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4872 u12 12) u76 76) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1856,(R Z5741 u102 102),Z1856,Z1856⟩,⟨(R u57 Z2939 57),Z7220,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4263 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z5043,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),Z6742,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3303 126),Z7461,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4527 u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1472 u30 30),(R (R Z5341 u90 90) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 Z2489 111),(R Z6865 u108 108),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3515,Z7668,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1655,(R Z5537 u102 102),Z1655,Z1655⟩,⟨Z2663,Z7003,Z2663,Z2663⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4017 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1051 86),(R (R Z4905 u84 84) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1911,Z5821,Z1911,Z1911⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7298,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4315,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z5100 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2210 u47 47),Z6770,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3355,Z7516,Z3355,Z3355⟩⟩,⟨⟨Z621,Z4623,Z621,Z621⟩,⟨(R u126 (R u86 Z1541 86) 126),(R (R Z5384 u90 90) u107 107),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u121 Z2550 121),Z6890,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,(R Z7725 u52 52),Z3579,Z3579⟩⟩,⟨⟨Z804,(R (R Z4799 u12 12) u76 76),Z804,Z804⟩,⟨Z1712,(R Z5602 u102 102),Z1712,Z1712⟩,⟨Z2740,Z7054,Z2740,Z2740⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4824 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z5674 u107 107),Z1787,Z1787⟩,⟨(R u126 Z2803 126),(R Z7103 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z194,Z4068,Z194,Z194⟩,⟨(R u86 Z1119 86),Z4971,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u7 Z1984 7),Z6383,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7355 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z386,Z4399,Z386,Z386⟩,⟨Z1369,(R (R Z5142 u84 84) u102 102),Z1369,Z1369⟩,⟨(R u111 Z2334 111),Z6810,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3424,Z7583,Z3424,Z3424⟩⟩,⟨⟨(R Z676 u30 30),Z4680,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u127 Z1592 127),(R Z5456 u102 102),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2611 u122 122),Z6926,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3635,(R Z7789 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,(R (R Z4847 u12 12) u76 76),Z921,Z921⟩,⟨Z1827,(R (R Z5721 u102 102) u107 107),Z1827,Z1827⟩,⟨(R u127 Z2869 127),Z7175,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4147 u84 84) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1146 7),(R Z5021 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2038 56),Z6724,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3208 126),Z7418,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,Z4455,Z440,Z440⟩,⟨Z1393,(R Z5179 u84 84),Z1393,Z1393⟩,⟨(R u111 (R Z2449 u107 107) 111),(R Z6840 u28 28),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3473,(R Z7614 u108 108),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4746 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1639,Z5497,Z1639,Z1639⟩,⟨Z2648,(R Z6961 u28 28),Z2648,Z2648⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3993 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R (R Z4878 u12 12) u76 76),Z969,Z969⟩,⟨(R Z1866 u108 108),(R Z5791 u107 107),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2944 57),(R Z7248 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4271 u90 90) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1191 56),(R (R Z5076 u84 84) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6750,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3319,(R Z7479 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4532 u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1484,(R (R Z5352 u90 90) u102 102),Z1484,Z1484⟩,⟨(R u57 Z2509 57),(R Z6870 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R (R Z7693 u28 28) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z774,(R (R (R Z4784 u12 12) u76 76) u90 90),Z774,Z774⟩,⟨(R u1 Z1666 1),Z5559,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2695,(R Z7020 u52 52),Z2695,Z2695⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4022 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 Z1058 86),(R (R Z4912 u84 84) u107 107),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1921 u102 102),Z5828,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3020 57),(R Z7303 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4335 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R (R Z5106 u84 84) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,(R Z6775 u108 108),Z2250,Z2250⟩,⟨Z3373,(R Z7526 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z631,Z4631,Z631,Z631⟩,⟨Z1554,(R Z5392 u90 90),Z1554,Z1554⟩,⟨Z2570,Z6894,Z2570,Z2570⟩,⟨Z3595,(R (R Z7737 u28 28) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z808,(R (R (R Z4804 u12 12) u76 76) u107 107),Z808,Z808⟩,⟨Z1731,Z5625,Z1731,Z1731⟩,⟨Z2751,Z7061,Z2751,Z2751⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z868,(R (R Z4830 u12 12) u76 76),Z868,Z868⟩,⟨Z1791,Z5682,Z1791,Z1791⟩,⟨(R u56 Z2826 56),(R (R Z7133 u28 28) u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4098,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1125 86),Z4983,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u7 Z1996 7),(R Z6443 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3119 u122 122),Z7378,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z4407,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R (R Z5158 u84 84) u107 107),Z1376,Z1376⟩,⟨(R u62 Z2356 62),(R Z6814 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3430,(R Z7588 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z683,Z4715,Z683,Z683⟩,⟨(R u127 Z1598 127),(R Z5474 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2632,Z6932,Z2632,Z2632⟩,⟨Z3645,(R Z7801 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3974 u12 12) u76 76),Z35,Z35⟩,⟨Z928,(R (R (R Z4853 u12 12) u76 76) u102 102),Z928,Z928⟩,⟨Z1836,(R Z5728 u102 102),Z1836,Z1836⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7184 u108 108),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4162 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5030,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2047 56),(R Z6729 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7428,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u106 Z473 106),Z4483,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5319 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2469,(R (R Z6846 u28 28) u52 52),Z2469,Z2469⟩,⟨Z3498,(R Z7625 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1643,(R Z5521 u102 102),Z1643,Z1643⟩,⟨Z2655,(R Z6969 u52 52),Z2655,Z2655⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3998 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R (R Z4884 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1870 u108 108),(R Z5797 u107 107),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2948 57),Z7258,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4280 u90 90) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u22 22),(R (R Z5082 u84 84) u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u121 Z2128 121),Z6755,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,Z7495,Z3328,Z3328⟩⟩,⟨⟨Z599,(R Z4547 u102 102),Z599,Z599⟩,⟨(R Z1495 u125 125),(R Z5357 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2521 57),(R Z6880 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,Z7705,Z3550,Z3550⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z4788 u12 12) u76 76) u90 90) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),Z5564,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7026,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3775⟩⟩,⟨⟨⟨Z157,(R (R Z4030 u12 12) u76 76),Z157,Z157⟩,⟨(R u86 Z1103 86),(R Z4916 u84 84),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1927,Z5841,Z1927,Z1927⟩,⟨(R u57 Z3033 57),(R Z7322 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4363,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R (R Z5116 u84 84) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2265 u12 12) u42 42),Z6782,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3380,(R Z7548 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z646,Z4644,Z646,Z646⟩,⟨Z1564,(R Z5403 u90 90),Z1564,Z1564⟩,⟨(R Z2586 u52 52),(R Z6899 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3610,(R (R Z7744 u28 28) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4808 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z5630,Z1741,Z1741⟩,⟨(R Z2766 u125 125),Z7069,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4815 u12 12) u76 76) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1758 106),(R (R Z5654 u102 102) u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2772,(R Z7078 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4036 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u86 Z1109 86),(R Z4944 u90 90),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z1936,Z6149,Z1936,Z1936⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7335,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4380 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5131 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2313,(R Z6796 u28 28),Z2313,Z2313⟩,⟨Z3388,(R (R Z7562 u52 52) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z652,Z4655,Z652,Z652⟩,⟨Z1580,(R Z5434 u107 107),Z1580,Z1580⟩,⟨Z2598,Z6918,Z2598,Z2598⟩,⟨Z3616,(R (R Z7757 u28 28) u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z885 u22 22),(R (R (R Z4838 u12 12) u76 76) u102 102),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1817 u107 107),Z5691,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2838,(R Z7154 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z247,(R (R Z4128 u84 84) u90 90),Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R Z5003 u102 102) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6635,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7398,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4434 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R Z5166 u84 84),Z1384,Z1384⟩,⟨(R u111 Z2429 111),(R Z6829 u28 28),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3447,(R (R Z7593 u28 28) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z695,(R (R Z4738 u12 12) u76 76),Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2640,Z6940,Z2640,Z2640⟩,⟨Z3661,(R (R Z7828 u52 52) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,(R (R (R Z4869 u12 12) u76 76) u107 107),Z954,Z954⟩,⟨Z1850,(R Z5736 u102 102),Z1850,Z1850⟩,⟨(R u57 Z2935 57),Z7210,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4253 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),Z5037,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u102 102),Z6737,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7448 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4520 u102 102) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R (R Z5331 u90 90) u107 107),Z1461,Z1461⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6859 u108 108),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3506,(R Z7641 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1651,(R Z5534 u102 102),Z1651,Z1651⟩,⟨Z2660,(R Z6988 u108 108),Z2660,Z2660⟩,Z3733⟩⟩,⟨⟨⟨Z87,(R (R (R Z4007 u12 12) u76 76) u102 102),Z87,Z87⟩,⟨(R Z1046 u22 22),(R (R Z4892 u12 12) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1893,Z5817,Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R (R Z7288 u52 52) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4295 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5096 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6764,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3351,Z7507,Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z4603 u107 107),Z615,Z615⟩,⟨(R u126 Z1530 126),(R (R Z5367 u90 90) u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2544 121),Z6887,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,(R Z7719 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z798,(R (R (R Z4794 u12 12) u76 76) u90 90),Z798,Z798⟩,⟨(R u65 Z1703 65),(R (R Z5599 u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,Z7038,Z2719,Z2719⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z4820 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,(R Z5659 u102 102),Z1770,Z1770⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7099,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4058 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u86 Z1114 86),Z4959,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1949,Z6331,Z1949,Z1949⟩,⟨(R (R Z3092 u52 52) u64 64),Z7348,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4392,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,(R Z6802 u108 108),Z2320,Z2320⟩,⟨Z3415,(R Z7578 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z663,Z4667,Z663,Z663⟩,⟨(R u127 Z1589 127),Z5447,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2607 u122 122),Z6923,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3620,(R (R Z7768 u28 28) u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4843 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,(R (R Z5718 u102 102) u107 107),Z1822,Z1822⟩,⟨(R u127 Z2865 127),(R Z7165 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4142 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u7 Z1141 7),(R Z5007 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z6716,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7412,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4443,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R Z5172 u84 84),Z1390,Z1390⟩,⟨(R u127 (R u111 Z2437 111) 127),(R Z6835 u108 108),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3470,Z7607,Z3470,Z3470⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4743 u12 12) u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1635,Z5489,Z1635,Z1635⟩,⟨Z2645,Z6953,Z2645,Z2645⟩,⟨Z3675,(R Z7845 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4874 u12 12) u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1857,(R Z5743 u102 102),Z1857,Z1857⟩,⟨(R u57 Z2940 57),Z7222,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4267 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,Z5045,Z1177,Z1177⟩,⟨(R (R Z2082 u102 102) u120 120),Z6743,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u126 Z3306 126),Z7469,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z519,(R Z4528 u102 102),Z519,Z519⟩,⟨Z1473,(R Z5344 u90 90),Z1473,Z1473⟩,⟨Z2500,(R Z6867 u52 52),Z2500,Z2500⟩,⟨Z3517,(R Z7674 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1656,(R Z5538 u102 102),Z1656,Z1656⟩,⟨Z2664,Z7016,Z2664,Z2664⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4018 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1053 86),(R Z4907 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1914,Z5823,Z1914,Z1914⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7299,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4316,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5102 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u47 47),Z6772,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3357,(R Z7518 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z625,Z4624,Z625,Z625⟩,⟨(R u126 Z1542 126),(R (R Z5385 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2551 121),(R Z6891 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,(R (R Z7728 u52 52) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4800 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1713,(R Z5603 u102 102),Z1713,Z1713⟩,⟨Z2741,Z7055,Z2741,Z2741⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z4826 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R Z5676 u107 107),Z1788,Z1788⟩,⟨(R u126 (R u86 Z2807 86) 126),Z7112,(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4071,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1121 86),Z4972,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u7 Z1987 7),Z6407,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3106,(R Z7356 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z387,Z4400,Z387,Z387⟩,⟨Z1372,(R (R Z5143 u84 84) u102 102),Z1372,Z1372⟩,⟨(R u111 Z2336 111),Z6811,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3425,(R Z7584 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z679,Z4687,Z679,Z679⟩,⟨(R u127 Z1594 127),(R Z5457 u102 102),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2612 u122 122),Z6927,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3637,(R (R Z7792 u52 52) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3895 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),Z922,Z922⟩,⟨Z1829,(R Z5725 u102 102),Z1829,Z1829⟩,⟨(R Z2874 u120 120),(R Z7178 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4148 u84 84) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R Z5023 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z6725,Z2041,Z2041⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7419 u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z446,Z4463,Z446,Z446⟩,⟨Z1427,(R Z5313 u90 90),Z1427,Z1427⟩,⟨Z2454,(R Z6841 u28 28),Z2454,Z2454⟩,⟨Z3475,(R Z7616 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4747 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z5510 u102 102),Z1640,Z1640⟩,⟨Z2649,Z6965,Z2649,Z2649⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3994 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R (R Z4879 u12 12) u76 76),Z971,Z971⟩,⟨Z1867,(R Z5792 u107 107),Z1867,Z1867⟩,⟨(R u57 Z2945 57),(R Z7252 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4272 u90 90) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1199,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1199,Z1199⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6751,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3321,(R (R Z7484 u52 52) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4535 u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1485,(R (R Z5354 u90 90) u107 107),Z1485,Z1485⟩,⟨(R u57 Z2512 57),(R Z6874 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R (R Z7695 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4785 u12 12) u76 76) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),Z5560,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2700,Z7022,Z2700,Z2700⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4023 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,(R Z4913 u84 84),Z1064,Z1064⟩,⟨Z1923,Z5833,Z1923,Z1923⟩,⟨(R u57 Z3021 57),Z7313,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5107 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,(R Z6777 u52 52),Z2259,Z2259⟩,⟨Z3375,(R (R Z7529 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨Z632,Z4635,Z632,Z632⟩,⟨Z1556,(R Z5395 u90 90),Z1556,Z1556⟩,⟨(R Z2581 u52 52),Z6895,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3596,(R (R Z7739 u28 28) u52 52),Z3596,Z3596⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4805 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1734 u42 42),Z5626,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2757,Z7063,Z2757,Z2757⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,(R (R Z4831 u12 12) u76 76),Z873,Z873⟩,⟨(R Z1813 u107 107),Z5683,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2828 56),(R Z7141 u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4100,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1126 86),Z4984,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u71 Z2007 71),Z6507,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7379 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z404 1),Z4408,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1377,(R (R Z5159 u84 84) u107 107),Z1377,Z1377⟩,⟨(R u62 Z2358 62),(R Z6816 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,(R Z7589 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z684,(R (R (R Z4733 u12 12) u76 76) u84 84),Z684,Z684⟩,⟨Z1600,(R Z5475 u107 107),Z1600,Z1600⟩,⟨(R Z2634 u52 52),Z6933,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3647,(R Z7808 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3975 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R (R (R Z4854 u12 12) u76 76) u102 102),Z938,Z938⟩,⟨(R Z1839 u52 52),(R Z5730 u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u56 (R Z2901 u52 52) 56),(R Z7186 u52 52),(R u56 (R Z2901 u52 52) 56),(R u56 (R Z2901 u52 52) 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4172 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),Z5031,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z6731,Z2052,Z2052⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z7434 u28 28),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u106 Z484 106),Z4486,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5320 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2472,Z6849,Z2472,Z2472⟩,⟨Z3500,(R (R Z7628 u52 52) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1644,Z5524,Z1644,Z1644⟩,⟨Z2656,Z6976,Z2656,Z2656⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3999 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4885 u12 12) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1871,(R Z5802 u107 107),Z1871,Z1871⟩,⟨(R u121 Z2955 121),Z7273,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4282 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u86 Z1210 86),(R (R Z5083 u84 84) u90 90),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u106 Z2171 106),Z6757,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3333,Z7496,Z3333,Z3333⟩⟩,⟨⟨Z602,(R Z4594 u107 107),Z602,Z602⟩,⟨(R Z1496 u125 125),(R Z5361 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2535 121),(R Z6883 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7708 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1695 65),Z5566,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7027 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3776⟩⟩,⟨⟨⟨Z160,(R (R Z4032 u12 12) u76 76),Z160,Z160⟩,⟨(R u86 Z1104 86),(R Z4917 u84 84),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1928,Z5858,Z1928,Z1928⟩,⟨(R u57 Z3034 57),Z7324,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4371,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u90 90),(R Z5119 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6786,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3382,Z7551,Z3382,Z3382⟩⟩,⟨⟨Z647,Z4649,Z647,Z647⟩,⟨Z1574,(R Z5406 u90 90),Z1574,Z1574⟩,⟨Z2589,Z6900,Z2589,Z2589⟩,⟨Z3611,(R Z7749 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4809 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1746 106),Z5632,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2767 u125 125),Z7073,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u102 102),(R Z5655 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7088,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4042 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u86 Z1110 86),(R Z4945 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1937,Z6151,Z1937,Z1937⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7337,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4387 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R Z5132 u84 84),Z1341,Z1341⟩,⟨(R Z2316 u47 47),Z6799,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3390,(R Z7566 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z653,Z4658,Z653,Z653⟩,⟨(R u127 Z1583 127),Z5435,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2599,Z6919,Z2599,Z2599⟩,⟨Z3617,(R (R Z7759 u28 28) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u22 22),(R (R (R Z4840 u12 12) u76 76) u107 107),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1818,Z5694,Z1818,Z1818⟩,⟨(R Z2851 u63 63),(R Z7156 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4131 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1135 7),(R Z5004 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z6695 u52 52) u108 108),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u62 Z3181 62),Z7400,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4435 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,(R Z5167 u84 84),Z1387,Z1387⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6832,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3451,(R (R Z7595 u28 28) u52 52),Z3451,Z3451⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4739 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5484,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z6941,Z2642,Z2642⟩,⟨Z3663,(R Z7833 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z956,(R (R (R Z4870 u12 12) u76 76) u107 107),Z956,Z956⟩,⟨Z1851,(R Z5738 u102 102),Z1851,Z1851⟩,⟨(R u57 Z2936 57),Z7216,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4254 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z5038,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6740,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7449 u28 28) u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4524 u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1469 u30 30),(R Z5332 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2480 u64 64),(R Z6861 u52 52),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3510,(R (R Z7650 u28 28) u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1652,(R Z5535 u102 102),Z1652,Z1652⟩,⟨Z2661,(R Z6996 u28 28),Z2661,Z2661⟩,Z3735⟩⟩,⟨⟨⟨Z88,(R (R (R Z4014 u12 12) u76 76) u107 107),Z88,Z88⟩,⟨(R Z1047 u22 22),(R (R Z4896 u12 12) u76 76),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1894,Z5818,Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z7293,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4299 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R Z5097 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6766,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3352,(R Z7512 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4614 u107 107),Z618,Z618⟩,⟨(R u126 (R u86 Z1535 86) 126),(R (R Z5368 u90 90) u102 102),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R u121 Z2547 121),Z6888,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R Z7721 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z799,(R (R (R Z4795 u12 12) u76 76) u90 90),Z799,Z799⟩,⟨(R u65 Z1704 65),(R Z5600 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2722,Z7048,Z2722,Z2722⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z4821 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z5661 u102 102),Z1773,Z1773⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7100,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4059 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1115 86),Z4960,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1977,(R Z6335 u108 108),Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7349 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4394,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1365 u28 28),(R (R Z5140 u84 84) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2321 u47 47),(R Z6804 u52 52),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3417,Z7581,Z3417,Z3417⟩⟩,⟨⟨Z665,Z4675,Z665,Z665⟩,⟨Z1590,Z5452,Z1590,Z1590⟩,⟨(R Z2608 u122 122),Z6924,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3632,Z7777,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4844 u12 12) u76 76),Z917,Z917⟩,⟨Z1823,(R (R Z5719 u102 102) u107 107),Z1823,Z1823⟩,⟨(R u127 Z2866 127),(R (R Z7168 u52 52) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4144 u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u7 Z1143 7),(R Z5008 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6719,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u126 Z3201 126),(R Z7413 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4447,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R Z5173 u84 84),Z1391,Z1391⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z6837 u52 52),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3471,(R Z7608 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z705,(R (R Z4744 u12 12) u76 76),Z705,Z705⟩,⟨Z1637,Z5494,Z1637,Z1637⟩,⟨Z2646,(R Z6957 u52 52),Z2646,Z2646⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3990 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R (R Z4876 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1860,(R Z5748 u102 102),Z1860,Z1860⟩,⟨(R u57 Z2941 57),(R Z7225 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4268 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z5073 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2083,(R Z6744 u108 108),Z2083,Z2083⟩,⟨Z3317,(R Z7470 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z531,(R Z4530 u102 102),Z531,Z531⟩,⟨Z1475,(R Z5345 u90 90),Z1475,Z1475⟩,⟨(R (R Z2506 u108 108) u110 110),Z6868,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3519,(R (R Z7683 u52 52) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1658,(R Z5553 u107 107),Z1658,Z1658⟩,⟨Z2665,Z7017,Z2665,Z2665⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4019 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z1054 86),(R Z4908 u84 84),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R Z1919 u102 102),Z5824,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7300,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4319,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1253 57),(R Z5103 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2247,Z6773,Z2247,Z2247⟩,⟨Z3359,(R Z7520 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z626,Z4627,Z626,Z626⟩,⟨(R u126 (R u86 Z1546 86) 126),(R Z5390 u90 90),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2556,Z6892,Z2556,Z2556⟩,⟨Z3591,(R Z7732 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4801 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1718,(R Z5619 u107 107),Z1718,Z1718⟩,⟨Z2743,Z7059,Z2743,Z2743⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R (R Z4827 u12 12) u76 76) u102 102),Z859,Z859⟩,⟨Z1789,Z5680,Z1789,Z1789⟩,⟨(R u126 (R u86 Z2816 86) 126),Z7121,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4079 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1123 86),Z4973,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u7 Z1990 7),(R Z6409 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3115,(R (R Z7358 u28 28) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z389 1),Z4403,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R (R Z5144 u84 84) u102 102),Z1373,Z1373⟩,⟨(R (R Z2346 u110 110) u125 125),Z6812,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3427,(R Z7586 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z680,Z4695,Z680,Z680⟩,⟨(R u127 Z1595 127),(R Z5458 u102 102),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2613,(R Z6928 u108 108),Z2613,Z2613⟩,⟨Z3642,Z7798,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3903 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R (R (R Z4851 u12 12) u76 76) u102 102),Z924,Z924⟩,⟨Z1831,(R Z5726 u102 102),Z1831,Z1831⟩,⟨(R u56 Z2888 56),Z7179,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4155 u84 84) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5024 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2042 56),Z6726,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 Z3242 127),(R Z7421 u52 52),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4480 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5316 u90 90) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2465,(R Z6843 u28 28),Z2465,Z2465⟩,⟨Z3488,(R Z7619 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4749 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,Z5513,Z1641,Z1641⟩,⟨Z2651,Z6966,Z2651,Z2651⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3995 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R (R Z4881 u12 12) u76 76),Z973,Z973⟩,⟨(R Z1868 u108 108),(R Z5794 u107 107),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2946 57),(R (R Z7253 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4277 u90 90) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1200 56),(R (R Z5080 u84 84) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6753,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3323,(R Z7491 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4539 u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1487,(R Z5355 u90 90),Z1487,Z1487⟩,⟨(R u57 Z2515 57),(R Z6876 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3547,Z7698,Z3547,Z3547⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),Z5561,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2706,(R Z7023 u108 108),Z2706,Z2706⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4024 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,(R Z4914 u84 84),Z1067,Z1067⟩,⟨Z1925,Z5838,Z1925,Z1925⟩,⟨(R u57 Z3022 57),Z7315,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4343,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5109 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2263 u42 42),Z6779,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3376,(R Z7530 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z635,Z4636,Z635,Z635⟩,⟨Z1558,(R Z5397 u90 90),Z1558,Z1558⟩,⟨(R Z2582 u52 52),Z6896,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3606,(R Z7741 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4806 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1735,Z5627,Z1735,Z1735⟩,⟨Z2758,(R Z7064 u108 108),Z2758,Z2758⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,(R (R Z4832 u12 12) u76 76),Z879,Z879⟩,⟨Z1814,Z5685,Z1814,Z1814⟩,⟨(R u56 Z2829 56),Z7145,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4103,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1127 86),(R Z4991 u102 102),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u71 Z2010 71),(R Z6527 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7383,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z4415,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,(R (R Z5160 u84 84) u107 107),Z1378,Z1378⟩,⟨(R u62 Z2362 62),Z6818,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,(R Z7590 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z689,(R (R (R Z4735 u12 12) u76 76) u90 90),Z689,Z689⟩,⟨Z1606,(R Z5476 u107 107),Z1606,Z1606⟩,⟨(R Z2635 u52 52),Z6937,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3649,(R Z7810 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3976 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R (R (R Z4855 u12 12) u76 76) u102 102),Z940,Z940⟩,⟨Z1845,(R Z5732 u102 102),Z1845,Z1845⟩,⟨(R (R u56 Z2902 56) u64 64),Z7195,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4175 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z5032,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,Z6732,Z2061,Z2061⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7437,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4494,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5325 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6852 u108 108),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3501,(R Z7632 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1646,Z5525,Z1646,Z1646⟩,⟨Z2657,(R Z6982 u28 28),Z2657,Z2657⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4002 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4887 u12 12) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1873,(R Z5803 u107 107),Z1873,Z1873⟩,⟨(R u121 Z2956 121),(R Z7274 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4283 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u86 Z1222 86),(R (R Z5091 u84 84) u102 102),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6759,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3335,(R Z7497 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z605,(R Z4595 u107 107),Z605,Z605⟩,⟨(R Z1497 u125 125),(R (R (R Z5364 u90 90) u102 102) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2538 121),Z6884,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,Z7713,Z3564,Z3564⟩⟩,⟨⟨Z787,(R (R (R Z4791 u12 12) u76 76) u90 90),Z787,Z787⟩,⟨(R u65 Z1698 65),Z5573,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2716 u84 84),(R (R Z7032 u52 52) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3778⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4033 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u86 Z1105 86),(R Z4937 u90 90),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1929,Z6009,Z1929,Z1929⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7325,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4376,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5121 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6788,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3384,(R Z7557 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z649,Z4650,Z649,Z649⟩,⟨(R Z1577 u63 63),Z5425,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2590,(R Z6907 u28 28),Z2590,Z2590⟩,⟨Z3613,(R (R Z7750 u28 28) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4811 u12 12) u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u106 Z1752 106),Z5633,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2769 u125 125),Z7074,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35252 ok35252)
