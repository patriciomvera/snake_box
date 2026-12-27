import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s29838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349911965816) (lf 8781560015069509140550) (lf 57349)) (node (lf 11476967587) (lf 1035922479140667432) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 116561118314560) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023669) (lf 828752500516749320) (lf 2023669) (lf 2023669))) (node (node (lf 13490004101) (lf 100064887128118) (lf 13490004101) (lf 13490004101)) (node (lf 102815948431523) (lf 1117018059967332392) (lf 102815948431523) (lf 102815948431523)) (node (lf 7181262915) (lf 1117019165653139558) (lf 7181262915) (lf 7181262915)) (node (lf 3260675) (lf 7453178237092054122508) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 126458870685798) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 900822184887795764) (lf 12282388643) (lf 12282388643)) (node (lf 14564368585) (lf 1103469879568367636) (lf 14564368585) (lf 14564368585)) (node (lf 3457325) (lf 828753601236353050) (lf 3457325) (lf 3457325))) (node (node (lf 12550643867) (lf 1035927980323160118) (lf 12550643867) (lf 12550643867)) (node (lf 35738356244535) (lf 1144030865799495734) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273252903) (lf 134703463465030) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457383) (lf 7453376409769309945894) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138823) (lf 15033491496) (lf 1138823) (lf 1138823)) (node (lf 55528894275589) (lf 900819985864507432) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687899719) (lf 9150611986836148224064) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147495) (lf 828755799051681800) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321394720901) (lf 1116994971498381370) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511147) (lf 1144008871808237612) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 1144039664711090276) (lf 6376005711) (lf 6376005711)) (node (lf 3293453) (lf 972878683977744396) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670533) (lf 1144039659006836836) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503480342) (lf 1144024264971190324) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1826911) (lf 134702523662358) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 101165808025632) (lf 3522871) (lf 3522871))) (node (node (lf 1302559) (lf 105563586117696) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 9150620988537844842550) (lf 140200686117047) (lf 140200686117047)) (node (lf 1071983720075411622) (lf 134703462809670) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3252619) (lf 891806191687614506) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 1026915279751708679) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 116561117970472) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964805) (lf 109958277021768) (lf 48933166964805) (lf 48933166964805)) (node (lf 2039929) (lf 1071957875511640072) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 116561655455816) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488437388) (lf 864785693569187884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 1103464381204840456) (lf 5839151123) (lf 5839151123)) (node (lf 3277079) (lf 7305793440084505690132) (lf 3277079) (lf 3277079))) (node (node (lf 12416376981) (lf 10469687336) (lf 12416376981) (lf 12416376981)) (node (lf 9076626847213796245654) (lf 139653010145332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101313184) (lf 134702523744288) (lf 15101313184) (lf 15101313184)) (node (lf 3260743) (lf 828759099465662500) (lf 3260743) (lf 3260743))) (node (node (lf 12819095707) (lf 136353670201464) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421881) (lf 9371846811632964010042) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030076604459) (lf 6051198663690790535176) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539327) (lf 104465953521726) (lf 3539327) (lf 3539327)))) (node (node (node (lf 73735) (lf 15033524276) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 14227783720) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852041) (lf 9372062992111659581512) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438225983) (lf 7969885227341442498568) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 9731940489) (lf 15034122375) (lf 9731940489) (lf 9731940489)) (node (lf 35737416572945) (lf 123156845903916) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775721031) (lf 1103464381473275916) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162407) (lf 792716004769005590) (lf 3162407) (lf 3162407))) (node (node (lf 14564139169) (lf 102265050841140) (lf 14564139169) (lf 14564139169)) (node (lf 105015911276715) (lf 8412580088802280210486) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731139018789) (lf 1103500666968145956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227993) (lf 7010528451209908797478) (lf 3227993) (lf 3227993))) (node (node (lf 12953329821) (lf 1144039660147687524) (lf 12953329821) (lf 12953329821)) (node (lf 5033730115) (lf 9150611983537613340730) (lf 5033730115) (lf 5033730115)) (node (lf 17114718439) (lf 8191029983444245594120) (lf 17114718439) (lf 17114718439)) (node (lf 105563586388032) (lf 118759604682840) (lf 105563586388032) (lf 105563586388032))))) (node (node (node (node (lf 548871) (lf 3489988619) (lf 999907975907491910) (lf 548871)) (node (lf 12013854883) (lf 100059182432296) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 1026926274868330560) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023651) (lf 738665112659066888) (lf 2023651) (lf 2023651))) (node (node (lf 106507) (lf 900822189384204346) (lf 106507) (lf 106507)) (node (lf 102266058326154) (lf 136347495776296) (lf 102266058326154) (lf 102266058326154)) (node (lf 5436432453) (lf 125359358771286) (lf 5436432453) (lf 5436432453)) (node (lf 3547567) (lf 720652913172807692) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 15033524330) (lf 14161207443) (lf 14161207443)) (node (lf 837769598262853778) (lf 900825483422728244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950553) (lf 134702523645972) (lf 16711950553) (lf 16711950553)) (node (lf 3244337) (lf 765696604417376282) (lf 3244337) (lf 3244337))) (node (node (lf 12550627475) (lf 864793393506025530) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211759) (lf 100062672371766) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808136231) (lf 134705074077790) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391851) (lf 891803992664358950) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 125353654517800) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 1035927976698888232) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 1116998268758081600) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523800663) (lf 7453250292487068925960) (lf 8523800663) (lf 8523800663))) (node (node (lf 702640716170477700) (lf 116561118584896) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915728511141) (lf 8412535047308448284716) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 136354475212906) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 891789699013197836) (lf 3244303) (lf 3244303))) (node (node (lf 10256632915856606773254) (lf 1117019160754192486) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091735) (lf 126458065109044) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357382309134366) (lf 1103492969447112726) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3473723) (lf 972865487422292000) (lf 3473723) (lf 3473723))) (node (node (lf 6375612447) (lf 109961632464968) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866527) (lf 954868686601584698) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500755045) (lf 134705073340496) (lf 66527500755045) (lf 66527500755045)) (node (lf 3449251) (lf 101166881767472) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 1035922481624170540) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 1035933474257109032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 1035951073020133448) (lf 57729796874311) (lf 57729796874311)) (node (lf 206716307161176) (lf 855758701360300040) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 927828394321723526) (lf 1026930675263766600) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 7449485359) (lf 8412616112101741101100) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1103473177297993736) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 891794097059708948) (lf 3195163) (lf 3195163))) (node (node (lf 14563942551) (lf 10469851176) (lf 14563942551) (lf 14563942551)) (node (lf 136902151184567) (lf 1144039658134208564) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 134700912476192) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 909828290805055524) (lf 3490121) (lf 3490121))) (node (node (lf 14966841503) (lf 126454307012694) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389089) (lf 116560715661370) (lf 106115691389089) (lf 106115691389089)) (node (lf 13355938164155175485482) (lf 666607517010395144) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 10469310475) (lf 972885284000301124) (lf 10469310475) (lf 10469310475)))) (node (node (node (lf 1122439) (lf 126453166161972) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 136353669906472) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125765) (lf 136353669906518) (lf 119310502125765) (lf 119310502125765)) (node (lf 140204310388959) (lf 909801896888844296) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879456905) (lf 126458065109003) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681310224) (lf 1026915280154820652) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641372183) (lf 1103473177566429196) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 8191210135125922136086) (lf 3309863) (lf 3309863))) (node (node (lf 972878685320429716) (lf 10469687348) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 855787295844221082) (lf 954873084379725878) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1603336999258325028) (lf 1103490771497566246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277151) (lf 882806693175001126) (lf 3277151) (lf 3277151))) (node (node (lf 123708011454621) (lf 136349911810154) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 9372062984415078187066) (lf 13624713411) (lf 13624713411)) (node (lf 139654017630414) (lf 6272586614173472079880) (lf 139654017630414) (lf 139654017630414)) (node (lf 14228357131) (lf 7969885257028256448574) (lf 14228357131) (lf 14228357131))))) (node (node (node (node (lf 548883) (lf 102263909990440) (lf 118754235842640) (lf 548883)) (node (lf 8338730055520019054755) (lf 15032811560) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 1144019866924793920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859763) (lf 7010510420318724866056) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 123157785698362) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 837764092583641132) (lf 24741897609229) (lf 24741897609229)) (node (lf 663621) (lf 1144039658134208598) (lf 663621) (lf 663621)) (node (lf 3227913) (lf 738667310071709708) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 139653010219134) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 1026926274868150324) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967005339) (lf 1103500665894404116) (lf 14967005339) (lf 14967005339)) (node (lf 3391797) (lf 6272631663363885400096) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 1026922980091658298) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 123157516992566) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143526567) (lf 1103490773510832196) (lf 131407143526567) (lf 131407143526567)) (node (lf 3285391) (lf 8191327237512327004198) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 136347495235595) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 900822184887795752) (lf 125355399856260) (lf 125355399856260)) (node (lf 127007486173379) (lf 1026937276695609416) (lf 127007486173379) (lf 127007486173379)) (node (lf 7986667575) (lf 792708308187611144) (lf 7986667575) (lf 7986667575))) (node (node (lf 385055) (lf 1026926274868150283) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 1008908582655574060) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1144039658134257764) (lf 14966972619) (lf 14966972619)) (node (lf 3178773) (lf 1071933684510752780) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546408279781031942) (lf 136348770959466) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 15033090100) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862863) (lf 134700241584150) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375425) (lf 747687703466000420) (lf 3375425) (lf 3375425))) (node (node (lf 4228112407) (lf 109961632628808) (lf 4228112407) (lf 4228112407)) (node (lf 1144019871287689374) (lf 9150449853951027707962) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 66527500754985) (lf 134705073422430) (lf 66527500754985) (lf 66527500754985)) (node (lf 3187075) (lf 972874282441506864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 105562444922932) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 116561654906920) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 8486529204579442917448) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905708437688) (lf 7305793433487435923464) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473613) (lf 1035937874786959432) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 123159530799148) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1103489669972656136) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 7010456384819777716246) (lf 3178785) (lf 3178785))) (node (node (lf 10805747849) (lf 900814493943660588) (lf 10805747849) (lf 10805747849)) (node (lf 1531963) (lf 7379535399074901999670) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 1103473179177041956) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 882795693897973796) (lf 3211601) (lf 3211601))) (node (node (lf 1297071879269629968) (lf 125359359230052) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115288670369) (lf 1026922976333447226) (lf 106115288670369) (lf 106115288670369)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999)) (node (lf 94568470110252) (lf 999907981276201030) (lf 94568470110252) (lf 94568470110252)))) (node (node (node (lf 1122313) (lf 136347495333899) (lf 1122313) (lf 1122313)) (node (lf 10920940888539839889416) (lf 126450683002920) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 118760746303684) (lf 15034122346) (lf 118760746303684) (lf 118760746303684)) (node (lf 140204243271902) (lf 8191327221019652587528) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1812111379) (lf 136353670062200) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 9150620983040286703660) (lf 12953460881) (lf 12953460881)) (node (lf 103367511405016791359471638) (lf 1103492968776024076) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162411) (lf 909809595080851478) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 10469851188) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 8486403093894271664182) (lf 12953559227) (lf 12953559227)) (node (lf 1099008066820260036) (lf 134702523826218) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375461) (lf 972878685722574886) (lf 3375461) (lf 3375461))) (node (node (lf 123708011454609) (lf 819749693805658152) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161600707) (lf 8412616123096857378880) (lf 14161600707) (lf 14161600707)) (node (lf 15973843120) (lf 7453178234893030866952) (lf 15973843120) (lf 15973843120)) (node (lf 125354795368459) (lf 8191327250706466537534) (lf 125354795368459) (lf 125354795368459))))) (node (node (node (node (lf 1138821) (lf 109960491499560) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 136347495333928) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 1117015865776078912) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 747672310303211528) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 1035930178205564986) (lf 1155085) (lf 1155085)) (node (lf 11068262641749675245580) (lf 123156845461548) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495239061718728716) (lf 136347495776342) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 3178765) (lf 6494019602851450667020) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 125351439925259) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437260579116744491030) (lf 123158724673588) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14899888282) (lf 1103469879702585366) (lf 14899888282) (lf 14899888282)) (node (lf 3359031) (lf 747685504442744864) (lf 3359031) (lf 3359031))) (node (node (lf 846764701413228692) (lf 105563585953856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691405495) (lf 1026920777712959542) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407143297191) (lf 134703328591940) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 7305703380186586021930) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409359877) (lf 900814492534374444) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546787) (lf 102261695397928) (lf 30239321546787) (lf 30239321546787)) (node (lf 1035941177416278150) (lf 1144030867007455304) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114783975) (lf 909828288926007304) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187975) (lf 105560230330379) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 864785692227010604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 9372063008604333998182) (lf 16040845519) (lf 16040845519)) (node (lf 3293461) (lf 6493992585651732906004) (lf 3293461) (lf 3293461))) (node (node (lf 100615985488019) (lf 10469408808) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 125359358771252) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144037465621381278) (lf 1103500666297057306) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3547567) (lf 7010528450110397169700) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 15034122396) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 8412616119798322495546) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139051561) (lf 6272523563778688778248) (lf 57731139051561) (lf 57731139051561)) (node (lf 3383707) (lf 891817192172601406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 14228217908) (lf 13221666949) (lf 13221666949)) (node (lf 126456052375686) (lf 1035937872303685672) (lf 126456052375686) (lf 126456052375686)) (node (lf 57730333745221) (lf 9150620998433449492552) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007229) (lf 8191237149027105013768) (lf 2007229) (lf 2007229))) (node (node (lf 5435957257) (lf 1144024265575612488) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622125) (lf 1144030865128407084) (lf 35737416622125) (lf 35737416622125)) (node (lf 9002984002601856041108) (lf 1103500665089097736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326241) (lf 828753600967917590) (lf 3326241) (lf 3326241))) (node (node (lf 14563844233) (lf 1035922482765021228) (lf 14563844233) (lf 14563844233)) (node (lf 1414164371814629402) (lf 9150422830154240180278) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1035953273856082082) (lf 1103489671851704356) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277139) (lf 90166933454884) (lf 3277139) (lf 3277139))) (node (node (lf 123705863954589) (lf 139653010391166) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194036617376) (lf 123157785428026) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69826438291535) (lf 7305586267904576503816) (lf 69826438291535) (lf 69826438291535)) (node (lf 100066028249142) (lf 111063023288394) (lf 100066028249142) (lf 100066028249142)))) (node (node (node (lf 79791760605864921497911300) (lf 123157517230134) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 136354475212840) (lf 58827831894059) (lf 58827831894059)) (node (lf 118760746303624) (lf 125358553514084) (lf 118760746303624) (lf 118760746303624)) (node (lf 3162371) (lf 6051225687487578062860) (lf 3162371) (lf 3162371))) (node (node (lf 5570224147) (lf 126450683002891) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 100061329932340) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493385) (lf 134699570495500) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326251) (lf 999881587628425238) (lf 3326251) (lf 3326251))) (node (node (lf 87421711769747) (lf 116560447635510) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559197) (lf 1026937275487649846) (lf 12953559197) (lf 12953559197)) (node (lf 1099008066820014244) (lf 134701583761450) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539301) (lf 7305766428382346068006) (lf 3539301) (lf 3539301))) (node (node (lf 2885984291) (lf 116559775629352) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 116561118150720) (lf 1613893) (lf 1613893)) (node (lf 974899) (lf 720650712538939400) (lf 974899) (lf 974899)) (node (lf 10469851143) (lf 972885277557784644) (lf 10469851143) (lf 10469851143)))))) (node (node (node (node (node (lf 90117) (lf 139648446742539) (lf 972886377069412422) (lf 90117)) (node (lf 12013838499) (lf 94565113888808) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 1117009268706312256) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007267) (lf 7010501413119470108680) (lf 2007267) (lf 2007267))) (node (node (lf 13490069641) (lf 1116992772475125814) (lf 13490069641) (lf 13490069641)) (node (lf 94569476931722) (lf 1144039658134208552) (lf 94569476931722) (lf 94569476931722)) (node (lf 12175328513094792527882) (lf 1144040763417411686) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3285391) (lf 693631315408535564) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 126458870415371) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 116560715268148) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 1103472078591655956) (lf 16711885013) (lf 16711885013)) (node (lf 3522861) (lf 7010510430214329516058) (lf 3522861) (lf 3522861))) (node (node (lf 102815008776339) (lf 100066027978806) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356244527) (lf 123157516828726) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029808365639) (lf 134703731900490) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539303) (lf 891803991053746214) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1204359) (lf 15032713227) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 116560446799912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 9371972915721065496640) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121147479) (lf 7010528434717234380808) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293082253) (lf 900825487650652224) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 954863188103839788) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 126458870448230) (lf 7449747535) (lf 7449747535)) (node (lf 3326221) (lf 101164465848332) (lf 3326221) (lf 3326221))) (node (node (lf 954848892909928580) (lf 126450951569419) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091763) (lf 14227783732) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364418639) (lf 1103486372377247766) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359035) (lf 891800694129475616) (lf 3359035) (lf 3359035))) (node (node (lf 2214846491) (lf 1116998271174115392) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117023) (lf 1116992771199942710) (lf 140200686117023) (lf 140200686117023)) (node (lf 1108012517094375590) (lf 134703731048522) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375481) (lf 909820590197129258) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483200005) (lf 1026915279751708683) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199971) (lf 105558888153128) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259987013) (lf 1117002666804428872) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528440295513) (lf 7231979435594699227144) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302663) (lf 109960223178824) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 954873083708637228) (lf 3288719403) (lf 3288719403)) (node (lf 1522263958621798418) (lf 1103466580228128776) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3293463) (lf 882786897804951572) (lf 3293463) (lf 3293463))) (node (node (lf 14563860629) (lf 15033663528) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651826838) (lf 1035953265466703924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958062240) (lf 1103486373048336416) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293511) (lf 7010555471708161441828) (lf 3293511) (lf 3293511))) (node (node (lf 14966579355) (lf 139652205084798) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421873) (lf 116560715497530) (lf 106115691421873) (lf 106115691421873)) (node (lf 1630363545429098570) (lf 828743704423596040) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 10470121479) (lf 1071961177267748926) (lf 10470121479) (lf 10470121479)))) (node (node (node (lf 188423) (lf 125351036878859) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 15034122280) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 15034122326) (lf 57729796874249) (lf 57729796874249)) (node (lf 1720444884563640414) (lf 8191246156226359771144) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805715085) (lf 15034122251) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 1117015864433901612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 1103466580496564236) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211559) (lf 909828289865531414) (lf 3211559) (lf 3211559))) (node (node (lf 14564139145) (lf 105563585773620) (lf 14564139145) (lf 14564139145)) (node (lf 105015911276699) (lf 8486367065097252634678) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603338648727339076) (lf 1103503965503078436) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3277145) (lf 828759099599880230) (lf 3277145) (lf 3277145))) (node (node (lf 15100813469) (lf 126454307045478) (lf 15100813469) (lf 15100813469)) (node (lf 5570601027) (lf 9371972912422530613306) (lf 5570601027) (lf 5570601027)) (node (lf 16040911055) (lf 675614717875765256) (lf 16040911055) (lf 16040911055)) (node (lf 109961632866376) (lf 122058139566174) (lf 109961632866376) (lf 109961632866376))))) (node (node (node (node (lf 155659) (lf 9328558120) (lf 1071965570348154950) (lf 155659)) (node (lf 15235080355) (lf 105557411659816) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 1035933474257289280) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023635) (lf 6272640657369000624136) (lf 2023635) (lf 2023635))) (node (node (lf 221195) (lf 116560715931706) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 139646433312808) (lf 1417261) (lf 1417261)) (node (lf 5436432397) (lf 126458870415446) (lf 5436432397) (lf 5436432397)) (node (lf 3383707) (lf 6272631652368769122316) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 136354475335800) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856932) (lf 116561117970484) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711885001) (lf 1103486372243030036) (lf 16711885001) (lf 16711885001)) (node (lf 3309873) (lf 8191210137324945391642) (lf 3309873) (lf 3309873))) (node (node (lf 6862900449933387776138) (lf 900822190525055034) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356211743) (lf 1144014369366655030) (lf 35738356211743) (lf 35738356211743)) (node (lf 108203214782563847118798918) (lf 16443179112) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3441003) (lf 8781559997477323096102) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 126452897726504) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 100062672109608) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768159698950) (lf 9372062987713613070400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523800631) (lf 8191120055436793167880) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 105562176667712) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 819749697295401004) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 139653010145386) (lf 7449731143) (lf 7449731143)) (node (lf 3260687) (lf 909804097522712588) (lf 3260687) (lf 3260687))) (node (node (lf 10256777031044682629126) (lf 1144040757645852683) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 14227947572) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321423) (lf 134700241387542) (lf 15101321423) (lf 15101321423)) (node (lf 3522875) (lf 6272640672762163413028) (lf 3522875) (lf 3522875))) (node (node (lf 2080595991) (lf 123158725361736) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833759) (lf 864793388808405050) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731273498697) (lf 16442523728) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473785) (lf 855780693203468336) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000343173) (lf 1116987273641295883) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 105560230330408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 123158724952136) (lf 44535120453641) (lf 44535120453641)) (node (lf 206716307046488) (lf 8191210127429340741640) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1187857) (lf 1026930675532202056) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 8486403088396713525292) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 1103475376321282056) (lf 1728707) (lf 1728707)) (node (lf 3244315) (lf 909808495569223700) (lf 3244315) (lf 3244315))) (node (node (lf 12416376969) (lf 136349911810088) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 1117019159478976564) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 1103500666699710496) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 101166076264484) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 10469851222) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 1117009268303659066) (lf 106115691323553) (lf 106115691323553)) (node (lf 1941733) (lf 7969660047360073564168) (lf 1941733) (lf 1941733)) (node (lf 10470121512) (lf 107764488405060) (lf 10470121512) (lf 10470121512)))) (node (node (node (lf 1237127) (lf 9060565044) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 139652204838952) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 139652204838998) (lf 110514274869385) (lf 110514274869385)) (node (lf 140204310388927) (lf 8191264170624869285896) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879587985) (lf 14227947531) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 9150611975841031946284) (lf 106114751766673) (lf 106114751766673)) (node (lf 65427317907479) (lf 134702523580428) (lf 65427317907479) (lf 65427317907479)) (node (lf 3408169) (lf 891795194960723990) (lf 3408169) (lf 3408169))) (node (node (lf 972878684649324680) (lf 15033663540) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 855787295844155546) (lf 900819986804178998) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1603338648727093284) (lf 1103500667102363686) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3318163) (lf 891813892429758502) (lf 3318163) (lf 3318163))) (node (node (lf 12953329809) (lf 139648446742634) (lf 12953329809) (lf 12953329809)) (node (lf 14161584323) (lf 954873085050814528) (lf 14161584323) (lf 14161584323)) (node (lf 16040960177) (lf 7010456377123196321800) (lf 16040960177) (lf 16040960177)) (node (lf 14228357259) (lf 8191246185913173721150) (lf 14228357259) (lf 14228357259))))) (node (node (node (node (lf 548899) (lf 105557411561483) (lf 999917871512141912) (lf 548899)) (node (lf 1351717) (lf 125351036878888) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1026943873228505152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1728691) (lf 7231871349203642138632) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 1026922976333217803) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 864785690750517292) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436383245) (lf 126450951569494) (lf 5436383245) (lf 5436383245)) (node (lf 3260681) (lf 828753600296828940) (lf 3260681) (lf 3260681))) (node (node (lf 151734014066692) (lf 139653010251902) (lf 151734014066692) (lf 151734014066692)) (node (lf 1499191) (lf 1035933474257109044) (lf 1499191) (lf 1499191)) (node (lf 14966939803) (lf 1103503964429336596) (lf 14966939803) (lf 14966939803)) (node (lf 3424565) (lf 7305649331493499338784) (lf 3424565) (lf 3424565))) (node (node (lf 103914386186381) (lf 1116994972639232058) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216672815) (lf 1117015865104990262) (lf 69823216672815) (lf 69823216672815)) (node (lf 127008828350631) (lf 1103492972534120516) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309935) (lf 972868785957175334) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597603) (lf 136348770959400) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 116560715268136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927851487757353094) (lf 1035944475950366792) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 17114800375) (lf 855785093397463048) (lf 17114800375) (lf 17114800375))) (node (node (lf 647215) (lf 1026926277485690944) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 8412553061706957799468) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 9372063007504822370404) (lf 16040714443) (lf 16040714443)) (node (lf 3195157) (lf 972854492306014220) (lf 3195157) (lf 3195157))) (node (node (lf 10671546515) (lf 139647305891946) (lf 10671546515) (lf 10671546515)) (node (lf 100617327796375) (lf 126450683002932) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862815) (lf 1103472078994309146) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408193) (lf 747687705076613156) (lf 3408193) (lf 3408193))) (node (node (lf 6375596055) (lf 1117002669220626504) (lf 6375596055) (lf 6375596055)) (node (lf 1144019871287656606) (lf 954873084648161338) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 57731273269289) (lf 5534653800828964536328) (lf 57731273269289) (lf 57731273269289)) (node (lf 3219847) (lf 96764003221552) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 109960223064116) (lf 11074117765) (lf 11074117765)) (node (lf 100066766635142) (lf 109956934729768) (lf 100066766635142) (lf 100066766635142)) (node (lf 48933703852101) (lf 9150611991234194735176) (lf 48933703852101) (lf 48933703852101)) (node (lf 1121531563521802424) (lf 7453367386077380771848) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957261) (lf 109960223342664) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 1026937274816561196) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 1103490769484300296) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211553) (lf 8191048005539336503318) (lf 3211553) (lf 3211553))) (node (node (lf 12416458901) (lf 116559776546860) (lf 12416458901) (lf 12416458901)) (node (lf 34638576115755) (lf 1008908583326662710) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 1103475378200330276) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 891802891542118436) (lf 3244369) (lf 3244369))) (node (node (lf 1297071879269629968) (lf 126458870857830) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 869299194305118384) (lf 1035930175722405946) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69826438324327) (lf 6272568599774962565128) (lf 69826438324327) (lf 69826438324327)) (node (lf 10469408779) (lf 108864000032838) (lf 10469408779) (lf 10469408779)))) (node (node (node (lf 40134926016521) (lf 136348770959412) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940892388331913224) (lf 125359358771240) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 972888033719779464) (lf 136354475966584) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140204243271870) (lf 972852293282758664) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3422724115) (lf 139652204945534) (lf 3422724115) (lf 3422724115)) (node (lf 105564995944592) (lf 1116987273641803820) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 134699570298892) (lf 1777753) (lf 1777753)) (node (lf 3195179) (lf 972859988790345750) (lf 3195179) (lf 3195179))) (node (node (lf 10404224882845061103626) (lf 136349911810100) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685107373) (lf 900819988146356278) (lf 12685107373) (lf 12685107373)) (node (lf 1099008066820260004) (lf 1103489672254357546) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391845) (lf 999900283486847014) (lf 3391845) (lf 3391845))) (node (node (lf 8265006124671624773776) (lf 837764092583575592) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 8486403099391829803072) (lf 15235342531) (lf 15235342531)) (node (lf 1949872) (lf 693629114774667272) (lf 1949872) (lf 1949872)) (node (lf 125354795688036) (lf 891820483728162884) (lf 125354795688036) (lf 125354795688036))))) (node (node (node (node (lf 1204357) (lf 14228185128) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 139646432870440) (lf 55528894308389) (lf 55528894308389)) (node (lf 47833655337027) (lf 1144037463540351040) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007253) (lf 8191102041038283653128) (lf 2007253) (lf 2007253))) (node (node (lf 3020038157) (lf 102261695397899) (lf 3020038157) (lf 3020038157)) (node (lf 1351104630041640972) (lf 1026915279751774252) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 1035953273654001764) (lf 1695823) (lf 1695823)) (node (lf 3195149) (lf 7453250294686092181516) (lf 3195149) (lf 3195149))) (node (node (lf 10537312389) (lf 1117018059967332363) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 1035937872303685684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14899822746) (lf 1103472078725873686) (lf 14899822746) (lf 14899822746)) (node (lf 3408183) (lf 7305703374689027883040) (lf 3408183) (lf 3408183))) (node (node (lf 846764701413228684) (lf 123158188490816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691405471) (lf 9150611981338590085174) (lf 106115691405471) (lf 106115691405471)) (node (lf 135805189808295) (lf 134703462613062) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391859) (lf 7453277332776530870314) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483101701) (lf 123156846141484) (lf 2483101701) (lf 2483101701)) (node (lf 56627600613411) (lf 1116994970222805032) (lf 56627600613411) (lf 56627600613411)) (node (lf 1035941177349128326) (lf 123158724788296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114783927) (lf 101164197216264) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302673) (lf 1116998268757737483) (lf 1302673) (lf 1302673)) (node (lf 8707655931444491223180) (lf 1008911881190506540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513254010252492816) (lf 1144050653250650218) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3162391) (lf 738671709728833556) (lf 3162391) (lf 3162391))) (node (node (lf 819742003734659206) (lf 100066027552808) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 126458870415412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179297) (lf 1103472079396962336) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162439) (lf 7231889378995314442276) (lf 3162439) (lf 3162439))) (node (node (lf 12819112095) (lf 125358553923684) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 8486403096093294919738) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500509225) (lf 7010393326728413020168) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408255) (lf 909831590682116158) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221798021) (lf 9060401204) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 109958276907048) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 9371981927318366765128) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941693) (lf 882780300735184904) (lf 1941693) (lf 1941693))) (node (node (lf 3288604689) (lf 1144024265844047944) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622121) (lf 1026915279752052780) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098995421161226388) (lf 1103503963624030216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195173) (lf 7010510428015306260502) (lf 3195173) (lf 3195173))) (node (node (lf 14564139157) (lf 94568469839916) (lf 14564139157) (lf 14564139157)) (node (lf 1414164371814563866) (lf 954868686333149238) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876069) (lf 1103490771363348516) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 972867686445547556) (lf 3359063) (lf 3359063))) (node (node (lf 12953329823) (lf 1035953269090599012) (lf 12953329823) (lf 12953329823)) (node (lf 869298094524989600) (lf 1117015865373425722) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 69826438291503) (lf 7453160220494521352200) (lf 69826438291503) (lf 69826438291503)) (node (lf 102265050841099) (lf 118759604551760) (lf 102265050841099) (lf 102265050841099)))) (node (node (node (lf 9740205152082650513412) (lf 1035927976698888203) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 58827831861283) (lf 139653010145320) (lf 58827831861283) (lf 58827831861283)) (node (lf 118760746287240) (lf 1117018066141511780) (lf 118760746287240) (lf 118760746287240)) (node (lf 3187075) (lf 6125012663782550487052) (lf 3187075) (lf 3187075))) (node (node (lf 3422773267) (lf 136348770959446) (lf 3422773267) (lf 3422773267)) (node (lf 3557187603) (lf 123157516566580) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930389) (lf 1103512759985618956) (lf 136904298930389) (lf 136904298930389)) (node (lf 3375405) (lf 1071939182069088278) (lf 3375405) (lf 3375405))) (node (node (lf 102815008792731) (lf 100066027814966) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 1035944474742407222) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 1103512761998884906) (lf 1892455) (lf 1892455)) (node (lf 3359079) (lf 7453340380972290916390) (lf 3359079) (lf 3359079))) (node (node (lf 2886000675) (lf 94563771711528) (lf 2886000675) (lf 2886000675)) (node (lf 55530236715075) (lf 123159530963008) (lf 55530236715075) (lf 55530236715075)) (node (lf 811059) (lf 6125057697579801018376) (lf 811059) (lf 811059)) (node (lf 10469851147) (lf 107759119499332) (lf 10469851147) (lf 10469851147)))))) (node (node (node (node (node (lf 155653) (lf 94560953106443) (lf 108858631127110) (lf 155653)) (node (lf 15235063971) (lf 1116987273641295912) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 1144030866470584384) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007251) (lf 7305649318299359805448) (lf 2007251) (lf 2007251))) (node (node (lf 900799099506311300) (lf 864793387331960843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102266125508746) (lf 1117019159478976552) (lf 102266125508746) (lf 102266125508746)) (node (lf 13893198019) (lf 136353669906538) (lf 13893198019) (lf 13893198019)) (node (lf 3318163) (lf 8781343810401557757964) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 15033491562) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 123157785034804) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 1103473178103300116) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178801) (lf 7231889373497756303386) (lf 3178801) (lf 3178801))) (node (node (lf 10671579283) (lf 1116992773615976502) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 1026920777310191670) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808365607) (lf 16443179088) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309929) (lf 7969885243834116915238) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335431) (lf 125351036780551) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 123157516566568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 1035933474525855808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147447) (lf 7231889363602151653384) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 900825483422728203) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 819749695953223724) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1117019166458445926) (lf 5302214727) (lf 5302214727)) (node (lf 3162383) (lf 855760900383555596) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 126453166194790) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 15034122292) (lf 101717107957927) (lf 101717107957927)) (node (lf 1576312102153994270) (lf 1103489670912180246) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3391803) (lf 909815092638990368) (lf 3391803) (lf 3391803))) (node (node (lf 2214846487) (lf 1144019868938387520) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 9372062982216054931510) (lf 105015911309471) (lf 105015911309471)) (node (lf 1108016365720617126) (lf 134703731245130) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408249) (lf 972870984980430890) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630683653) (lf 1026915282369413164) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137507) (lf 123158187737128) (lf 56628540137507) (lf 56628540137507)) (node (lf 40136939708425) (lf 1144024264971305032) (lf 40136939708425) (lf 40136939708425)) (node (lf 1693419988264484952) (lf 7305766411889671651336) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695879) (lf 109960491614280) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 900814489246040108) (lf 3288719399) (lf 3288719399)) (node (lf 1745107) (lf 1103469878763061256) (lf 1745107) (lf 1745107)) (node (lf 3326231) (lf 891794095449096212) (lf 3326231) (lf 3326231))) (node (node (lf 10805764233) (lf 125354795368488) (lf 10805764233) (lf 10805764233)) (node (lf 9076653868811560468630) (lf 125351439925300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101264032) (lf 1103489671583268896) (lf 15101264032) (lf 15101264032)) (node (lf 3342663) (lf 792723701350400036) (lf 3342663) (lf 3342663))) (node (node (lf 12819095703) (lf 15033663574) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421857) (lf 123159530913850) (lf 106115691421857) (lf 106115691421857)) (node (lf 1630363545429098538) (lf 7231790284410349322248) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 15033491467) (lf 891820490707484740) (lf 15033491467) (lf 15033491467)))) (node (node (node (lf 319495) (lf 125353654517812) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 125358553464872) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 125358553464918) (lf 57730333745161) (lf 57730333745161)) (node (lf 1720444884563640382) (lf 891787499989942280) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879456909) (lf 15034122379) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 1144037462198173740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 1103469879031496716) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 999900282413105174) (lf 3227943) (lf 3227943))) (node (node (lf 828750302433935496) (lf 109961632350260) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911211163) (lf 864791191127326774) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603338648727339044) (lf 134701181108260) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211615) (lf 792724800862027814) (lf 3211615) (lf 3211615))) (node (node (lf 106113677893777) (lf 1117019161895043174) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 9150620990736868098106) (lf 5033746499) (lf 5033746499)) (node (lf 17114718415) (lf 6051225685288554807304) (lf 17114718415) (lf 17114718415)) (node (lf 109961632899144) (lf 130854232637544) (lf 109961632899144) (lf 109961632899144))))) (node (node (node (node (lf 286731) (lf 100064618266664) (lf 111057654382666) (lf 286731)) (node (lf 12013887651) (lf 109955995041832) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276696404162) (lf 105560230510656) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2023603) (lf 6494001586253917896712) (lf 2023603) (lf 2023603))) (node (node (lf 352267) (lf 123157785665594) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 1144050653250650152) (lf 26941055131685) (lf 26941055131685)) (node (lf 5033730061) (lf 15033253974) (lf 5033730061) (lf 5033730061)) (node (lf 3178761) (lf 828752500785184780) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 136354475212811) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856916) (lf 105558888153140) (lf 169328347856916) (lf 169328347856916)) (node (lf 1117015867454554312) (lf 1103490770289606676) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326257) (lf 891797395594592282) (lf 3326257) (lf 3326257))) (node (node (lf 88521223397525) (lf 116560716070970) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956087) (lf 1026943872557416502) (lf 69823350956087) (lf 69823350956087)) (node (lf 108203214782563847118798886) (lf 134706147819630) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457387) (lf 972868784883367974) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 126450682626059) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 1144014369366392872) (lf 125355869642914) (lf 125355869642914)) (node (lf 127007083520195) (lf 116561655021640) (lf 127007083520195) (lf 127007083520195)) (node (lf 7986798679) (lf 828759097586614280) (lf 7986798679) (lf 7986798679))) (node (node (lf 774704907479523466) (lf 123158188318784) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130304007577765) (lf 7379535393577343860780) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 3293455) (lf 999876089399083020) (lf 3293455) (lf 3293455))) (node (node (lf 10256777044238822162438) (lf 1144040758518464614) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 136353669906484) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114603743) (lf 1103500666028621846) (lf 17114603743) (lf 17114603743)) (node (lf 3211583) (lf 6494001601647080685604) (lf 3211583) (lf 3211583))) (node (node (lf 4228112411) (lf 1026930676673052744) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299327646) (lf 1008911882130030650) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 57731273498665) (lf 1103503968992739416) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506553) (lf 891809490222497840) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074084997) (lf 1116987274916986924) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 1116998268757737512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 1117015866312949832) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905775325369) (lf 855758702970912776) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1140957193) (lf 1035937874518523976) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 9150485875051465343020) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 134702523547656) (lf 1728659) (lf 1728659)) (node (lf 3277083) (lf 81370840432660) (lf 3277083) (lf 3277083))) (node (node (lf 14563860617) (lf 139648446742568) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 136347495776308) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 1103503965234642976) (lf 7181492323) (lf 7181492323)) (node (lf 3391821) (lf 101166076461092) (lf 3391821) (lf 3391821))) (node (node (lf 1297071879269629968) (lf 136349911810134) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115557171377) (lf 1144030866067931194) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941677) (lf 666607518621007880) (lf 1941677) (lf 1941677)) (node (lf 94568469331975) (lf 108863999836230) (lf 94568469331975) (lf 94568469331975)))) (node (node (node (lf 1368199) (lf 7113965579) (lf 1368199) (lf 1368199)) (node (lf 57727649128457) (lf 15033090088) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502125705) (lf 125359359688804) (lf 119310502125705) (lf 119310502125705)) (node (lf 140204310257855) (lf 972852292208951304) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1204243) (lf 136353670029432) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 9371972904725949218860) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 1103489670241091596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3457321) (lf 8191246163922941165590) (lf 3457321) (lf 3457321))) (node (node (lf 972878685320429704) (lf 125354795368500) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 846779546229620890) (lf 1008916279908171830) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 125909316706469) (lf 1103503965637296166) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342687) (lf 909828290939273254) (lf 3342687) (lf 3342687))) (node (node (lf 15100813457) (lf 1144050655263965304) (lf 15100813457) (lf 15100813457)) (node (lf 15235326147) (lf 900825484362317888) (lf 15235326147) (lf 15235326147)) (node (lf 1949932) (lf 7231817306008113594376) (lf 1949932) (lf 1949932)) (node (lf 15033663623) (lf 891817186803892286) (lf 15033663623) (lf 15033663623))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922920) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 126450682724392) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276495052932) (lf 1035951072483262528) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108019663920054450) (lf 7305658325498614562824) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1400971) (lf 1026922978950807610) (lf 1400971) (lf 1400971)) (node (lf 11068262641749675245580) (lf 900814488306352172) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 663565) (lf 1117019159478976598) (lf 663565) (lf 663565)) (node (lf 3293449) (lf 7010510422517748121612) (lf 3293449) (lf 3293449))) (node (node (lf 10537312403) (lf 1035953265466703883) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 116561654906932) (lf 30239992635415) (lf 30239992635415)) (node (lf 14161633435) (lf 134700107366420) (lf 14161633435) (lf 14161633435)) (node (lf 3473717) (lf 828753601639006240) (lf 3473717) (lf 3473717))) (node (node (lf 88521223348365) (lf 900825489059938368) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823216672799) (lf 1144037462869262390) (lf 69823216672799) (lf 69823216672799)) (node (lf 135805726941383) (lf 134703328395332) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342703) (lf 828759099868315690) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7158066364012550996100) (lf 139647305891880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 123157785034792) (lf 125355869642884) (lf 125355869642884)) (node (lf 8486430125394151096454) (lf 116561655185480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712130791) (lf 882806691161735176) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 1035933474257109003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 837764095804915756) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1117019159479009382) (lf 14966972615) (lf 14966972615)) (node (lf 3227925) (lf 675621314945531924) (lf 3227925) (lf 3227925))) (node (node (lf 12282159251) (lf 1144050654123114616) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 7114244148) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587343) (lf 1103473178505953306) (lf 17114587343) (lf 17114587343)) (node (lf 3440961) (lf 6494019616045590200356) (lf 3440961) (lf 3440961))) (node (node (lf 6375858207) (lf 1144024266984898632) (lf 6375858207) (lf 6375858207)) (node (lf 1144019321196298398) (lf 900822185827434554) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 66527500738633) (lf 5682227753418909384712) (lf 66527500738633) (lf 66527500738633)) (node (lf 3416479) (lf 1071953475720249392) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 109955995041803) (lf 13221601413) (lf 13221601413)) (node (lf 126455045701766) (lf 123158724673576) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874309) (lf 9371972920119112007752) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905573990584) (lf 882780299124572168) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214731785) (lf 1117002667811340360) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 116559776137260) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109380) (lf 1103492968507588616) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244321) (lf 7305631311597431685142) (lf 3244321) (lf 3244321))) (node (node (lf 14563942549) (lf 123156846313516) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 8412553067204515938358) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 134702523777060) (lf 15504007363) (lf 15504007363)) (node (lf 3260753) (lf 7969885242734605287460) (lf 3260753) (lf 3260753))) (node (node (lf 10805829789) (lf 15033663594) (lf 10805829789) (lf 10805829789)) (node (lf 869299194305118368) (lf 1026943872825851962) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61030076833871) (lf 828744803935240200) (lf 61030076833871) (lf 61030076833871)) (node (lf 10470121524) (lf 1071965575314260038) (lf 10470121524) (lf 10470121524)))) (node (node (node (lf 9740061023700435124228) (lf 900819990092513334) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 126458870415400) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 139653010849918) (lf 110514207752328) (lf 110514207752328)) (node (lf 140204243140798) (lf 999873891047030792) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5570207763) (lf 15033491542) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 900819985864507444) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1103500665357533196) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244331) (lf 82470352060438) (lf 3244331) (lf 3244331))) (node (node (lf 1270031589404983306) (lf 139648446742580) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12685107357) (lf 9371846809433940754486) (lf 12685107357) (lf 12685107357)) (node (lf 1099004218327990436) (lf 1103490771766001706) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424613) (lf 101166210678822) (lf 3424613) (lf 3424613))) (node (node (lf 1335331) (lf 864785690750451752) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 9150485886046581620800) (lf 14161633475) (lf 14161633475)) (node (lf 1933488) (lf 8191047997842755108872) (lf 1933488) (lf 1933488)) (node (lf 126454307012619) (lf 7969885260326791331908) (lf 126454307012619) (lf 126454307012619))))) (node (node (node (node (lf 1335429) (lf 5771689991) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 837769590141796392) (lf 29140078338053) (lf 29140078338053)) (node (lf 56629748359235) (lf 8486529200181396406336) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023543) (lf 747672311913824264) (lf 2023543) (lf 2023543))) (node (node (lf 3020005381) (lf 102263910383674) (lf 3020005381) (lf 3020005381)) (node (lf 1351106279510409228) (lf 94565113954348) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 125359358820452) (lf 5436465227) (lf 5436465227)) (node (lf 3244301) (lf 792710507210866700) (lf 3244301) (lf 3244301))) (node (node (lf 14295474325) (lf 1117018061242564708) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 109958276907060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14094516378) (lf 1103473178237517846) (lf 14094516378) (lf 14094516378)) (node (lf 3424567) (lf 792721502327144480) (lf 3424567) (lf 3424567))) (node (node (lf 846763051944411276) (lf 1026926278626541632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140200686117051) (lf 9371972910223507357750) (lf 140200686117051) (lf 140200686117051)) (node (lf 1108016365720846534) (lf 1103500669249847366) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424627) (lf 855785095679164458) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630585349) (lf 123156845395979) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 1144016568389681192) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 1026930672914841672) (lf 1646665) (lf 1646665)) (node (lf 16577781943) (lf 972878683709308936) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 1116998270033264704) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 8412580083304722071596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 3211543) (lf 828753600833699860) (lf 3211543) (lf 3211543))) (node (node (lf 10805764245) (lf 109961632350248) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925158) (lf 15033253940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101313240) (lf 1103473178908606496) (lf 15101313240) (lf 15101313240)) (node (lf 3211591) (lf 7453250307880231714852) (lf 3211591) (lf 3211591))) (node (node (lf 14966595743) (lf 126458065551462) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028256) (lf 900822187169611834) (lf 175926223028256) (lf 175926223028256)) (node (lf 13282128667113555558440) (lf 7305541231908302716936) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3441023) (lf 104465953325118) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7231862348606289805445) (lf 15033491508) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 1117002666804314152) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1117002666804592712) (lf 57729259970569) (lf 57729259970569)) (node (lf 16376496316) (lf 7453376393276635529224) (lf 16376496316) (lf 16376496316))) (node (node (lf 5436088337) (lf 14228185174) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 1035922479141011500) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098997070629994644) (lf 134699302060040) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260709) (lf 8191102048734865047574) (lf 3260709) (lf 3260709))) (node (node (lf 12416458889) (lf 1116987276057837612) (lf 12416458889) (lf 12416458889)) (node (lf 1414162721943142426) (lf 864791189785149494) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139264549) (lf 1103492970386636836) (lf 57731139264549) (lf 57731139264549)) (node (lf 3490135) (lf 6494019617145101828134) (lf 3490135) (lf 3490135))) (node (node (lf 15100813471) (lf 125354795417700) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 1144037463137697850) (lf 1597507) (lf 1597507)) (node (lf 13503516619794991923246) (lf 675614716265152520) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 102265051504698) (lf 12348883024) (lf 102265051504698) (lf 102265051504698)))) (node (node (node (lf 9740205152083120300038) (lf 1035927979182309430) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90067113590792198824411146) (lf 1035953265466703912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 1144039663905783908) (lf 1663051) (lf 1663051)) (node (lf 3195139) (lf 6272586616372495335436) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 139647037456470) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 1026920777309929524) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 1103464382010146836) (lf 15101272277) (lf 15101272277)) (node (lf 3391789) (lf 6272631660065350516762) (lf 3391789) (lf 3391789))) (node (node (lf 10671595675) (lf 123157517402166) (lf 10671595675) (lf 10671595675)) (node (lf 864795044787617948) (lf 116560447225910) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 61029942616135) (lf 134702926594110) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408231) (lf 8191210143922015158310) (lf 3408231) (lf 3408231))) (node (node (lf 3422871587) (lf 123156845396008) (lf 3422871587) (lf 3422871587)) (node (lf 6778593349) (lf 1026937276158738496) (lf 6778593349) (lf 6778593349)) (node (lf 679987) (lf 6272631650169745866760) (lf 679987) (lf 679987)) (node (lf 10470121578) (lf 972885278631592004) (lf 10470121578) (lf 10470121578)))))) (node (node (node (node (node (lf 548869) (lf 94567328481320) (lf 972886378143219782) (lf 548869)) (node (lf 11476983971) (lf 1144008871808172072) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 123158187917376) (lf 117111478853765) (lf 117111478853765)) (node (lf 2007219) (lf 738665111048454152) (lf 2007219) (lf 2007219))) (node (node (lf 1138699) (lf 900822189115768890) (lf 1138699) (lf 1138699)) (node (lf 837764100167843978) (lf 1144040757645852712) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113263322349706) (lf 1144050659022061688) (lf 113263322349706) (lf 113263322349706)) (node (lf 3449251) (lf 7305631306099873546252) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 15033253899) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1026922976333217844) (lf 12550824083) (lf 12550824083)) (node (lf 15101272265) (lf 1103475377126588436) (lf 15101272265) (lf 15101272265)) (node (lf 3211569) (lf 7453250302382673575962) (lf 3211569) (lf 3211569))) (node (node (lf 12550660251) (lf 1144014371380248630) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 1035927976699150390) (lf 69823350956091) (lf 69823350956091)) (node (lf 56631493189671) (lf 134704671424600) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359083) (lf 8191246172719034187814) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 125351036780555) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 1026920777309929512) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 9150620994035402981440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523800679) (lf 7305676339897124077576) (lf 8523800679) (lf 8523800679))) (node (node (lf 6346382602072256233604) (lf 116561117970439) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 1008906383632285740) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 1144040764222718054) (lf 6375989323) (lf 6375989323)) (node (lf 3211535) (lf 855760901994168332) (lf 3211535) (lf 3211535))) (node (node (lf 47832447049751) (lf 1117019159478976523) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 125358553464884) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357382309134366) (lf 1103490770423824406) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3440955) (lf 87967910199328) (lf 3440955) (lf 3440955))) (node (node (lf 4228128799) (lf 116561655595080) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866551) (lf 7379562422871689527354) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870067985174806694) (lf 134704670638160) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424633) (lf 855785096081817648) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630814725) (lf 1035922479140667403) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 1026926274868150312) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 1026943873765376072) (lf 48933703852103) (lf 48933703852103)) (node (lf 206716307161192) (lf 7453340364479616499720) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695903) (lf 123158725189704) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 1008916279237083180) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1103472077786349576) (lf 14295916739) (lf 14295916739)) (node (lf 3162395) (lf 7969885233938512265236) (lf 3162395) (lf 3162395))) (node (node (lf 12416458903) (lf 126454307012648) (lf 12416458903) (lf 12416458903)) (node (lf 12953526455) (lf 1117018059967332404) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 1103490771094913056) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 855785095276511268) (lf 3457353) (lf 3457353))) (node (node (lf 14966579351) (lf 125354795368534) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 1026937275756085306) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630361895557480490) (lf 7305577260705321746440) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 126452897726475) (lf 107764488208452) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 581639) (lf 126450682724363) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 126458065109032) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527523827993837576) (lf 126458065109078) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1720444884563509310) (lf 8781541966586139164680) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805715081) (lf 125358553464843) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 8486529189186280128556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470487) (lf 1103472078054785036) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260711) (lf 101165136936982) (lf 3260711) (lf 3260711))) (node (node (lf 972865490509791368) (lf 14228357172) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 855787295844221098) (lf 9150449851752004452406) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 13134550210374361710628) (lf 134702523793446) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244383) (lf 855785095410728998) (lf 3244383) (lf 3244383))) (node (node (lf 123705863938193) (lf 1144040759659315302) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 1116994970223198266) (lf 13356277955) (lf 13356277955)) (node (lf 140203773452495) (lf 6125012661583527231496) (lf 140203773452495) (lf 140203773452495)) (node (lf 14228357127) (lf 891817185193279550) (lf 14228357127) (lf 14228357127))))) (node (node (node (node (lf 548875) (lf 100064886702120) (lf 972888577166475338) (lf 548875)) (node (lf 15235113123) (lf 14227505192) (lf 15235113123) (lf 15235113123)) (node (lf 954873085387358340) (lf 1116998268757917760) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 123157785034763) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 819749693805723692) (lf 26941055131661) (lf 26941055131661)) (node (lf 614413) (lf 1035953265466703958) (lf 614413) (lf 614413)) (node (lf 3211529) (lf 7010501415318493364236) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 136354475368568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 123158187737140) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967005387) (lf 134700107169812) (lf 14967005387) (lf 14967005387)) (node (lf 3375413) (lf 972862188887408666) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397517) (lf 123157785837626) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 1035951071812173878) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214755541699262988326) (lf 1103500668712976446) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539307) (lf 91266445082662) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335443) (lf 126453166161960) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 864793387331960872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486189767) (lf 123159531028552) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986798647) (lf 792708306576998408) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 123158187737099) (lf 253969) (lf 253969)) (node (lf 103915728511117) (lf 954865387127128108) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 9371981942711529554020) (lf 13893198023) (lf 13893198023)) (node (lf 3326223) (lf 76972793921548) (lf 3326223) (lf 3326223))) (node (node (lf 10256777044239291965446) (lf 136347495776267) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841255) (lf 139652204838964) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321375) (lf 1103503964563554326) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 1035937875927810120) (lf 6375596059) (lf 6375596059)) (node (lf 1144019871287689398) (lf 8412580091001303466042) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 66527500755017) (lf 134704670769240) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539321) (lf 909823888732012592) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221568645) (lf 105557411659787) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1144019866924613672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1144037464077221960) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905708437720) (lf 8781505937789120135176) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214731789) (lf 1035937872303685643) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 9371846803936382615596) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 1103486371437723656) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326235) (lf 972858890352525332) (lf 3326235) (lf 3326235))) (node (node (lf 14564139159) (lf 94568469397548) (lf 14564139159) (lf 14564139159)) (node (lf 136352328261814) (lf 139646433312820) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 134700912672800) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 1071957877390688292) (lf 3178833) (lf 3178833))) (node (node (lf 158331889238032) (lf 139648446742614) (lf 158331889238032) (lf 158331889238032)) (node (lf 106115557105825) (lf 123157785264186) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676909) (lf 5903633718300100444168) (lf 15906676909) (lf 15906676909)) (node (lf 94568469331979) (lf 972886383511928902) (lf 94568469331979) (lf 94568469331979)))) (node (node (node (lf 1630343) (lf 9329000500) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331929636) (lf 125351037157416) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 119310502109321) (lf 126458871316582) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773386943) (lf 74773770665992) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1543675923) (lf 136353669906443) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 1035922479409578028) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 1103490769752735756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522857) (lf 891795196571336726) (lf 3522857) (lf 3522857))) (node (node (lf 972878685320413320) (lf 126454307012660) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 855786745484361882) (lf 8412616117599299239990) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 130307497435301) (lf 134701315325990) (lf 130307497435301) (lf 130307497435301)) (node (lf 3514795) (lf 101166210482214) (lf 3514795) (lf 3514795))) (node (node (lf 15101075617) (lf 94561490010152) (lf 15101075617) (lf 15101075617)) (node (lf 13624729795) (lf 1008916280579260480) (lf 13624729795) (lf 13624729795)) (node (lf 15973843120) (lf 7305604282303086018568) (lf 15973843120) (lf 15973843120)) (node (lf 15033663499) (lf 104460584615998) (lf 15033663499) (lf 15033663499))))) (node (node (node (node (lf 1106053) (lf 109960223064104) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 7113965608) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276696404100) (lf 123158188081216) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2040053) (lf 7453232278088559411208) (lf 2040053) (lf 2040053))) (node (node (lf 1663115) (lf 1035930175722176523) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458404) (lf 116559775694892) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 565261) (lf 1144040757645852758) (lf 565261) (lf 565261)) (node (lf 3326217) (lf 747674509326467084) (lf 3326217) (lf 3326217))) (node (node (lf 14295408787) (lf 1035953267949748324) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 109956934729780) (lf 34638307581975) (lf 34638307581975)) (node (lf 14899888330) (lf 1103466581167652886) (lf 14899888330) (lf 14899888330)) (node (lf 3522869) (lf 7305658338692754096160) (lf 3522869) (lf 3522869))) (node (node (lf 720662262378037388) (lf 116561118724160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96114251522628260181950494) (lf 8486529194683838267446) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135805726941351) (lf 1103500669115629636) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 7010555475006696325162) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 94561490010123) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1026922976333217832) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 1117009269243183176) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712130743) (lf 891813890416492552) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187979) (lf 1035933476740448320) (lf 1187979) (lf 1187979)) (node (lf 6936768500368374268044) (lf 954868685662060588) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 1144040757645885542) (lf 16040714439) (lf 16040714439)) (node (lf 3277077) (lf 693635713455046676) (lf 3277077) (lf 3277077))) (node (node (lf 12282224791) (lf 94568469332008) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 139646433148980) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587295) (lf 134702523695130) (lf 17114587295) (lf 17114587295)) (node (lf 3522881) (lf 828755800930730020) (lf 3522881) (lf 3522881))) (node (node (lf 10805829787) (lf 14228357206) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 1008916280176607290) (lf 1581121) (lf 1581121)) (node (lf 66527500738601) (lf 6124949611188743929864) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359103) (lf 882809992917844030) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074183301) (lf 14227505163) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 1026930672914726952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 1035937872572366920) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007277) (lf 7969876220142187741192) (lf 2007277) (lf 2007277))) (node (node (lf 3288473609) (lf 1117002668079775816) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 1117009267364134956) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 134699301863432) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277089) (lf 6272631657866327261206) (lf 3277089) (lf 3277089))) (node (node (lf 12416360585) (lf 1026915283510263852) (lf 12416360585) (lf 12416360585)) (node (lf 1414164371814629418) (lf 837769593363054646) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 1103486373316771876) (lf 15504007331) (lf 15504007331)) (node (lf 3342673) (lf 891802893152731172) (lf 3342673) (lf 3342673))) (node (node (lf 106113677910173) (lf 136354475507832) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194305052832) (lf 1035951072080609338) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61030076833839) (lf 7010438362724686807048) (lf 61030076833839) (lf 61030076833839)) (node (lf 100066027552779) (lf 972888582535184458) (lf 100066027552779) (lf 100066027552779)))) (node (node (node (lf 9740205138888510980100) (lf 100064618528822) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 15033253928) (lf 58827831877675) (lf 58827831877675)) (node (lf 972888033719779464) (lf 1035953272848695396) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203706269886) (lf 675616916899020812) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1812127763) (lf 126452897726550) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 116560446799924) (lf 3691421747) (lf 3691421747)) (node (lf 189121973370952) (lf 1103503963892465676) (lf 189121973370952) (lf 189121973370952)) (node (lf 3309867) (lf 8191327228716233981974) (lf 3309867) (lf 3309867))) (node (node (lf 10404224882845061103626) (lf 900819991501799478) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559213) (lf 123159530881078) (lf 12953559213) (lf 12953559213)) (node (lf 9003074083391570215076) (lf 1103500667370799146) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457381) (lf 1071957877524906022) (lf 3457381) (lf 3457381))) (node (node (lf 2617548835) (lf 900814488306286632) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 9371846814931498893376) (lf 15235375299) (lf 15235375299)) (node (lf 974947) (lf 7305631303900850290696) (lf 974947) (lf 974947)) (node (lf 126454307315814) (lf 891820485338775620) (lf 126454307315814) (lf 126454307315814))))) (node (node (node (node (lf 1597573) (lf 9060401192) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 864791188308672552) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 1026926275271098432) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523817079) (lf 8781397851398063046664) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887652990688889487364) (lf 1116994970222805003) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 1116987273641361452) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 1117018066946818148) (lf 5436465223) (lf 5436465223)) (node (lf 3260685) (lf 855785093665898508) (lf 3260685) (lf 3260685))) (node (node (lf 14295408773) (lf 1144039658134208523) (lf 14295408773) (lf 14295408773)) (node (lf 11437512780695877238806) (lf 1117002666804314164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122059885199514) (lf 1103475377260806166) (lf 122059885199514) (lf 122059885199514)) (node (lf 3473719) (lf 891813892027105312) (lf 3473719) (lf 3473719))) (node (node (lf 846764701413179532) (lf 1035933477881299008) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691372703) (lf 1035927976967716918) (lf 106115691372703) (lf 106115691372703)) (node (lf 1108016365720846502) (lf 1103503967784779846) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506547) (lf 101166479114282) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409392645) (lf 123156846174252) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 900825483422728232) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 1035937872303800392) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144050661371723958) (lf 101164197412872) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1302667) (lf 116561655423048) (lf 1302667) (lf 1302667)) (node (lf 8707709974640019669132) (lf 8486367059599694495788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 1103463281693196296) (lf 5839151171) (lf 5839151171)) (node (lf 3227927) (lf 101165002719252) (lf 3227927) (lf 3227927))) (node (node (lf 10134659209) (lf 14228357160) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925142) (lf 136354475212852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958062240) (lf 1103475377931894816) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227975) (lf 765702101975515172) (lf 3227975) (lf 3227975))) (node (node (lf 10671579287) (lf 14228357226) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 9150485882748046737466) (lf 175926222913568) (lf 175926222913568)) (node (lf 13282196222757367775272) (lf 630578719991365640) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3473791) (lf 972881985465417790) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1105927) (lf 15032811531) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 1144024264971190312) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 1144024264971468872) (lf 57730333810761) (lf 57730333810761)) (node (lf 2089087) (lf 891787498379329544) (lf 2089087) (lf 2089087))) (node (node (lf 5436219409) (lf 14228217942) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605713) (lf 1026943871886327852) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106587159) (lf 1103463281961631756) (lf 48934106587159) (lf 48934106587159)) (node (lf 3309861) (lf 765694407004733462) (lf 3309861) (lf 3309861))) (node (node (lf 14563942537) (lf 1144008873822109740) (lf 14563942537) (lf 14563942537)) (node (lf 103916399648923) (lf 1008911881861595190) (lf 103916399648923) (lf 103916399648923)) (node (lf 55531981545509) (lf 134701180911652) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178841) (lf 828755801064947750) (lf 3178841) (lf 3178841))) (node (node (lf 10805813393) (lf 1117018062383415396) (lf 10805813393) (lf 10805813393)) (node (lf 4765294659) (lf 1026922976736215098) (lf 4765294659) (lf 4765294659)) (node (lf 13503584176538181550126) (lf 7969669054559328321544) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 105563585773579) (lf 999917876880851032) (lf 105563585773579) (lf 105563585773579)))) (node (node (node (lf 9731907717) (lf 100064618692662) (lf 9731907717) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 125351439925288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7181295691) (lf 126458065141862) (lf 7181295691) (lf 7181295691)) (node (lf 3227907) (lf 7305604284502109274124) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 125359359058020) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 1144014369366392884) (lf 12550856883) (lf 12550856883)) (node (lf 136903762026697) (lf 1103466581033435156) (lf 136903762026697) (lf 136903762026697)) (node (lf 3440941) (lf 6493992588950267789338) (lf 3440941) (lf 3440941))) (node (node (lf 10537361555) (lf 1026920781068402742) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 1117009268035223606) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 134703329247300) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424615) (lf 855775195645329446) (lf 3424615) (lf 3424615))) (node (node (lf 11208532131) (lf 1026915279751708712) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 1035944475413495872) (lf 117111478853827) (lf 117111478853827)) (node (lf 1666396739890462770) (lf 6493992579054663139336) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 136349911810059) (lf 909835983359918150) (lf 136349911810059) (lf 136349911810059)))))))
set_option maxRecDepth 524288 in
private def p29838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130a3b1c7910ed11d663c887628daf1e4436b467d8f6619f236dc7b30db517fe3cf85fe8d031e642ff44c38eb2130a00ac681002919fe33f80148cfb19f400a46798cf20052888c0d500c24442856c0652159430e07b8063218505ce0d181728ae718642b9425380da094a243c097090d095e036825684ab01b412a425980da0962144c09505110a0e04a8282850f025414344d78c36135a21ac06f086904ee035813a814f024405340ad812202b22b8c6190ae115e630c85788aeb18642ba45778c3215da26ec61b09b9136630d84d889ab186c26a44db8c36136a042c0690109194630b86508ca7185c329418b8126062a21bc06f086d10e60378438a2b718d4834504387de410a8acc04d206944468888074a2af0a2c1154173811605ca8aac7150e031e5c38050db81ae436a8a9c3770571442e0d68065062e442a054c09101c602a221dc06f08753b8e7b683171dc51b1e3d886c6a2a303bc094514f8ac232228a6c0310829452e10d902ea29306e40645147806610528a2c1ff0461450e09a810ea283112486846ab887a12ea05ac6ab016944fe0a5834482e703c40b9513d8a0e151235bc7910d6d44ee0f083daa2731ce439b83bea26f1b2439e51358a0e14f2899c61f219542b616590ac8e971ecc3a55131812a0322897c2ef019144b624f84baa19302d4864812aa2570394356c06d0191177e05a86ad0ed61e4c2ef5127893a01841f29126a2530184893c44b084d1aa605a86a921c601e2357c6af01694496030812a8d4b1a9405a4235846a092a3cdc7b50f3617fa891c38714394486030825d007601d288fc2ed07ad44762bd85e8a237018401e845d00ed0ba61dc82e88d231a443d091198daa073a353c015016a1a9c33e47458e5e1d1288bc201045540ce05a84bb20661a9288ad0fd077d444e07282f2a22343940e6510f83fe1b32886c061019a027c03b90e30d39442e07b812884fb0d5413e50a580da4292884c1c10761441e046827c8e231ed4388510585ba0efa881c38707751c963dd86f78f6a1c92350c6f70ed61a82880c0e505560bca87fc1ef0a8943f63d38734a1f71c54376c7970dd943e630f8646a1ef0b5c87ac5d10bdd1e9e3d487a6a1e71ab405a50f1868e0f52398c2f906191c8e1dd87310e4543be17c830aa1db07041da50eb8a9243a62d4902ea153038c85447b78f721edc84946b38d661ecc34750e185f24382873c27f0de702d435386f28de31ec437846e58f421b92872c6d521c71e8434850db80ca098486d50e1861641dc1ac50df8f721c8a86ec30b2197424432340ab812202aa34dc69b21960b9286dc03900e91c46388830aa1b31ecc34d47058e0a0b92345c68b0f6e199a857c5ff215e1dc2371c6e321af1ecc37950d583d20f6a867c065219d25664ac896f043e276a869c6a90169434605a84270d521cfe3d0873ea19f07ec12550cd87ca13a421550cb8f661c1a341c68301691afe3d086bea1931afc3d086a88d071a0c355470b81ae0b9e05a86ad05ce1a16342870aa15302440ca90a88d771ec435d50c780c600ec06a90c580ea42ae05a90ab0d191b36036832704a51b063c886cc8d071a0c3608128a167024405446e1a1661b82861c1ab025143063d886e08cf719ec35d46c98f661b2285fc09504020a2239dc7b10e751a9e3d986a6a17b0f2c1d850bb81760bca85cc0b50d4a19ee33d86d1039d42de36087910dcd42d635d90b38f621a32858c7b30d6542be3dc8798850b025414246e98d0a1ba23c4c7b50f1108d637480b50d0a1ab2116c22d003a08d2856c1fb04910b8e1718705816a1c14855c7b10d4942a602880a6a14f02ec1da50a583fe094a851d0270c89428603783e7086d427e00f909d806608aa815c61f20551c862f086728d131a243905077a0ee1c8a84dc2090416185284cc633212f185c1a686508c9f185c27f864ea12b186c32e50938c3e199a836d06d0e4542463d2908f8f6a1c42343c7a70d0e1cd41dd508d8c6e422e30b834b0ca113b6316842109d9422630b834b0ca5421e0e483b0a10b411401a47318d161cc2841c053045d42063158666a0ff1cc438cc7b90e3141f62859068a0f7077c08e81988e271c4c1de86870e6941e63db90778f721c3a83ac2f704820c6a3cec79d0bfd41ce3198672a0e314c482f506f878e17ca836c7b90f4541ae07582f2a0d3185c327506783d21512832c6870e3a0c723adc7b90eb5418e1b4836b060a0a0a2acc5590c2941863d48712a0bf0bc40644559805e00c42ac505d86f2197282dc61909a94166315838d0635415e00d8031081d415604a82010505414e1ce8368a0a3414473684491cc141460038e6f089a397a827c2e50dc21ec4382504d86e60db2219c3770cb9001e22f84471cc9001603784328003001c0028001093e111c27284250256412e3a090498f221b02823c0c1018a00d2822c203040a1852821c06f095e10ca820c06f0c9e18d421d503f8bda40f625c80c8a07700c409146558a0a195281cc6170ca940de30b86330ca540d603480e9010940ce3d8874ea0630dec32e502f8c8e1594816c7a50ee71ed43b9502b8c8e40a633290278f4640963dc87b6a047182c302834b0a12194a810c60f0c16094c2d1501f8c4a192280ec4c7099200d280dc2fd07020d5a80ccc0709ea2fba80bcb8309ea2db280ac24104dd) (ReplayFast.packedGroup 6 0x3dd2914c0e5054602aa913c1c106ca062a912c6270cc9488e07592218376032290fc0eb243b06f4064521b896e10e290cc201050d485e751803f1d7d1ede3db87a2a42b40b432343218a9615a218cc3190bf20c82909c1ab01ee05da022c0450225484622d80770d671acc089520f8cfa1a3a864c0632191483602d8034a41707e41489106a4131554903c63d0c2912ae255857d084d48160df81050275480e2e2837f04ea0d9a900c2b123ff039405551fd8a7614628fdd0610e6947e61cc82ff06cd47de1c8901f204e199a8ddc5092071249e2a4856492471dec3b849158a1214fa3fac0ff0315105e20b87f4912f183c2b848678a56121a423c4c509a9105e20b808b011e0224046865b06f60dd44238867112e0be41ae87290e021e1c14d8213043e24542b989230a8e171a3e3c4fb1059105e3e389270c2e19742e685cb2376211c48a878f0e06105a8fac7610f1547ce2e585f4a3e3172c32e51e58c2e46fe1bd85cd0cb9105e044808d237d1036206801f082d471e1f4840e925741a43048572919f072c29f482d898a135a3e3d1c70f4a1f1c49590f9119e20b448a51c7919e24543c491c31245470626284da91d30e1c1ad48cf919e1e942e586f70c32471c3fa48cfa3ca233c8e088e923df101426e51ed83c615128e0c7c71256187c8e051eb81d614f40de903e91f30bdc1c6831c919f1f1c495861f119e23e432451e98c1e15cc2b8805b07d6103a47cc4f511f147968f288e8905b16dc41651e78a42424a8f2c11d0fe9473639390610e61471e8e6808b011a471a8f1c3f909a947860c08518a0b7101482d51df8c3e19228eec7a50c913a6e2a985510069240e262851690f70dcc32e47c7920614b443d860b0ce217943e38087011e022404684cb1d36121c28d4e9b899a182c33885e50cea14540e091db03160d942a091b71d3521ee43d88e8a3b7179445a487b90f61fd28ecc6230c92475e87e83bc90f7240c296887b0ce217943e38087116b15040ecc1e703b2032243dc633124e18ec43d88b50fe9472e27e853ca38313cc32448b58c36022404691d7116a19742e585cd237624548e08846916b0de41ba91cb116a0e0444b51d78e4e1e9c80f91d589e6474e08e84d6a3a31c0c14d51cf82b606628e6c65d06ea225a8e5c08b011a0dd41ad8896a3930bb42f851c790ce471617c835ca387023c04691b8a3831e3c38191bf8536086441651bd8cda0da28ddc08f011a172c48a89232373152c2e350ed86ca43b23a1c0650e861cfc374800da1a6003412551b78122038c06451b5803608aa8d9c3e708d20012369c1cd0da6027a785c05521650e5e1aa83969da7015c1184ed19da206ac8d94ed19da63b440d98f0a9da706c40d681b51da546ce0d781ad1dd146c601f8063019e027c3c986bb0d3146be30c8230a35b00f406b826d08ba01e28d5c1bf020a062a8d4c5070a85469e04f86d3039d46960d8831702511a8616581fb0d41468e0c5810d0a2d46863468078a33f0154055519d8bd619728cdc65b0bd9442e12e90aca16f0abc32e43f387e60fc430a4249862e442c85b82488a4f1d8c2934ee39dc63eea8ccc7b3081d0f3e1e7865ca32f1794338519581d60f2c17946e183ee44843708248a32712843525191879a19728c7c461231b01dc8c5c6970eae12ea8c4c051015546061d883b306ea46028a4c06b2291461e2a48568a30b0b3c869518380a242ca8bfc0e500a645fa8c0c2ff06d945fe15580aaa2fb072481e517b87be10928bcc0fd02751b4e86c86d2a2ef12d421d5175896a10e28b9d0b1022545c61f384b5000945be35a8112a2db0be41ab516ba1de41dc1ab51698616423c8b3c73307750ad6095904900290ace15a82b30cb945961f38004a2c7185c32e51618cb617d2827d04f0495457e089915d8d6e00528a8c3e7087544a6012822aa24b014c859510da08a08ca866d0e300f1431e340870ea083065485942bb809242ca15bc2bb0cb60ada81dc66f07651d7607180aa8bff1d742ff47b9813e1a7487180748f6b0f9c20946a1813e1a8413f47b387da0fac30a47b1835e1a923d4c053056a02aa396c7190e1d1a6e34d809e815301440ca80a88dcf435c3964343a15a1b9c82490c286770cec3068342846b019411a47a180b240ea3cfc1a5218d09f6046827c8f3b128425d42e9858e0ba23ccc4a721991e5e044910c8f2b185c8204793834a45423c8c1a522491e3624f91288eff015c115400788c2001a32ac6170ca901e6030807880eb018403a407b80c201ea03bc06100ed01f6030807c84930194124427f811a09fa0bac08b02e905de0458176884f019c213409f8112027a212c067084910ae033842a8853019c214424d80ca0932127c065049d092e032824a8263018c098412b80c604aa096c063025904be031812e8253018c0944483811e120a3bac7a90f391dbe3d4877e8e3b1ea438e47618f521dd23a6c7b50e991bf63da86fc8cff1e8433f47398f421d8235ac7a10d691a963d886a48cf31ec433c47378e721cda395c7390e551c5e39c87168e071ce438146ef8e721bba3aec76f0eb91d263b787488f0f1e5c3c647818f2e1e023a3c7970e8d1dde3cb87768d031ee434047858f721e1a3bdc7b90ef51cbe39787948edb1cbc3b647578e5e1d5a3b5c76b0f251da63b587848dbf1dac36f44c38f22)) (q (ReplayFast.packedGroup 6 0x10f40138017081e134c0378069259e3982415c06f00da3e144158f829ea73d542308f52a59f4b3c2308463200d4b3e801846520094b1e0378069258e371c76292cd88c63b22963d2c72597112c2288ecca593009c00b8dcb89fa103a6e4cdcb088e3722963c0691fa33f446e4400b8e821cfc82490d3001604aa962c4431ca938c62a785728f5b38c470e47498e921eb2961c15b1c754b062a48562a57b113c95e9012a57f423c18852bd818a030c2d2d29f0a7116862d286090b414aee95d8465089e3f4a95dcfcf08a23f8295cd2b708ba11147e952b79f8a11447e54fc79f9a11147e352b389a614328f8c61923e14ac630f8662a553009c00b85cb08214a7e31c929ea1270e1c84952a386ea0ec294ec0c5004e121a8b4c7110f491f463e8864a9fbf01bc0348e37089238fa7e8c06f00d237342248dc69f2301bc03580691bc611246ec4f879042240447b92a29efb0dd49544ef78b9615c2776c37705da0f6a774c5cf08653b9631b83498692194276ec06f00d23b7480484631cc53b7622584491ce939c62e7865c91fb0bdc8b448778c6a4a6a415c06f00da01a422384611c29194e863830a862b0c5494e8652901b1f0c1854653a0d2031406192b2862b194c1a6929d105601b47c8806b1dee0c5442d865301860d2c43b880d062e22ac7f8487784ca404a415d29d062a21dc035806f1dda01b476e885b1df21604132915b105523de43c89010482208243bc653069a01b4037831509ca3e1c94e885b0ca6030c1a58877101a0c5c7f588aba50a0eca43bc06d00de3e1c132900890b701bc03580691ce237842728e62862b194c0618ee51efa0c541a6834b07664ac443b4315a53a194c7728f7d062a0d2440f88770482456c47b431580d63b9447e8653018622ac18a834b076621dc1c68ee8862b22ac3298ee51efa0d2c40f887710b6098412e8317062a45a27bec8fd018601b41a6834b11560ecc43b838d1ef93b9694e92848ca74a74329806b00de01b47ef8fd11dca3dcc27290690c6a18dc47b88770482207a329c0c50186194c959c6330a714ac603580691bc20c5c725529da53a030c959834d069620841d98879122201a4456885d071a4ac2959c0c3253a031429c92b30ca218d447a92b70842240295bc5030a1622fa95ac42111e94ace0378fd0a5630bdc31590810f761ef4847871d06160c6c12e825f1c994abe1c69081255b0eec955c7370f8138c612d8e30a55306040cc52a780de01b422882651f0537fe1318dfea54b0dfc8394f3180da01ac1d382ff0689381e0368069254a4a9c79882651c0d4a9e036806904be09ac70c52a580da01a47378f8f04ba3d62950c26104ba3d0294ec6330ca2142c319806f00da0d2c41092a1253a240447a88c7254701bc03685b308423e22950c821253e24041208878a53f01bc036929d8bc2169294dc06f00da4a662a785a2a4971964925529786e60da294ac1f705a6092a866d0cd0ea510d625b8434a52718ec3395291a136094a098c1ab01ee04c2879c063036643ca947c0b9016e0fa402c8034849f0b2c127528d89a611e237cc0e1010909fe13f86f90e5e1772945c4b307ee121a944c7850e1d47e61b891f8a50f1e943b98562a50b18cc834528386e21972940c5e10c7219c293fc4c7082149f62a58562a4f70ff42da8562a4f306ec89852778c3e191293ac65b033646268c48198a4e7153c2b851c78ae615c402d91c6a4e310042048034a29b006c8a6526f84320b7414e526d871a0ef2935c4fd105949a63bc86ef04dd499e1208f74a4cb140c3294eff8122024c77f525b9f3e3a8c1478fa8a4b312247b4525786fe1c8631c8720a4a308642b55249812e024c28d4f438c66194279ec6350ca13ce61f286a69e5700ac1294f1185ae0a72783c5090ca51f463d2908f0e61026e04d87d09daf0c3441fc7170f5e19223e8c4810fa20f3441f4e8f8122025415e82b70b9e490a73cc4f909a91ff62b287c38eee1c52240c37701220254176924888ff0bdc186409b81361f7444883cd86f202440499256878f418487743c1872240aa04ec09d105216a4417409d8b6216dc48b409ba49a026c92883c907a239e204dd24d24a20a2c00c802b04560f1c1e083cd24b200ac12980970122021c04a925b0b961ff49318f351e7a3a2c7958f111dae0b143ec87c30f9611fc240809b013a069407b82390d4d0f1e1e092590056094c04a83c724b6172c9318f390fb139f63d2908f21dd0f3692c8097012202540498e7d1e0e122c78443c187820f3473cc28b003200ac1158253012202543ec87cb0faa085c73c8f3906aa3a3c1478f42a4c7498c10b821f1051498e405821910c949862a58564a4bf49443f5d2550fd5497604b80930a5a146a92dc65d003200ac8d780950faa1f2c3fe821704ee354a92cc2770ff9495e0f4819a9e733ce476b83171e55495604b809324a53bfe0f081969cf3024404a80931cf23bf41478efea4a7131428e525186f2024404981e10335493e00c802b0455493605f80290275492e8d782bea493173415e52478f0e1ca2922c2bf248700640158230a0cb41943de524183c20f5291fc1e3033548f63ba87bca477081c12a511ba23648e685a8128a46f29941fe8a50a46b08341078614a4671854107836ca46307fc12a522f80ca07dc33c522d81d60f44179522b84da) (ReplayFast.packedGroup 6 0x106e1158576849703bc35286b1022508f6006882a8473033c369400d85621144225877f1c6a1b7c0b0806d1cc21ae411c8f8f001a11442258445007203bc21e8ffb1c0e10747ac400d80be003421e844508963a1c22880b90f523ecc1558df6801b069406a80ef21b60984162868d21c61aec86087910842107c0064239889611441258eaf08a2112c0368f8f0112035401c805f002e0094779807504721af486c9157013d08e60d280d5007203bc3c98791047a08e420d841f0d4d092e06a8451089600e4077806d00be3a447c7824b1eb13a4606a844b018a030c0368e971d220974890868d0d7643043268791234a3ab42108ea50a724a543378eb08497022412546b988961144793424b83ee092c890841b241d10760fb86b8849707dc12e8089019a448434686bb218248bc095841d0162092a743cf851b29398627e84510896111421e8f551ff538d671a82b08dbf39840348fdf1c751ae605c8027002e104405581130ab60a2c35c86df04493986158845108963f7271ec06b02d519360d984e902550ac6326806f05623f4c2318fcc85630ac471e864c8563058415846b38d66115c22e90048d673fcc2318ff6856319343bf806f1dd63c7c7618f1b0d663984158806f1a8e377a730c0b9002e02aa359c06f00d63b54077806d1e2e00e474380cd1ea61a7404f828b1cc23c4c35991209ea701bc74380cd00da3c5c01c90e300ea09947914ec38efe3bac326806f00d63b54077806d1e2e3b0c86d4eeb9dd61934231877f01aa00e47a98f8381de06940e7916f0da93d4e037806b1ddd3bae326877f00d601bc77580ef01aa00e480292a70d6601d2779c0ef1d8700e43594ec1a1b2027a053c0c30172008c00b819325a2029a730c017225137de05c919105e5370e06a81ce8c9b01bc034877f1c6e19346e18df71cc2397a731c1a5039d3986034806f00d637640d280ef0256371e35f86d51b8b03740e74dc380de01a46e181611cc1370e08884f3105a2372326c06900de397c32680071cc11d26416840e8c9b193427e843d004e005c207882a8c9b01a40378e3700d637646e18e61087a009c00b87490c9a140c1a5882b08264a6c7c3474980d201bc0358dd91b863714275890b0e920fe441547498e9216ec4104dc580de01a40358dd91b8639843bf8111087a03140618e63062a14e4286890b098a188c26d83f90e9216bc94f89008e9319143a484669b87138c27a8315121520ae03780691056394472f84551cc920ae6e68e5b087e39ba3bfcdc3105601bc034877f256638da3bfcdc30efe01bc0348dc502b6371a6e6c449258937164158dc30efe373403484431b893736034815b1b9937160ad8dc49b873b0422e8ec31de6370c0378ec89de720ac03792b89d833b0c415877f00de3f140ad8ec09d8f172c9394ec58a4a1db43624ec388a21114415877f00de4ae40ad8ec290571dfc21e8027002e20ac20784d3259601a421e8027002e103c2698fd09b9f01ac03481a90366373a6efc0b9232242dc179482b80de20ac762806f00d24b346e34dd5831e42ca415c82b1b87056c3bf485b84ee406a415c0691056216c71d84511fb9216e42d882b00d21dfc290844b1b8605542a0806900d64b1c6ea482b80de3f34034806f1f0638da3bfc85b0a421dfc4158ef31d8e14f46ef4ec79de614842708ec69de701bc034852100d639846ec84e31d8f14f447a482b905638f603792ce905701b4035844f08963e34779882b1f6137263239091061920ae2748261103d1dfe03780690efe20ac6e48dc690571dfc4158451089e3b3a415c06f1d8e1194764477f90b614840128e3d0a7a1dfc4158fcf2552377a415d2d900de20ac7a9825d10414aa627088f49c7b4aa403792bb1c794aa6954885a9c6b01bc03492d920a238d42238e6ea55310f403792a91f0a4adc9618d9d08b63642961c44508a2113c7fe52a98a4210f4037865d02a614fc95492c3259e3f3a961d2d900de01a482892c31bbf01ac0348ddf258f13a447a4fcf80de01ac0348e611bb2138c47a4e3580de01a48288e7290b74b5c7e7844f08964b1c42d8e3525a63f6a96ec1fb0469482e165920aa5b71f0c2b552d9889e114422590109f9f4b1c42d8e3525ae01bc7e7846125a63f327e7c06f25a63f3a867c2cb219d1dfe154877e8dc3097437052d79c6a216c96392d31c794b563db90f8a5a7054c2a24e3d80de01a471b8e3d088e38ea968c37303154b0e03780691cca110472d52bd875a391295bc06f00d23364669844119a13f1e865847e9f0b009c00b861b0c32104a71ad2c710b63e147e392b702b613f421f80691c6a10f47aa52b7a58e3e1403492c2a56b060417f83689f8f3e1496892c69e6318ec7984f85a58e3e1422b83f900de056c7e34f8590b64b1c21e806f02b613f47aa92b69f0701bc22584631fa520fe41f87309eab009c00b840e90b74b1c7aa885b1f060c540348f8502b64ace71f84431c693e1621e92b29f070c5421e806f02b64acc95c485b9eaa216c22892b5257a240242dc315121601a442d89010b5e3e0c739485b818a030c47a85a510b53d5696992c71f0a3d54037815b25714b4e9638f8525a301bc034815b1c6d3e1603780691f0a3e0c7304f859eaa01bc7c18ff508ae400a7aac31512163d549634f83862a3e0c4854f559eaa3e0e27a88f49eab))) (q (q (ReplayFast.packedGroup 6 0x411c28c819d20c60834305813d02a60784977429b92a626ec10f91b90f161e3c3b087030642125c14d52f186ea060428c86050cb94bbe1a083b288e73ecc85b90a31e3639fc13a92c708fa2cac4b38b271e3e0dd40c0819b0a9646e42429163033a1e2c20a8b2d02a21d8493d815508e62c52975c37105fe0e641b452e783de14fa87bc60b0a31414e1799052a16f00bc14150a39e36428c019841b87ee0fa420d50a3890e45e48234fb386e63ecc87b90a3216e21ec302851906ca4b9c4dc50f79f660dcc8b1847d25d64b944df89c1132e0dcc4e1887b0c0e18641b389bb06fe152c87b90f925db16dc49f50f78f4a1ebc3c487370b8643dc1dd52eb9f6611f413a837322c626fc4e089c30c3e26e443d8619137646e43c587a70c9213cc29e52e985ae0ae2973c0972106121c013912f057a46dc2a052e585da17d24e7c61f0c46273a93bc563205a49da971c71906354b861bf83baa5bf414c2435139a2721e3a96cc3e9208e121a96bc4cd03121462969c21b124d4b461ce90a28b4f18342d352cf8b52191a966c3a7259718ec33a52c985fe4822963c3ef095e121a962c471009e11e27d9c1811f653ab67568674a587186443d516985ee45a295fc5bb0b5e29f295dd0db0c914ae604b901d09aa135c1f4811900694ade30d887aa287045c8a152b3818e0eca953c3e9254d4aa61bb9162a3c713cc8f152a78a061352646c4f519193e461c08f90a52b003446a48a3801a228a943c1110619499e17b830ea4970b5c1df520fa22a19228fbc62b071a19928ebc1d5019147462a686210f36452a83bd07722d947161c390f9234f41b48b65133a2661cc28d2c3f707d215c28bcc20f040215ca7c6cf8d0f7945be83c8664a2af45a4325514b8f4a191a436c61f10da1e2a894c54f0c6a1672890c70f0615436e95f87a49b9718cc8cb40079b96001a841d083232d433623f91fb077d42de1d490a2a16b16dc8a550a9803e08c2851c6752107180432e5053896617c2828ce2f02d90bae17582c0a077471483b90ee8f6f1edc3244fdf8842162a7e8c54d0ba617227e7c38717c12cde3118b369f8b141429e4fb38a32181443d4fb18e2e0c323dfc7870f7e19927c8d1d7203d3e3e11485769f1b1e9c87c4f87836e03227c2c38721c1214e00688529eab187c8174f538f4a19123f1c00d0fc522fe00688be9e7f081c1444f3b8c6619d2793c1b703e53c265eb85d317b91c96392866495ff187c3128afe9e0b0d3c6c34efd8c5647da76ac0cf234d1ee606c87b8847b16a411e4e8b8cae492a742c5b124cd0e5e166839684930b44124482b812220aa6e6c4511b9924560d7817691c7078c48a4827807e027a13ec2cd04f91e7606e879c85d3036c174479980ce1e623cbc0370f2d20161c690808f27072481d46f980c61e4a2d3c37120a5124602486f885330a64044808d0b9a172c47185a71d16173414c85cb11c6169c045808d100a12c4243851307d23c142488f088b4f39fc2d384b1104d238e044808d0ff61f3c42a87f0900b173473f85cb0532022c04688051d0a02f48cf80ad0156014c76a8efd031e15044714e85853217342e588051cfe0234243803307d2420c79d84911e7d39fe7618f1b015539ee24384c507d2136a2d3c08b0112107478f84b3095e0a0c142820f0302146473d8e851cfe182c2d34f1f890e00cc1fa91e1050d3a2e11688051d153c6e00e82829e2f19c433b860b06ca1462789d0cd0f393bce0c0851a9dd7196c421c1810a32184c1b64805900a086c10b88429dbb022c04691c49dab01448e04ec3817a209e1418033090d2016413821f1009169e2c485a7082d3ac625a91b29d5f047426d4ead8c1a0d9a752c21f05353a0627c853c90db1e9c323485f83d2150242bc1810efd21568e1821f23a21e3a41bc2ff06790a6641b85cb10c60a6416b87d310ae217c2f9886d10aa16d42d58871082e13ec8ad486d898a1734045808f011213e42a2853d09aa20b40c684b907fe42a42438e80906f21b42e5886323861e2c3b0854b0ac60fe41fe885510ae217c404c4f9108d0a66044808d0b9a172c41b886d10c6470c3c78703053208644044e9787424a4a748c5ad0432249a743c7730dd539a6017801b0461398630885a29c6b42d403b4e2fa2f205ba703c7530975093e0fd824e9bf318b43118629197137de22586b29bbf18f42a7859c9b97372c82840079b9639bc0038e729b974b649674dbf87fa316a158c037056120ae03480e120791ee623084ba8577038415d4791840208ba3bfc4c50a311b7e30a87b30da7155c01a46b98c3e428c33145a5876a0ecc20fc37106d910761038282856303343dc424b84960ac44a7821b12ad0ac610b821912d9092e49b8945043e24e2121c5cd05e508f63108549250e191a006c06b00d20034158823d1bba00347c8423d80d6112c2288ef4814f198c8138648801b38d411e843d004e005c6e5877f05621b7c71a800d047a4a7405380c5018623d421084e91202169476e40a7887a009c00b841102c203bc036806900be029c044803f1cd238646fc84a507ca0694067811304961ac435d867904861e4a053c43d02c201a46fc8dbf014e38bc7c280172402377a053c43d00d239a4252808f00da386407782c5083a13a49648f850172005c18a850d099e147405580a71ce110760d280db2191) (ReplayFast.packedGroup 6 0x4d569aa85af0b6229429aacc330b76299a9a9c6250c422dea9a8c55304554d3e17b862506354d3616e83baa69712440b252d7817e4b5a421cb3d16822cfc42186b8a683024c0109340a693318c63984f5185d4d1e08e907b233e067257cc6250c462be29a2c4b10a714d0e1ba844d0332067400e81e501554d061b4836b012a4cf299fc093012a0daa99ec305060e00d299dc0930122067299cc36b012a4ce22d3c5a7266d4ce61ce9062a66f0e7433a533587d2121a999c619060a154c30a52038a9a174c9019224a6630dd48f8532f823a140426e532d83ca0f5a943c4bd0bfa4a1a992c5cb22c54c8e30584cf20d14ab69568664906f0e6441b5321842e0c2a98fc4bd09a94c3e2d1859f260712dc00252d78392418a943d28709b50a6e281829aa56f0bfc1d38366a54f085c851529d8a9e15d2577c23d15dd49de87c8711a05e1e942fd8710a3bb17e44065083a1b6192a78bc37f26250a6e08e84dc830f0a6c8e581869b97140c51fc34d207121ee2e6887a830f0a6c0c3885713a9061e14d84c5030e4b1c953848709664c6451f8503130d28fe27f882d2072055c23c49e7810a05b24acc21f043627f2436c63d0aae185228ac21f04362812226c28306d90fee2da8a3e8533117c22c844d1fe5061e14d8857053225cc14c829b07f6215c4eb861b2506172c42b89df0a9617344ae821f098a14640c38dcb13da4a7496b847d1d0226cc1fe8569139a1de4436871713ca1454851898490db18a42a585d308e610842d5878b0ede162a14cc29907f50bee816864485330a6c2628519030e186c9418dcb0b96215c14c896d12d6152c740898709e625944ba85b524ed0a6614d84c50a32061c30d92831b96172c94e82990b9a4b5c42b835108fa420c740886d0a2a256430f898709e6279c17d91dc93cf13cc4bf82f70c921e94847930e930f131426a882d07d20164208495993c2257c4da89870a96087c2da8625205d21b642b847d13ce21b42a58f17043e25644a8847323ea49ea78bc54b0c3e11f478b89af0b6a40ba436c9ad13b616bc436847293cf27844f3930312bd420e14d84c50a32061c30d92831b96172c94e85cd25ae215c23e89d113b2187c95b851512aa25f410f9082a56f25544e9821f1e2d372e1ce8dcaa1070bdc18593210e2a1e943bb864909e64c8a78bc5a91e2e11ca1fdc29b21060fea8dccae5042e29ea8abc621194d420e2e590830b964ada1fdc29b10ae0fec8e589d68f9b044499446f5a08616821fdd31f0536215c8ab932485f7152c2628773211e1e2499091b90b86085410f8221059e1f344a891070b6a1bd493e83f907f6136c33f811105f60c32980c54d26014c862629320991313d4644532b842e29ca8abd1cb13a213148ab84d5105a0fe4088824b26534bec190515793a2152c279850112aa26ac10f85b522ae40ba990c773211e0c849908310a2af17e48ab53258536215c992532789ea2cc2992d1cb12d54c8e26284d507f249f419085b7043e27f2990c3f90222136a98fc5cd256e0a6a98ec50109ad1b7e31e86dea637131402d805709b5106e2e5841aa633172c2f653178c2e0bfc31b8614906f0d1c41b5315843e4c428e4c5cd23914c4e3438646a61717b412185f2a6130bfc1b752f3871a23f290ad21524f949de1fe927693eb087c10d89f4a5db17342f650eb83c2067a7e2c7610e693bae2e986270cc531fe17b879b23b931e610c902e87eb1804301859c85370a6c32b85cd0b963bac94092cd07ea3ab463c895312ce26ec4de89791382087c2a592f298f32b545958c7918fe2df4642821f0c5e43aa775c29b0b9a4c2c4df8eeb0536173498589c325da270423e85cb137617344a9821f0a9626e47e289a707fa15a43b887790f0a1c5c23985c3214626f42e89308a5db172c4dd854b0b9a254c10f861f25d94c269848978a623085c5324f178f161d844934eeb8536173498589669d5b3bac78f84b31e2d372e94e85cd0cb6025c33b8ead09663b0c06443f58c663cec6e58671090e4a2c1fa851906c61852987c24b06154c3610d8a069e37007412945158c7a025c97591f90a2a3c6c91a92c90069425e31a9096a61712147755309a58e17342d09309083a47e2984c63d258e17342ce83f7090e4c1e05e930585e617ca980c4210b5e13d498053038b52152c10f8621205d4c0632487ab0f02162a874c5490c4243a297fc2f70c5e1a0250bc219142d3f7e2a685d31fbd4bf610d89f8a5f71f0c18852f985fe4bde31e8340a59f087c8b4d169203d3ece30b928290872d042e98b3a85373ecc23e829b25024b3496788432106254c4df89bd12f226ec4b3821f0a9a428c38a87770f0e15942e185a90ba2270497ac6330ce14bce31790e8a107106c24b484386ea210c8418f1ea5a3141483452cf86e24b4289cc621259d0a6e7d992f30536210c7d989c312ce254c4df89bb0a96087c89c91f906e2458c4bc89c10c564bb6976902ea2730a6c42189bb137226fc23e89970a9617d42f6854105ae17440e591390b854bce30c841b2506125a977c2d70be542de10f90a385ee0c2a421c3751085414e71885a11bbe429224bc497090d39fe10f8310883700cc00f841a892f02f482944738a9a174c2e1429b9f6611f413a90b7214611cc242829b137d121685b8f1b1cfe107404b8f1f06ea06040cd80c7090a)) (q (ReplayFast.packedGroup 6 0x30525ecc6b925aa0e1c5ec4b6396ca174c5b14bd99e122f629cec26704b6383a9cdc37b23e14e6671f93939f5209847ba41d582f204540ea81969faf3a847eb848b1fb52f365e690ef165d4e3e1c383569c5b3d8c9508e2c86130c243d9538797520e445ad5347871a0e1c5ac53458e3a1ef28ebc101020618520efc1df23ad4d0e93b8f6304ca38b299ccfd91d46122c7ee531786960cf283bd0ef070e41da97ec2f905ee2d4a97bc8210b622402978ce7d21f141e683c91f69d0b242c41088791d0a2402967c24120b14ae653c824119494ac62668518a4f7188464b48fd870223f293bc26304da383a8f1c52f23513e367c692b0a0e313cc8f650638996121a7a7c4b508f1194e312865297f32fac27a8bf89e934b6c1854c958a9649ea56ac21f24ed05ee182817b03c615141824aa38c161352433c30506ea13140c0844d0066219a476c6271929219e42b88670a3917ae05d83b2890b2bc410f8b4a873314f42a2853103b105ee18284fd02f50c1e79b8f4f0b823d22107c54b0b8505ee183839902f623b4107417b860a0c1c107817b06ea181c32e860d03d217ac17f854b090a2a5c5518625274105ee183820f02f60e6456a8ad90c3e152c9d08a9695ab05ec2424399860a07a41ba8398890b121430f91e314464b3c5074485965e4b3c5c0417b860a0f340f4837502f60e741b383d70506217c0129070860f418c183848491db2cac56a92cf16f91efe1d387208d0f1a1c80f420f841e184c95c9063060a23b41e681e906ea06048f0852f0a561efc9be45eb873a0f5c2f58672a0c7184c831902306094b5e2849068a5730c14284860d20d1418e17f8613060a0dd40c091e10a3a14bc04b9062a3b714248ad50f1843e4bf2811c52d23c13c7e2318cc687330e6487847bfa39e1512107c307041e1efc0c0830503d20dd4226836d2686066c00e922907b62dfe0ad8544890b0dd40c0836d16fe4d9c1ba83050302113400e875d06da1074019848503c614ac2a284870286056c28e860b06812dfe18280c70a5e3c7c77947bf990a152c6438c690c52300c56b8375060a06041b4844d06da0dfc00e8275083a1d743df85d319022cb40f1939b0a8a2dfc0a1815b25ed083e182820f03d214242a2420f83020c141ba916306d211341b692d7041e408c98b4ead8a0e11ea14ed387053932ae9558664875318d4968417b86ea0ea40bd836892130ff42dc92508cdb14c433b439ba3b619c2183c3050a5a3bcc75692f0860b4cc418388ff073613cc48484c5030219b4416851d060a048495c439b921232ac3099331060e0e6c64f82ff171a189417a8b391dae044426d837503024d1a655c66d12111a2e290868a92134e64183c39b1956184c17a8305060e0bfc99c8b3d19522b845c8821f06161c5c3d7938f0c4a242448291690c8e13cc2da84d709aa4d14625538f98e24ce69cf8cab03024e3c3099338a71f4e3c9ce8cab05fe2a6457d862527254e7e9cf8caaa74342d44fc537da0be0f6a9a2c12107fe00d299cd1e10a6a4df28eed1dd0ac91b4e2aa86d2995719b49a293a115c2087c9ce93391956187c93b85b714ed4e3e9ce933918ea152c9c753a1a672152c9ce934518ea4e3e30f90b514c54d1659e8a99268a4e3c30f939398f2284298fc3f9263d4e3e336933916814d161cd8b3ea3c708649c94c798a9631e23dbc61f0f6d194e10f8653097a087c31282f706161c5438b87770f5e15a48f18648a467203419047618ec24184188830b022217ec9c784daa18f087c17b90c68cdb06041ba83690c36131442b93450cda48ca63cc5b718f120de20e8836a73f184c9a246fd8dfa1cca9cec39b18e54e6e10f90b705ee18ac9c6870f0d02148425e91e0a6734ce49ccd33118d94e5e2f085eca05b40b432553958b5216dc53a53938b6e4dda99cc3752726060499c4c7f8c4a31fa9c9c39b18e231cc5fd8ad1164a318c2a5821f0c4640bc2d48c6f0e4217841bf83a716ee4bbc47e53778c8a40b68169260a65b417c99680c88ca70bdc329536985e617ba96bc37526d1431e31890c721450e6e0c0837525ae4ce41cd52d7a6ee4b5a986c21f26190e6e30b837503024d14305861306d20db41cd8650a72305c40cc5323860e1132986d30d1541422e31a908a85370a6c991938aa71f0fe42b4538d900a41e683c90a2a717047428184d68f7f1efc9c44abf8ba62afa9c4c54b0b894e0e10d9382a5af06041ba93450c16184c226836d003a10743ae848525ae14e49b380bd069602ac1a0813d033548ce919844c890b0604242851aa68b06041ba91e10a3a4b5c9a253878e061de29c2c5d120e54e0e85187c324c14e0640692609d0f3a1c139537f848216329bbc37526ed4df628e811d1cf5494e0c09252a6f7140c942537783024dda9bcc3f308754dde94291cf1e8549d62b8902980b608aa761c50b25090f268148648873706041cd83c9250649d405e8ec30a723bca9bac421200d4a962e892a4a6e7142c51f53718a420c529b7d2710ae14db62b98571213b016c84e840ea6d74d1428e5369a6ce02ec0dd9274a6cf0ecc1b453658c4e30fa8e7c161239d0b6616f82d901694d8e0ff85a2a6c302f429c5339873a4ce2831c3b320c54d7e2588486a6bb17942f6535b8b9638c29acc5cb0af11d760cc875d03394d5e00e8033081d481e30c854f240d) (ReplayFast.packedGroup 6 0x4124095488d8c1a182c0c091e106ea46f2277c0ef098213ba43cc2470b190da60c0837506d1217637b87ec907721ec1824821823a4c723f6c2f906b11f1617e831a839b03540e690e500ed1c2e2228ffa8b87101477b45878dee0d5a293d1f7268a41621e0c06f00da3dac2748f72872701b403586110c120d0218ad08f05f24a1c34042b3807648bc8d0405f9042017c485908d00be242c00688c720fa0acc456887900be242c47a8315018601bc036806b0c6618d448883b311ee0e347bc84e91db50ace02f890b001a4dcc4634283a712084c13a82b880bf0a0c480862125ee452c1418901002e00943c4805f07261734176837723921744482854d0b8a09d415c82bd235e0aca1c9c05f0ee60a0c480883b1d2223fc30c85cb20ba1fb202fc78905064bdc48080b900de01b400b88ad00be0bcc41d82dd01563ed47b28fad1d3a17442c385c31209017e14192f71202188432387af0e6e1eac3c088ad0726197c84787c500de01b4035806900be17341e085d1120a15342c6858b11ee08fc798863b111a1c2c1a2837f0cde0eec1de82e104c2072c73a8dcf1bc612a429380b48e17184442e90ef0426086c2b988fe8783173414192f71202188432086470f5e1cdc456806d0bde0b5c1e0834f1d090f06970929287270a0c97b89010c42191c3d1902512220314037806b11ea24142f485d31dd63bec274900a8507003414188c728322382141c7c500de01b4035806900be00942d0929f0ba2244448290f91f1a40ac3d2837f036a1e24a0e887907820e341c9888d115a0dc4a0f860d06ce23d414185231bc60a2c176870b2745507e036806f0b4217442d1929b0c2223fc1b3827527115076037806d00d6506e31e93b50c220d127dac06f00da3ed47d685891ec950662db88ff282f172ca0ac40524e5504e2cc8254872f06b41cb482b839220aa413c0cf104d089e2e782269e0f18dc1a58f068d07018c341400b80c6002aa08c1a527a1503e22b803d00ed50260269084973f1554002487f973e21fc296853e9747172c9cb4b9f89fa2df25c4d05f26fa196c2f84b6580b2103a555c5330a8121fe555888110fe14b433a919728112aae5be81ef16ca182c300861d0c722e7c3198ba3281e2aac5c481cb28221ebc39b910514555046324913909e613d45cc84d5080a2dcaa07c5cd0cba0dec4c1540d89fa135aa05c5e5019150260dd81ed0191501e2989196a80b0e8c06452e789fa4b9aa01c52d0a8150062f485ec85d7028c17553ff8126025c28e534186ea024c04a80bf23024d029fec0e101554fee2a884030ae14e7e9cf8578a7f30e1c58042b185220ac29fbc6110c120cfa9fac6c90d1d4fce0cb920502c923b630f88ec8b2f165c30a53f186f207a40cf53ef8a4214fa9dac63d0b4530ae31e901d2769089e2a982270ae52e965d28c2a8d734e6c35c52c38b964b0a9f6c553210549ee14482bc9bf337e493d4f939eb639cc12e8f92a7d70a2415f516f870e45bc87753e984ee0a5a84ec521119e0ef235cd09d20e21ae284ed09d0d724f9e279811d105942769a486b98b964f9c7188ec70d724f1c84e53e7a79e4f4e2e585ed27b217d2944c27727624a242e24bd985f22f622e1c48f0b854f1e08e926aa6a3044493552b1842e4f1a5d8c28d07751ae635c85cb1762131426d85710af204849a84bb1a79e2ec435c51b98806131c26d4bb1a3721314481851d03862ec49eb8538a3ff4d3450851b9a66a12cc9835157812602541b646b98d7231ca88ac3872699420e2e585729e13025c9e946b98d7247ca5ecc38706b1210e05b82f28d734f3c9eb82d723fe172c9ef93e327b23c248f4919b0d72072c42183bf0e6a1e9c8ab8648908744548ef46b9860a067c08885170a422f6435c8c390b7616bc54346b98d72210c8dc908297b34d545ec4f09a79e4f7c9eb93e30b96306c8f485170a423c24053417f82fe4ac29f2c5390a354f8e20d8486a7c309dc1ab53df8b963b1c84e8e30a7bb016c2b853db989216c452a53d9a73a0bca9ebc0bd05e549d6308820324e94f5613b903aa36b00bc8da53d387d200d29e8c0ef02554f3e30c85cb20b94f3636481748e271c4c18553cb86ea1972476cdf911d94f1610b8f36a7570cf40a7834497d30d141a7417982f206640dc810e91f318ac47c4ba597d20e045d251ffa78a014c9cd91ff1d8e172c05580e527554f261c383bca78f4d348fd90eea78b47fc9ac53c1899a05fc9e093c3a6be14729e0c5170a32121c0bf9046a77f428c39688f8a77b05f428c52a18c1a4a6c99e507784ee41da8ffc5cb23fe4a829ddc60b261d47fe8ff85cb1c624ee615585f4a76f18f49dad3a50c292d9e9a38b66a543467c07285f4a24700e403b4a1f945e448c50f4e2d9c5a38049508f2ea767085c13753b1842e43ba9d5d39d0be146e614591b9108547fe02a939b23fe4eaa9d7c44908c638da9d6c4fd0a894e9618093a4a757172c9d585f0957f071c0b646b995ca1ae455f8bd915e6174c5784abf957e2b0235cc6b915c54eae9cd8055273a02aa9d4c34f274f04d40b3539d817a17a2716d39d1c592ec62628bb0a74b0c0c01a4de39bc613a473253a39dc213a47d64a2f871a0e4451753a1801a205a1e4c61f07912ec628e817d0a7212e42f940a78c3e029a5b3cbb107222d9a9cfc40f0aa215ca784cc170ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x22b41d48413091a37b220fc0c1017e14e492a8097005a006404a80930752104c28e86131b9a0dbc4444131a11649346dd857b012a024c0988df51c560d5420f873d0d92484a20fc0971cd60f94252802d0032109c21e844308223962098c57b012e00b400c84a909d204c420f842b08520f7c21e8e5324aa104a20fc093012e37c407b874120921932098c57b0122024c3cc873d0d9204c44558db506aa03dc48a41318f321d043b1904909d212a40d88095012637a407b8131083e0e4429448ab8af61e6439f84a90362019c0438093059a22ac86980d31be536ee2bd80970126391c6f58dbb1bae22ac7254dbb812e391c0488dbb0c6a00b400c88ad07523e2c209848d1c8522b606080bf0a7122ae0d580f709d222b43cc4851803200ac118809501260e1c4598851102a086c45548199032024c04a93091142247400c802b106636f443948199032497c1a7481983f624d4439891d00320254015809310324c2445088331b7b08c410d8e03115737941aa8dfc9033247400c802b1106206445e86e3114220cc11883910436380a40cc38d1c651b8e04a80930dc507ee0fd872086d70254049837306d51b8e1b8836a83f707ec7a18931012e02547108e390bc21704720441f812a024c6f48dd31c561e6489b891483f7178401586cd0b41026e40c809b1c6e49249ff80bf012a024c305860f0c2607ec2d1841f0cde1b8a20fc0931bde02547138e4506de107a414c0bf012a024c371c3270b49107e1aa88a083f7025471380971cba399c2e08930813718d4328834b0c6a15ec04a802b0126094c2d1861103f6107c04d41fb8056094c70a80191c0a0254713825f03f61b8c86741fb812a389c0fd80931bde02446de80bf0522482c13e835125792066a36947528e220a42d685ab017e00a40158255103238541a5813b101e376418b8e450a164dcc4554829803200aca358828a8eb2474a39c5ad106550c6016801908f250c423a54719e861944060802b0c6e17a412b946f9cce15fc70a546d905e0064015946b84aa385412f8e0584623812a34c0c1250a456c2f45129812a389c04b8e5d1cce170449891291249519e2e691629f6349f490a87790bf23ec2a32c2fb24f950ce2db94329f1f173c2058f8e99570e1c65593c897d333745f48daaa8c7112c6ad4be9889636821e8c6010c0e185c91183d10d5a2fa2096c0ef025907f60fb81fd061509360fb825d0499518630b861b2691517e31290cb214551761a78d8aa657284459c8219153125664ac932b15bd51262fd830a98d35124a2e86190c2e186c6348c6528be17daa2ec61b16454c5698a86190c3651744fc53158c32186c98a545f8c32186c5308c6504362c8aa2ec21b15a5516e30c861b18da298c10d8b24a8b3060497550afa15e158aa2bc0d9281d515630b861b186d514e0ee81c90a7d1ed630c861b0f6951460ef80c903865092a27c6190c3626eaa26c65723d5512e7a285eca3d717d48f58544a893185c30d8c690c32186c63285b714c1511e0f68544a88b18149ff48dd8c3623726cfc4e509c6367aa21c63d0689510617c943f84ee0d72a1ec21b25e14dfe317937ea7673dd477383171f8143ee87d93b28b4f06f40db85a6a5d30e0480d83bb04ea4ba2a1dc61b206150e610c9260a86f087c2fb5435864e4a42a19c21b0bed3d962e785729e8b12e490f46dfa74a1b7a3e2c2410f891eb67a287ad1c113d167b2826104ba3d127b2cf3304ce3d92a18c41509f2104277cc1ab035e3be270ec26904b63872a17c65b033550b60ff8ed2a287131417f818922852b5630f8ad4a8573eb41d0929307b207aca0553fd80924ff2548cab31522086c4f9542980b21352a13c39105fa0d5a384c70905c9509632c8198a8473ee42c08f6680271604009542183fe0cd4129541f89ca5042955c0cd00f11c8e80d83810e453d067a08f4d1f52096c7ba4f419e8209a412f8f629e833d041318f2ea4db0ff42b15001a55649b27c5c4fb20d13e068008f810afa3e2a800c5810afe400257eca811432087c5024aa9842e08645a34a8f951e2bf410b8aa8951f086c10c8a8e9e573cac064541d84da01f2a0cc03b00ed4fd612c8255065a426a04fc037013d4efe07b8174a7470de40cd539389ea188c2dd864521224c8298ec1a503994bde27284f6a5c300dc03b447d88fa145a184c01b06110d6617e8358a53f070c0c5511f80b600d4201911e861300c420842e3806600c4184428d811a0b0c14682e2a47b0134118822b0b9e15c2917ce690275081e10382528e8712bc1f7843a80271d0c213800f002608d2908c3e926bd47760318065063d454e2e691528cff1afc33f84bf27a146f629685188e2314ac29e45f78e2217dc8ee47118e22191a8d0c5e10b39447e02d82328e5b1cb485150bd80b64c3c832c2510455402e31085d30cc50fde30785190a3a0fdc9af4fb5a47a199a3b2c52502ea1b243b24fad83b60e7c1ec4e9d843a43ba742c34703c20f62141c54b0eee1e1c14185649ceb0ddc88f4e3580b63c226f1c07126864e4a6e7c62b277d24462c4857f1fa5242e3159065210124160db818a87c30f840238014920306ec85e46a980c21aa247fc17527ea01da47bc4a507ca109247ac0f1034605d2470c03924210f161e2865c85670974159483f8c4620fa463c0d50df200e471a48ad8e82) (ReplayFast.packedGroup 6 0x1f743ec88fd0fa904c611792850c660adc01080bf018202dc795925f01220254049907d02b605840cb836b209a0e5c098436b816e006401582f304560a42117d25f04da008404b802b01264924290822f06d6408428e436b90fa24b495788b6845f15ec2d685b3045e030405f85390bd24b4498c88ca856f08bc328429184ca09b41358f2c84f7200413d83cd052222842408304852309ec240809b106624c4135826d052109ee41989310136099403080c1017e008405b80970122021c04a8093117a0adc795888306d6228492683ad07023d847818e951ef63b6c7bc827b04f2033401b81ab01ee129479c436b813620cc15b8383004202fc06080b71e560254049904d069e0e5c6f1824306d50e0e01080bf018202dc795883305e60d3c6f142b7917a20044198931013609b41328061016e025c0488087012a00ac04982b7261222842b482f3109a09dc7ae8f9b1f323a647cb825508a212941f280cd070a0e0c2bd90d08ad302dc0488019012a00ac7458569048640c22b4c37b1d1d0ade40088331262026c1368265017e024404a802b0126460405a88a10ad20dec2d282b7057a4cec2e78ed28b4b02dc121943b11e115a605b809505e6213413b8f5d064e3e52148c84d27d21bfc83090ef10e5026e04d829123e50d561bd89d685230a4484683548857122c7b7435586aa026c05b82f30b961864818880086ab24c4148809325d61204450884d04ee0d1c426883300320254015822b278a21ca148c09b06aa0a4430c80b70b96497c9ad82f3083f0aa432e429186aa147c92f809b0b9e0d5421580c106d615a4319841f0bd20a4489445698122024c834865120fa056c0b08197026110ae28f85cf018202dc00c808509020dac761940086d7024404a8883125220cc1a788730c5e090421582f706d60dcc1bf82bf0636084c396451f816e497c179442b817e0eb40158257110622f445089290702508a148c0c10bd200ac12b829128dd0d568f9809a8523160421541318f961fdc2d987e48137026c0988291123a51cc4948883018202fc01080b7012e024404a80931e5620cc2d085d10bc224d4498854b072e169492f836f117a49341aa934723ee055c3dd8ee31ece3a7c3b9825f091a15a21cbc60d1cc10d5644189350c56024404988a124be22f465581cb032e2002148c0b700320214285937328d20a42117c0970126182c28e4131813604c431b80b70032021428590888263026c098822e861f4954478422f923a006404a802b012620cc498830f06aa22f49758481068e2284117884d043209dc79b4355817e025404983b723022002187c93110662474048809501264c24450830f117a490c1aa82b7109a0b7410c82771e690d5605b80910056090c17993eb06f62002187c093012a4c244508481109a498c43982f906aa0b5c9f486ff20c20c3c0888eff10010d567428800826304c448e8355106616b4390892886ab04c4a3a892907421784148c0b7261508ce12185ec82634a140b18f42816b025404981308137025404980b50466026c098c3a72611026e11980b50262026c1aa94750afa160432f83130122006404a802b01263d0c12a82311bf6382c6f38db71c3e07e4148851f1c220e5c373827c8a3f197c194866f1ba2147c70d4355803202540158093122e24a444c8ee5116e0954417823110d2086c8778de51bfa37ec847835504c6459a119c0b5026202fc11986c1125224b444c8ee5076222dc1c380190056095441782311c22097c70146c1846602d4098809b0b021b042d68833017e00ac77283b104aa20d440888511c211b0605f802b123a248444a8ee5076222cc1c382551c2108ce05a81310136006404a802b01260bfc82682330d821604364884524c609546fd46c98136160400c802b046604c42d6802b04aa202c403821f1bf51b0600c802b012a024c17f904d046647e405b891710d2212410f8255105e0bcc0fdcdff1bf502d6098809b016a10ac2c0892503f6184c9ff41fb817e025404985a506de07ea294c0c10bd110ae06085e90056095c04b8e17012a10aa05ac02b04ae025c04a80b50a52385c215c42b1c3e15f449240b5816a14a62c0891712524a142c0850b11a216e441740b5805202fc0158257016a04ec6e840b58056095c04b8e17094a02446db80931bce0254705865f00ce021c07b81ab0a3e386c3378e11059a0d540bb86c1016a034c70c451f8126379c0d580971c2e0f94252802d003213a429487670e7e109421e84430822384a20fc02b04ae02fc014841f0c6624a409d88fb0b0215f46e88e1f09d219a470d441f8c1a00ac12b80bf012a024c2d2836f03f622044928933113a16041c88e1083f749340158257018202542f481fb083e10ac2c0887d125a0e4444c442b9c16170470f441f9c46170472741fb8056095c04b8e471bb6385c7c0831710f904c609881fb012e024c20f842b0a3e182c30786130b4620a4328890e885707ec09888ad083f025c049851d0c16183c30985a3105250c4328891d106616e446b413183f615ec04d80970122021c04a80931032422c9268dbb083e3b440988db31ba637846ed82cd09520f946ee806701a6450220fd08b249a36ec06080bf24aa107c2158539012a025c71480911b7200b400c83a908261234712442ba4aa025c048802d0032024c1aa8db51be2)) (q (ReplayFast.packedGroup 6 0x115c8c5940e90531fdc1598023005244bc441849b007620a41f0918c912f1fdc03880310036186430d85cd1132105423a48298fee03b41598023005244bc44182ef0b9a34ac44b868d0d7622646cd864d105236a244cc4b70bd9225e3fb889587c25062441c0d901aa35240b08d8485670acc3fb80710c3239a407682ed1ac200ec4248313026a05ac69680b10252412434983e100f609ac6d740b1862602c405781b10dc2363c1938d6a9093185c78242b38fee0bbc17684f30c3239a40118029051621242a2853d243e12d4258849b0566051c43e8d031a1e00ec42c487d807231a442c8d9b09ca34aa42cc0d9231d0ace27980710c3239a4076802f02d604d408282531a6e36146aa8d811b06359c04580d908c20f94159484980e2185c30d9349087a212430c8e690c0e181442c810f028e21cea2d8d5490b33c9c0c7879728b6339a424c4f30c3239a430b945b27523552419cc6928b6346c2728d5a8fef0bbc00d87f7010a0bb430c8e69004600a430186010c2e186c2e685ed1066178c064813310b221cc2d1884908d60d3c6aa8d7f1ace158412f8a6490e717b40998023005200bc30086070cb218142cc825310fa5134441833f02ae20a40bc8873111234b46d684e91389222644084e509c234ba441c02f04a6008c014917d064e22046908d8109d23622440c61b18c521f609986010c0e18140b18159067e07040874859834215ec21e80ed1b562054698831302521b143a288490b32368424f8429084e13941ef8daf08de3662424c6010c0e1814a2183410382055c08748338b9a0bb417787f70bda008c014802f0c02181c12a8833102a04d41a283411a6245f40b18db11b5e138c6344833909200bc12a82ed0fee180430385cd10b221a4419813502c60d02419c5cd05de006c3fb8859106521ce6938d9d1b3e31a2434c617069e36042c08d6690b317b40188850909317342f680311092214625b843a90931fdc30c8e6910a221240b18d5490a30bbc3fb85cd1092006c042861908de058c0a68159105235fc6c48d211b0215842748c8e90930bbc00d87f71067021430c861b229a11c23fbccd70c3618648a687f705da213409a8cc100c60c4c30c8e69198e03b40118029005e17341458cd1008e33742f685611e8a336c0d981290d7a1b6c2498cbd0546332c04681f90cfa08941ef825f19a6504c66447f78fee0bbc4248832909b185c1a78ccc90930454018801b0c32186c20a90b319a2124c65e48338c320bbc00d8031004600a430d8833082a3344244849319aa32f42589451216520d6099810e9067331406e8cdb0f3a1d54417c6d70352073a40cc6191cd220bc01d8818905f036430c8e6900360a2c41780770d1e1a5c86c87571066353441390b319ed20ce018801b0c32186c3ce90b3082a33942498d44905f036468a8d031a2609ac7894829804600a43038605207e071c0e1810e903300e4681480fa47648c415f43e187c21fdc21e86190c3610346ca480b881a36621f0c2ed0516202c038806108b6111422e8daf1b4220541898819029e056c0b0880f1a2a353c07786f92362412467c82a3055635e46b292c7011a07e41f08da49033202c22e8d8a90171fdc4058cd6902b185ca2e48118066007c745480f99821174698480b8fee10f41778085009e36543fb8dab08b2369c0b18d848fef1fdc22a845308ae36bc66e880782c6362a3dac0550f691fde21e86190c3610346cc846308be33446cb81631afd1f9630c861b08191f866768d91258e122c6c947dda192002c3ecc01108491f563ea8f4d1eea097471f47d58faa099412f8e008fab3cbc1358e0e8f9741340e083668f5b077429f4799a6864e623b3d27504590a461c3838d16a509a6085818a83f71eb4134829103f51b9e50589f5148d09a63d6826904d6097c70646c18c524d921c1c44b087e396a060c0e9017f013c042409d88aa400a016c1e32279008636086e724aa024c04b80190052048c28e860f0122066c1bd93a3249250bc01080c1017e02dc0168767013a0e0c002913d0a7217849b44383803200a40918093012e0244a17851d0c1e00843b385710f324924290809d0c161b242ce830f0a8a174401080a707051d9e00c80290246024404980970a3a183ca178111005a10542b982130ece1e66279854511c91d9e42c88df0c464aea04ec57101391b0636086e78dce1cb692a88e48dcf078c3f546c98c1e182c8d046c18122024c0cb87ea87072484489850707051ace80f906d20350e0e01085b50706178446d45a589f215122b4c405112e39e21d4c4f923dd0e1627c84d6813b02740104383804216d42d488d084f74004402402184f60084487430f818202fc04b809327c9008601080c1005a0c3c21d436b859a1a0a187c0c1005a0084002863520f90ade04880290032024c0918153033509ee01080c1005a0c3c00283a9087508be30686110b3904c62838478813711443594021813609ec846925f056e04c43e5822f0222203c40a8021017e030405b8f2b10160bdc186815b0e1e4a148128719106a47dc82c85d10afe1684417422f901e205401080bf018202dc7958091005a006404981970396202c17b8161250a20d49a0862b145e20441de8cab0e6a174438e85a120b215fc4174131856e497c136826b045e4a1409880910126056c0b081970fc2) (ReplayFast.packedGroup 6 0x1a3c35486f10db6126c13e8225021e345c2b081c31a4a34bc41484a71a51065606a802703e607e404686070c020bb430b8075069e05e40a7834500da056c189803b051606941598d0b032a0b3467f83e11a2a5064135868d0d1e1e7c37886bb0db6126c8838129025e088c112810f06a603e4398855d03861c3c68984eb0d010ace06a802705da185c03a834f062600ec15986f883e70bb430b8075069e05e40a7815b01620c4c09982a3004e00ec68f8d071a7e206437c4179816200a401340b185da185c03a834f062604cc1518091004e008c300860705de0a2c0a98161028e05e40ee81e303e60f0482683d1068a1ab424d853d096a21f469680b11b1e369c07780d91aee0dae046836a87a3180430d832712021f8440d940724450f0630386590c3624141b38711064e0f44037881b11ba097468e8d6909ca35aa0f9c6070cb234446838cfd032a33fc48283670e220c9c1e88d0500de097468684e5103d06560fc831321861af436190d70dd209f46858327221634120bcd45b004d03ee35b86dc80eb01d401380fb03c6516a07dc07502660244013803b05de03ec0a491491b0e126c0bc40fb8c36008c0998075032a0a8c6b88091004e0bbc17680fa837f007485940fb9a123484038816b03f20234030828b1b0a220c07d81f31e4e06840de81bb1a6e36246be84a1059a1bcc13e40fb80c214ec6c484a1037e1a3407d41bf9b1206cc077808d0d761a949e8864d059a0b2c16783c11b0235f46c684b7244506560ca812280eb009c03a826b1b1503ee30c861b2832503c21e840d1afd01d66a080d5004e04cc1518d7103f2024401d82ef05ae173414580750d1a1a3c37886c70db6089411187e5037e04440c88d3704fa068c88883bb0e66423c398830d01f605da0dfc03b1a82035403a86970eae01c40b2806b284a06fc3cb86190c36103421e8d850f3a40fc6c447e59e161e5e6bf85611b1506de1f0807a8267009c01d82130046196417782ed0b9a0afc1f088b301b201dc34686bb114233ac30b834f02660c4c66f81b702c2053c67286f919c106dea2d854503c6185c1a78313028e06dc67090c319c506de04a9227036e1e5c79347e184d609746b747978c02181c30b834f02c2051c1a287110d59009e01387f70f2e115c3f047978fee009c3f2829f10221e5c30c861b115a03646768489281e33c434b8757116e33ec45ec4a3097522de25984868fef0f843fb48b399e622861f087968fef009c679879785161e5a3f2c0270516339c1f087968493128442c402785561fdc0138249087a115c3da8d588493009c3fb87e505560a8c6a9808d04920bbc2e688a1031e06546998d03007203c4037809100c217b425b8f4500ee46dc8a492231ac61a340d08d1b1aae128435d86c70d4a05dc1c781289143009c3fb82ab116601546ac92c7114122ce17790b2804f1fdc3f282ab049201c41778d5b08964bb46b2802708ea225a091c0510245225e30c861b28aa225661885b714a1009e22582ab0122186430d8055082a3c2c013818f032a3d146998d031ac603c401c81af11fd20a602a86190c36225a3fbc2ab1abd1f9615580d91abd0926176824901aa033469d910119c9092644a8249087a1f841558d591abe1ed4a3147e1887a1f946ca844b0fc1092644a86190c360bb41248d5f1b2a440414f805b10221052124c895051609243fb8829053e204430c861b115b016c20a48ab8936070c087489d80b2048a124c8950c32186c1558d5900aa092444bc3e90829092644a82ab1ab2015469d80230c3618146ae824900ee00e4681812303221472124c49d0d1a1a5c39d87570f3a1ee46b18d611d6209246ad91271aca15ec2c082551aa12256176803d112a225c1558d5f08ae01dc34b889d114312246ae489d8556357c3ab879d1ac6144c69981a300ee1a4c44cc6d71b89225e1768895007a225c6798ce708ae0a7c40880770d2e1d5c3ce8cf726be1224678489785161e5c22b84451b364b1c2468da2912b34ec6a4910109263392414c79719d91fde3cb8ce6882733f44138ce08493186430d801d228d043e30c865905de1734897913101224912011c6190c2e0bbc176801b1cd21fdc08780fd01fe008c1a78153022a0c4c1248d1b1a6634ec86180d520921a4c1f092e12166339a124c023021e04ce0ad815300531514a2d4023821e1fdc00d82ef004603540668d41208233aa011c7f70c3239a46aa8133004600a4897849b0062006c30d8d85112e104c6bf889508ae462a0bcc8591b0904ce08780fd01fe34dc30c8e691aaa1fdc01786050266072428c41339a421804303833f1afa094c6b3825d03ee0922087c7f700e2186473480ed0c0e185c30282ed10520684099810f036e05941a7831302f2340c68d8d3b007204a440cc0d50567412434983e100ed05e63fb803b1052181c3028133021e0bb430b87f700e206dc0b2834f0626070c0d082b301da186c44185410a1a10f40bc8077247234aa0bcc8290c0e1814099810f0fee06dc0e1865902f20bbc21e881890530acc3fb86191cd200bc30d8829026a05240a7810504a650946aa8d6704ba24fa414c0ed0c3239a43fb82b3004600a489788830062006c30d85cd1052357c6818d1b0072227421e889900ee356c34686bb0c9a358c25884151aba12246ac489d8936186430d84131ab2))) (q (q (ReplayFast.packedGroup 6 0x936167827e8447143c0c3421188d602fa105c08d25b907ce8e687ec836f4d348fd9320832b135c8e987f483233f3c6104179973a308c1c08be2826704cc5b08391175d04ce1c6838716a9048e5b38ba4821f0a449c3404b96be0e445d640299abe35642498ce6804f0dcc3e540238066082c84184148027009c0098029198a012c0b0814719b2330463484e509c6334c66d806f0045012e0138ccd0053004c30b82ed00520d3c6a0804b02be2122025c2ed0c2e00a41a780131a820514690806918d213942718d811b12008e0de8022805301a400986010c0e00a40ae81630296352c68c81f318d2139427183451a8e35340e480228053004c6a0802902be361a014c0131a8201a463481450026350430086071a420cfc27284e3037636046c48023896a043a009c0270c2e0bbc176801306260d3c4268023009604fc04281591a4210f442481a51b0a03746e286d90eae02c425d8d81093a4b1c6c1402385da185c0098313069e3424145802319d6209c34f86d7004e21340e586191b0a00a4690814d0a8a21cc6e281a1245d00a601f81a51da9008e176861700260c4c1a78027109a072c1558491036e3552009c1cb004e0bb4145801300da04cc0bc884d19ae330406e81a50046059465f8327236203bc37c8ccf197a1af415182ab21ae332c66381f906d609f424d84a11986043c0e18cda80471804303813305da009c0bc884d0052056c19f8cc119ae004c01186590b9a048c40782510322015c8d7419180260bb40138179109a173432c880f04a201b41084123834a037430d81230322330c33d90c282f300a40ac801302f200a40b181330cb217340ca820704a634846aa8d09057e35c40fa806301de1be40218491011a1af4236846f0cfa36041ef8d7e832b004c0bc802902c604cc03686010c0e196417785cd067e065400e804904aa084615f85ed0bc60a241d2810e832b058c0e58085227a11b423785ed1aaa06546c586191a4236046bf8d8909d2453a0cad44522f905e602681b0826700a4013814d032900a60e58545005204cc0098d8728c202040d888728267072c099816c8053004c0e580270c32185c176834f065605e40b3942d0052331a0dbd13d28b505e60ab801305da185c1a7832b02f234440e581b682f3055c30b82ed00260d3c193832b00da072c14581f31a5a05e46c781a501de1be415182ab09221af43628d771ac210f486b875703f209f469c8da701ba1e741b588ab1b5907ce1768617069e0cac0dbc5cd0c2e186c2a29349010206c441985ed00f712dc03d41b18c32451203dd4130b3200cc21d4013804e1804303861705da17341458013199201ec6b58d67069e055c0a583451a0a347463491b109c633a46b6882b0bd901ee0b18d668027009c009807b026606560a78ccc826701ac1768027109a04dc087849b0396185c30d828b19b215149a4843d19ae037425d8ccd0ea2050486c8cbf104e516c65e82ab198d01ee009813f029634240e5801305da04fc0a685450296009c0e5865905ae0a2ca2d8d5522020a7c0cf8ceb1ae2033c413803f0d42513c34e86e5215a093c2d68e8724c1004e1458013032a01ec09981631a4246c40ac81631a1104ce0b18cea80f7065403d801305da0a2c0d881b7026607cc6778d27236234320f9c0dd01621d4c3a886bf21b2104c097c1a509ca04ba0dbc15719d634846c08d85034a000476a41b18c02181c424817902ae0d020cac07b0026009c300860705da0a2c4268cc119a632f41a081a5019e46c465f815b19b2139409786c50eae335c058c49f088e12ea03dc0130396009c30086070cb2185c30d82ef05da1734145806f00f60d3c1a28195198232f48d88cbf056e056c2a28cd90bda45f40588cda832b004c03d815702c6072c32c819f0c3615144dc417999ea34b48d88d10826733cc68791b11a5502c6271888080f7009c300860705de0bb41458341109a33ac69091b11a12012c042846b1b0a124c6bf40138396009c300860705da0aac009807b0682213440a8d550922097c89e8a2480f7181c300861705da17341a783450bda17341778027055601ec03782a3096e043c0e080b11982332c66e8cc304be0d0a058c157284a0aea03dc06f0122331c68d849108da35842f68c6909c645f46b1401387c2181c30182ab054608440e580270046180430b82ed25da01ec1a783450162004c12f8cc71ab612440b1882b227a22246b04013826633046658cd719a6069416580dd093e004a099c0910c0a01a4024849102c620ac01a847107d2145a058ccdd1af234c46d58da102ae023416581a501ba127c03a8d1480f7180430185a30c0e0d0440a88691aaa097c514407581de1a0a013c0b101aa01d41768617069e01ec1948327062604cc15180270076008c14583e128321a3434786bb21821b6c0bc86e1049a0b4c12e857b03ee42b41128d790b0215846bd8d751ae612dc8a841798c36347437c90c31a0a34d40c88122816301d41768617069e01ec19380b1062604cc1518027007634fc69e825d215a430434681b680f702c4176861700ea0d3c1898027007605e40a7815b032a350c6808d19036203bc09490490d260f846a7826b00f506560f980750c2e0bb40bc814f032a348c16681a701aa009c0fc808d0c0e18041a7834500da04cc01d828b07c234c4a0c826b0d1a) (ReplayFast.packedGroup 6 0x3484237846b087a02cc6948d25200934a66938741209204bc8618f0e9a4f10a41a084e5201d3496754848b1ffd1a0e0d2849f00161a0c07b8f0e8207040c90382309a4704fc0ab8ee69a4305440ab8f209a3f49c41184d1d809a451268cc545037a14f268bc34b0c6e4992689c05304613446036803504aa094c26692069a1f095426684ea8f63025481e436381161ec2134c1c106c609a2686ce7d0c89342e1ce837106cd342680f902723ed341e0c389029a0b34144a585a9128d34162d685b713c92a869868a1b0432086c55049119fca24447ba4d018ce63d1433a4cff811a0b0c8694bf18b9e2fc41139270853b0b7410c829c99fb1834308859e99f7196c9ad82a90be90d561bd8355138133de32d850723d533ce10990ee934713f426a435586f60ddc1aa83731326268c4b989cd19f61c3c67b8cf299f725cc9a8873099ef0e0467b8984924b16ac4924cf786fe0e1c4f68cf58c7614b433a4cf3a1be409426287ed02e246f43bf89ed0a4218a433348dd91ba0ef2678c6251b9133be1f384d499db18842d8864699d70e1c67248e581b62392674c9af0b6224f2672c3bd21fa43e25f8cce50ae10fee1fd85b70b762fc21fdc3fb148d339674d82290af1338e113936e99c319041a74cdf80de11e44514cdb83964fba1acc38106b1336681292248ab309a42ac818a99af0be466ac21b2701334e17c938099a31844181936e999f196c1fb857690d721ac8ef42d185a20b347af47b7a516145a0bcc3870f6d04ce099817887bf1834303861307bd332e08381c4999321a428e4b8b8c4a187c5c54cc58a02001482184b51205330e08b811f00691b7e09a86de8d37068c34d43c189520f02005c0dd001502c606e80b0870711241c14cc18b6e50f2133c2671c3932fe06b941c96c300bc5b042eb86f20baa5a7c60f169d0986130922a92431404490481b8c06206a1f0c49f07c1093e074824e8b2f025c2cb4cbd812244aa655c0cd25c131a6176915298ab00dc9554baf868e3eb2476c65f11d92d363208b4c974b01a4a044b678b9a4faa5b0c01b27812d3e26593ba969b187c6fc486d860221b25a2c5b5257d0fc61f383f109b52cf676293d0966b038c7854b2b81c6375258ec05721091a6e06781ce813f0a3c04f466180aa0fa420845df87861972068c0d10d3506d60da86610bbd2a762e585e3085e414a40dc6090c22206a517c50123dd14fe29f8b3c9453140c8344a178e3a0c6a505c2410b1d1f1631787c492e30bc48f949358bc23a5a499c535232d24b631a9299214a38c2494c47b22a211e2492c54924d92086262882090670de44194921823e101c26c491d8ee6151c2b1491787fe135248ac4fd23a52406088939091ff15249bf486f8c3239c236dc4f526e914fe29f84fd165514fe36d853f03c625c2435d0fd27911b6e36d85ed11fe2d3429085d110d613cc29680a7169d21ae437886b0db623c42a248ff920223fa489c5490b56162a47fc8ff250a2d3a47fd15b0db6197c47f490f8b6609047c448ff8bda12e4a0046db8a5a23fc36d8b4d0a8a240627d8b2a8db7173454e85cb168a151436d8b1d09f22caa36dc4f3169e2cd431483fd142e1b6a47fc53b0a562cac4b88847098a20b40c693350a3923f698d910c8f3f0ddc3cf48fb86ea06043ae48f1a89617d2472c08d21cd237e290877e91bb41fc18d4873873a21cc99b42718dd609c246dc76f26fd234610f8773211e232ea248564916704d41a248ab8d6e167a3b0c4c50ec122860e385389113417c3544393897219bc0e4888911420de41c9809326fa06041a383b4872707243378889114201bc036866f039212e40c083b5068e0e4c9da85e891430724337888903020ec2444c19b27464a8a441c61106060c049388ef691030be47a445e78c7214c42f3867090fb16a431090dc90e70f541e98f450ce521a60c581c30a2d21361f980049093172c8bc4833868e4902414c19b00a206620cec05700a606721abc5c5248e0d5a40fc3770db9206e1f984369033297c2db8c54902314bc9de46db8db616d417d45678436159c188429d853a1592407c1c90e411fde2e692e48fcb0dec0cc45678f86159a3f0c5cd0be91f7604b84b124391f2e3058613067d1e7e17683d28597501ca2380c884ff01b413f420b8596082a3cbc4c50c3e20b426d84f307f2519214ac29522aa0c2a37ac5a10dea10b421784868de7036c38246f184ee509a374d2ef07751b961c6934c8dc30dec36ec5cd21291b6e2da856a8d87072429c46b78c22182419e46ad894206d4352400f81b6003a354c37907ad1a8606e91928d3f07fc918822d20523b1a34ec0551e1109fe0ff827e8cfb10f4821424d8b8209322d1c207214a0afa135c44b04d5166e84d8254801f0b24869400b893e069422384e50016003c3ee400b888e002a2cbc4b30651002e0d284e50015157605e80048a1f164c2cd861489d716442cb436fa52e10741b7432b83520caa253c63d04a2167a21dc0d500ed002e0058424882711b482143e1887e45ea1efd23505110f46362874508510f062748428874b036435441c5838a04ea1a9c0dd025e02c43ab86c4868703ac8a4434187ca109a195c4a120650ca603480e901910ade0d382c70d490ace04682cd21a509fe3d9920c84fb001405e808484d7036403c425d81be12ea127cf1b0109)) (q (ReplayFast.packedGroup 6 0x2e40368069002e00940fd82430462086c46483c1273d08c6006868310ea136446a806d00d2205c01281fb05ae214c30292f311b24a1428188be804b003443a885305ee205c3028017004a084c11890a310ee1c3c46687190c5e0904967831b11b20dfc3198f3b25ae4dc234fc2f719e1159e2a485668d07030c0378069069e142c23c44d999c2030e02f80c30a0e136206bc0d501ae483a32ac5890b023e3226cc0c300de01a423c40c3917e181406186830caa072c035806d06760dfc94a800d11861a7c26c84f323b11a7e08e87e28cab01ac034865502d91a0e03580690caa05b40068875039601ac034816b0222030c94a86250c0a01b4034885305ee372486692772741195645f84fd00bd030e0618f0700bd030e32a80c31e860ecc3028f4300de01b4006887511b20e3434186510c6a508c466468380da01ac9d946558caa017a302c60500d2337a302c05f0a0e228a2b7c371073a4cfc43941eb83d60f6a287c50f0aba32b42dc8c588abb16cc2d68c528a1f297454085ab15090e0e1c18e6f0e16401226cc0691c790e0e6fb83831cc913362d69014883b039c0af80bf09b90f4630584ff20b50f062e5850312550dae30d91d709a22c72107c55303fe15ca096d1f5041d03b600284b501da14f40af854081db04b400284b501d9093e4ac932a81db16642f9824f2116124482180ed12064d242868fc91d42124c7ed4353a1d6090a160c6570bd909f60498f86825b09f400e812d04a5092e38193e8825b04b4309827d003a1b3403f84910b3201341a3824b23360d9c5b39304849704b479f860510f61072096c12d04fa0074287832504a504b6248816302ba055c02680ed253a195c32c819f025a0afc1258d591aca358422c8896825b124420e86590cae013400982c081db013c235808501670f9c235855c809b01340ff80b3010a02f4918812d22ca03b204ec443013906c67fe9007087e4042096c069009a07fc0d880b304a6021405b9231025a16448ac823101da0dac31e856f045612448cc82ff06a50dae2018c2a86a733ec93d43418666040a096c04d246207fc0968252865b0dcc1b340b383fe02cc12a42cd8c462e2a156c2ad09d2138c7f442ad9fd613947f8412f99861362081c615099a040a086c1e30fc9040e2658034816702cc0ff80ed809a08c42a7923c816707fc12a81ff009a34742b7822b2772429468e80690166008404180ed0c7a013420093a50206057419f8a9d2441040e02681ff00d24294235812d1a3a16440d8810d00d201340ff90a50166008468e8401274a49c4076846f025e040c0b4412f83fe01a405980211a3a04bc852804d08d604b420093a5045615bc0d8910f252e0a248ce82bc825f07fc026822b05524582096c1ff1bbe08c2076c0b3004207fc026806904a608c409a9270816703b40598ef502963f72059c04d03fe08c485281ff009a01a4200856f016602541e840b383fe09542bd812f055a10f423580b301da04b424f832d01220b3475a8ef11dc23b7c73b834101be00fc1478ec10e790b360ff82550af60514a10814b1f3e0dac78e8faf1f560374166835286d7037c1618fd906a702440438093093e019c1a0873f21a6122c75381ad1d050cb62b790a503fe01340348cd108023442156c1ff055a094c0ff832d04a90ab61f4804d00d207fc7848097036242949d28d0e825f07fc0268069214a1a7c11882ad08021be4076812f0d3e0aac1a981451cee122c77843539d12122c792412fa14a02cc02681ff0462100434f828b24620cb42bd82ab087a11ac076812d093e03742f18487097610f43a987510e7e43641a08ecb104e3aaa096ceef02963f4a076c1ff04a602cc237846b087a01340d881ff00d20c4c0768ecd20224014272812d04621b142b7874511ee403404b8f0919a2343c6ef825481db07fc12a80ed08de10f4034857b025e127c1a986c50e8a1a0c1e0842909ca3ca480980e70fb90d4e1968591062602cc237804d036207fc03490c304620d4c09684e5021a3c3a1a9c10d1d6d04be19685910af60c4c07680b308de11ac21e804d036207fc0348f23200e3b24073815d046210042b7812f021a3c3437c81ab21861b143a28fff093a03bc803806906d6138c1a946f9812e0f466688d1086d703bc0348fff167a0d4e80484b906a606f48db836b01a63aa21a9c82b09163aa2086c401012649c408693b6825f100431e8125012a22dc6689271276e3ffc19f810d093a45f47868ef92012138c59e40ed816611bc235843d034a03b4852831306a648ec2bd812f1b8e1be2097cecf1d92127c09784e507a10d4e21e846b08de03b485283130396049405981ff009a48c42bd832d046205a4200910f0bc6121c68f8ecf06a63b2268fc0dd034a03bc37c904b06d71a0c7d08fed1ffe12741b54683893e349a196c63d016611bc235804d1bbe1674307855509ae1052076c1ff04a610f4235900508de404427280b31d9a507c362874511ee40340e58125009a01a40ff8f09060606c411881690ada0cb42668614816702cc0ab8fdc816702cc0768d211a46069485283131b8e04a2059c06903fe38d469190a506263484237846b087a013468f8093246215ec0599005201a129469440b38166021c04981571a4642941898d2108de11ac06e86831fa502ce918857b0122024c69190a50626) (q (ReplayFast.packedGroup 6 0x14e40648507288d051e627863d0b3e33f435b86e9068a051c89e433da27e0cf2460c1e7226a228653185b718d91efe2e685ee8dd318f439088a1068913ae32b85f4898f01eca21436f949e16dc61142bf93a216d44d541e7912a079c15f85d10bc2178c40c836f0c260c0c18084c70a4214e405381c309e634dc26a92d90a39131e1b782ff05ea0afc2f088190c3e178c2e8889507f6230427983c9070e240c6878ed7022239ea1b7c2bf0bc220642e888950c3618f4010836f0a42029c26284f3066618521b7c2bf0bc220642e888950c3618f446084f307920dfc26284eb27550cce2ab84c6857f079c44a82bf0c2633f4117832f20861c8448184b5061314e40e1851c857f079c44a82bf1a8218f45cf82510c360084426859d0c1e155466184db06660dbc39083ab064e0cd424380c906121044664807f1a7d0dbe29c81c307ed0cce31e87bf0a721b0c1b742bf912a0fec31e80212502206419988c10dd209446a18f3f13ce16742aa8cc30c1e02f448184db0be6466c184841100aa31649eb8243057d350e44a863d13ce16742aa8cef890e240a4f3d04312051ba627991df0f5e1cdc31e93ab06fe1ba2460c8c11129131e30785551986135a199cd071129079e44a84fd112a35142638cef0bc614f40108d430c260bfc1818325066634dc26a88d907d2079c05d81bd13cd079e064854503ce33226a1c61b098a13aa263c63d261e131c9da4cef8c7a16746a184c7898e33ba6a2c60f0aaa34dc20884d49a6716ec2da8a72973f16842cf84b5173d344e15c8d130579225669988949a8700146a0c0bd261534e62da8a36903320642dd8d389a7f077c08d81649a7b004c85d4d398b6a2a0a69bd42909ad34d61de81cb0a8934ce2dd85b514c934be58e84da9a1f2c042da8b0698a707642a24c4f8bc610bc2d04c47963216d459c48fd898a23f22f3c5b5191110662f3841883db07b462947ad969e332220cc5070f5a343a092c63d097a183c30993b5068a106409284f0977b14ac42f48fd8c3623f25dcc11108fe14fa062c0c5177226b44c58965198224f25dcc0c51771233e27e88ce977313344da40c59a5e313c6238c4f17722ef42a5861f0189313e2668c4e988f34cc6234d2fa78e34bc5d98c31162a33045284d339632330452a4d2f899a30e2696c1710efd347e0f486a89a130e4417e861f1a12407c7c887a50f461ebc77e81a90dee1c6439b84ad284e0c6c88180db04150dbe17f81c703860dbc1a244cd9a3e4dec266448d9d4a12342e34d2b843243a2062c0c51601349e17b887c9a47186c82e4d1f9a3e13341188c4c9a431b841824d1f9a46349c68f84cd1a520c146904d298c3621ea693c23109991eb629987ac9a47347c6918d25963250cc52a4d23899a13f402f4d2192ca50cc49e4d1f935a133468ed3c7188d31462d88c508ca7152c3294d118ee21e149c44d0fa88e032202fc4c500bd34062998674985f30bc5064987930e494a67dc3f919ef4a1c63f4cf1898a408a617c21f13ed23064c389028fc740b429f466d8a6a19da2c3c2f110ee256433640ad81ca02b2266cc2f0b0e23043f189a68683086474882dd0ef21bbc266400d801a0d021b5c00d06d51ec600687b084fb003413e4103801a040a2b7c00d0add04be006812e963b003458e4ce3801a3402661c00d19852fc60068bf099c3003467b46df801a1b7a66fc00d19c533460068cd091e300344784883801a220a3eec00d0fb922d600688b48da700343694889801a2222165c00d05951a76006869c98b3003471a4c53801a4882615c00d276d2ec60068e9a97170034a154b89801a447a5b3c00d28992cf6006940494b300345c44959801a502a0efc00d03bd0e6e006839a91b300349d248d5801a4cb2469c00d26f92336006933c9193003493848c3801a49e245fc00d243d228e0069222912f0034897488d801a46da0ecc00d03b1221e006917c90ef003482f4875801a40fa064c00d019100d6006803490e7003480e4853801a408241cc5cd272d20ae1d3806e902f46fc0bd47e3801a14b4446839a8ea314b49664399801a0e622c3c587134d1c2e29691bd20c6146a2c3c587185e0034319852d24ba0e6a2c3cbb31862269c2c387c3185d161e4d38c3717d630d461788c10a5a1c2c9408751237e30cc5b48ac305fa0e0489c82770b0e1e923e1c52d10bd1d46006863b07351c2e006925d0a5a18041cd4703a346146a37cc21b0a920bdc97f91208d9b1f0c74846c58a1247b2341c3a1106519561bf87ec8497092c93046059d22086416e824b84961de226cc5b70b522962133c5211a0d08c629691ca826314b433840c5a16a28c202fc52d237a1eb40ca401786f24352006c00d002e22fa006c05f001a030e0f793ac817346fc055406f86ea4ad2036c37f06d101ae24f842480d3173ca1d402587022ec480d400d801a005e03780690262017a006c0c3002e0d2c0069295102e214c012800d0436232410b88390b9e084c302806d00d601a41338f651c62184430488cd068a16c43108f16804b030c00b885306964a540068817004a23342d88ced0c421e943d5908f0f020c2c87785fb110e3cc446c80c50b1602e42c640c58ba6234a05cc00d1e6223644669295018a01ac2c48655118617a42748efa804b003431e929b2866232200bc683001a136446a8853102e) (ReplayFast.packedGroup 6 0x9541cf841902960c92263c00d00f618ec0108ba32106172c2a9825526b2129c464935d098e17b433785f50756032407591a900f600345d18136898f184445944a780f600345d19354809b100c026447d804215d430785510aa6330c26d447388e6148423e43258c2218249d5847a824b153c31e8021253a102c2018324809b153c20588aa801b013403d800d094e172c2f68507024a12e429e404d80f6172c00684a70a7200845f885ed110649cc31e935b153a01345278139226a141c0e484c708f114e603d85cb001a129c2f685f50a720bcc835939d0b9649cc31e935b081208ac107929908d2151229cc00d0666129e006807b0b96008429c93fb0aaa129c113864390e61686661940c8b3b12e48e54593879e15022c8c52f0a81155600d840b0aae0fca253c64100f61ae429c8555094e33a22abd3fb0c3200842b8860f0c1234ba2aac5cb27f618f4763935b0a9e42f229cc53926aa01ec8f9807b26b60aa4437453980f6190435c93df134e129e2dd85af128d045608c84da801b129c006807b022a1366202932e822b045409b44a7801a01ec2e589b9025f1014280812e873f154c128c2550d6d04de63785b114c504962e59400822b003403d94170a9e172c939863d26b601341098a9d0042094409b839f03be04544648cdf094e174418281250c862fec63a8bc522de2c92092c07b001a00844418125240d045608a93a6824b003403d85cb24e610042048a9d0a9e4d6ca0b8021110608ac10784a70ba2121c18284d90dd2146c0b88c750c3e477c1e487a50f461bdc3ad81250a720e1c5e14539981a2c345d594411571136636191090a350136235804d25310e7e03d800d282e26e209bc5cb24e6102454e935b0042220c4b887f7048608ac1cf8137041e510a128c00d00f6172c93984090a9e18f401088830c3211a494c8251020510c62678614885b4d7c0c344198c220fc2097d3fb004215c43078553025d003603d800d0c821ae41cb89aa87e700842bc857308162ec21f8d23106890f4e2a98cc2872f16ec2d78a74801b190403d86b90b963b1c9ad805b0a9e18f4010800d27f60c9698782511155003602d854f0c7a18640109357081e47a428683e72532013490387a1001a0c940b5433f8c760eac68042bf8ba24a4a03dc07b067e0afc0f5802d072e16c44ed4397857e01ec0f5833f005a251219fc07b03d60afc320802d1a090cd660e85b1148d0afe03d81f0845f08bc15f433383de44f20f8d39503e229ca197c77f09620c0a15fca830b6232ba117c5a90b6e2a1a0f8c5b11935075e0eb837902fa0cca0f5cb4509b22d146288a5683b734e4518407b80f60d1c0f8839f03d6178c2f983cb03b614ac2a041db80f607c41a3839f03d6178c2f983cb017a076c320822f057e0cfc96384b50a1a0cbc19a8b4f0a2d0cfe05e85a1066a1434197c16902da046c04242bf83b626e2117c07b03e20d1c1cf81eb0bc617cc1e5919b017a076c3fb863d004210bc2ce89b9072e467c9fe847483e301ec1a3802107a60bc40f881ef07aa196c2a0852f10e9076e03d80c303b507c60ed807b106626e20edc07b068e08bc063839f03b604dc41981f106761f2c9fb8599057e1404460422f8c3601ec1a3863d004208bc0f585e3233617cc2f6833f023e045c369859f094e167419783f319850cfe0f580bd08ee0d4c9008055238107ae0108877019245840f5422f80f60d1c31e802107a621dc2f1919b08320f5412883f1027a330c19f8431045d0fc6010807b068e0f4c43b85e323360f54416863d02920cfc11783f119890f4e8b083d2866746249d14303898a03fe66480ff0a39090e01080c883e300848cd8a59073e0f520f3c0210a7a34642a2852b03e203220e0c0bb26c1059e02a819e828f13d453740818c36131430a407b8486079c010807b028e072418180210392140431e83330101051e121807b028e07043bf4147848601ec9408d070761020601085010be6186c31e8c4f0b3e228c194860f0aae155423d89210dbe330c0b3407b83ce090c28080210e4210b40a385e30a72071c03d941b010209442c888731181051e0a385f3113a164a216c1e70486140401089e7085a04dc03d92c508e2506c1ff82510b2222aa216c1e70486279c2f18501004203240418479085a33ba23bc9430b6e2742040c5010102101c23b407b885a01eca218613124223624f3c1e70486279c62c85938a0218f401083338be6164c199859c8b270944216842f0b26330c44b8cbd065222ac116840700b9316631e80210b3e33f43078345124204d43694a4f8042225c3f048c18c36008423892c507fe30aa455c61b10e630aa20cc63d1155090e46081e70042293c0e48243060717842f18538848700840f383031182293c197863d233617cc1608c59272e1734121841920d603944dc942f072e144430a4c59804207242f98539017a3162527c8c103ce00843908a4f0bc614e445085071a31293e4608021149e02f406385f318b3090c43a4a4f83ce230401087210a72279e2f9889d817608ca181c8c103ce00846278303039222742f08538913b230418181c903ce313c31e80210b3e466c2f988a30a720324072841913720e5e2aa819f16c2046c369430383ce313c46080210e4214e40e381bd28860c0c1cb842d11b202044508507005a3ab444e81668a73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8be1448d12803701ec00d80bb017a293a00dc00d045e031c03d85cd018a00840df801b09e604dc43a853c8037031403d802107e62fc400d90b3001a08bc2e687f70c820d3c4dc85ed0966141c7eb41bf8b9a178c627919b04a606fc2d1433586ee47c2121c897053e009a117c0c500f600844dc87e10a0e44d444b81bd0a8904560c3851a814f14dc481407b818a01ec08a80a7045e0cd4121422f80423a0427c85a5045e24a429980e701910cd62e5812e814f031408a80a706a6172c1cb935d00f60cd42838928872f031419980a686a703141f9802d014d0cd601085f521760ca2117c5310bca19dc1fd8540824b18840924115818a08bc19a83530b9600842e184050aaa183c08a8bb086a70cd411785cb00f6029c2f685f5280212e442f93d8866b08bc062802d048701ec0f8422f818a01ec121822f23e6172c2f6833327b108be03d822f06a601ec12180c507e63a042d2852103960cd413d839686a703141998242866b0cd42d485b71491090e23b80c5137210149ac85c30aa6172c2aa822a83cf062499140a7826e01ee062800d0042079c03d80a704860c1427c8398848710c49408721021f07241d640a7818a079c01680c500f6079ca0b80a7060a003412140a7818a01ec0f38305001a008420c8379265e04740f0919f033d01ee03d86390bc204c403d8ba3114101ee0f380c5001a008403d85cb153a4d6c109810f0bda314c27980a708f9043e03d861903ce172c9e5800d18ea2ddc59282f714c62b449e7810f036e2fea053c5d10bc6029c29088b480f703140f3802d03ce0c14006807b04870ebc099800d0c8208b41a7824f1e8d01ee010800d03ce0c1420c81d706f2031411682430bc610bc62783b50bda17cc129801d00464804238807b06a5060e00681828863008431c93970bc21c841d186570be621dc2178c4f0d924a4220cc0bb017a07941da888887f746542f943f3927e16dc4dd41b5895a06d2099c00d02660fec2db836f07e60e0451643fb801a287c2db813287e728f42db8be287ab4d8c42941e7818a0f542e5941717464d6c109800d12f226e42f685d11386259c8b4907909e6079c4cb43d587aa24dc2db895687ab03141ea85b707e60fec4b689d1254e151484781cb0e664414199899c87f713cc80f87a5211e4a9c4b643f3801a25fa1eac3d5128a252449c8653127d0f56006893a872f003449d85b712fd09a60f785a4830728b42db8b9c824b188c3128b86818b049413493c70189051e3128147177503160c180c527b509a60c180c519d1060e0928183278e03141cb41838b5e16ec0628946828f315c565814717e5015e3048056828f09dc17b901b07021c8c39386f705be418438e87330e623a7418e8f83077904969aa80c5828e0f5430d91bf028e04941ea8021018a153c2e782271f1e4fec43985a1135503160a3812507aa34a40624147824a0f540a3935b0426172c320802117461ae40c1826913560fcc4ca8d070a4217d447882d70a8a4abc27984c684d300344bb41db860620b20c1c14717460f54763935b0b96190435c861b250617b42f193e3081608ac8da81ff0f59051e1ea8147278e04944d681250b6e24f20a3c125018a0c144d541358a5a09a433a412587aa008409285cd030604d411393fb0aaa190a09ac3d5024a20e42bd87f70b6a186c43d85bb026a20640ed83fb028e34220c1c1250b9a0f540108d330a9e089c9fd8f8f08621064950800d10720dcc010803510e6330c0c1818926cd10660928d33086220e411383d50a9e3e3c010887326b64bb400685d1042617349fd82270b76008466184d709e6106425344318fee049204dc09b1b9a394422a8e5e87e34ebc71d84511f9904961ea81250b963b1c2f685e3266a172c9ad85ed0ba219045d186b90b760fc410985bb001a129c053852112050fce1be909487e313d44a04183830620d2092c3d5024a0fcc9e385e6824b0fcc09293c707a9049662383f3060a0fc431286490f4a1bdc2da85bb13fe29fc0ed812504ee206492b916c87e716d42dd894487e316d409a43d5912a00345d1935b04260f5421883f117d630e45b48b1514a20fcc17b853925e50fc62dd83f08863003423e843123be16ec3d2908f07e514e6131870f0e324162263d1691641129e5169169143511f65979169170110c650791691445106650f83c887ab1fdc1ea43f396d2428c58a43f189ea29821ead3df11290e7e27a8c6482ab0ebc0998fbe829709dc3594135801a289c2dd8b6e824b03142dd85b503b604945098a7f13fe0e4413b91a723bd04960068a210b6a289a03dc15502b60f52006c021001a052c03d85cb27f6049431d8619026a089c11488731986236430a833d8ada4702165c63b067e13f4165413580f6003431d814b024a172c8da927502690c9630c856d086104d6040856d0aad04960a5800d0c7601ec010847d08161014201812511b2172c84185ed07e6154c9458255026a0d14337890280af183c29687b70261014e0298057033d077e0ef819e84ff153c94c83e7261d052e006807b0b9617b42f280211746131c0a584a704fe17d44519403026d09fe30c863b0ada008444186150b9617b42f28ba307e2042413f833d275624a20a5c4c7001a01ec2e585ed0bca00845d1863b0c323bdc3089379094e052c1d585f5065211d20a5cef70aa6) (ReplayFast.packedGroup 6 0x44492a91c1058a102c02fcbb12105005600d805f002a05540fbc967164613d458a802d164905561038c6d008e00b44dd4047873e30c200ac05f008e259c00d80151375011e02f8155164e0554023805f005a189400d86470f4a1dcc0fb436f952e052c58141f7992a2c520aac641008e18940ee801b0c8e1e94847847f0222517c109801500be1ebc39b86f703ee055401681e306ea06640cf9205094d07de23f811106f604342e692e903022f1a023c04700be31b2023c05f00362c9400ac62526ee519402386470f4a1e248e1854b0f461c6484782f708fe085463f91dd002a12fc260915e814b047401680a4824f0e2c093831c80bf189400d86470f4a423c02f81f7278e143c1b7926a83ef189400d86470f4a423c0fb8adf14e64a9c59c41f78c4a152c127902e82ab055454d814b160d055631286470f461c643d2908f28be05540a58381086227fa0aaca91254e28da02fc62503ba006c32387af0e6e017c27981f702a90dbe088842283ef15140e5924b0fc1055600d86e10839017e320834f0c36006c1b784fd278e21ec0fb805f02a907de31286470f4a1dcc3d184dd03ee0bf44b0436f8dc2274400d86e10c4a191c3d2908f28ca0dbc4b5450f89fa189400d84a3a42a0fe4423441d93a2081c4b544198c7204d609a861485f71534505416b89fa05ac20e854483bb0bec00d841903ba19041a784a3132d13262838fe08947172c2b48995094613d44cc44a389fa3f820eec4a305f6265a0b5c4fd09ae05bc0b584c903ba04ea251c41905f6128a26ec54b0ac64c7c34044c789fa15140a88eac8947006c31284fd0946044426e83f9242a2672251c6250c8e1e94847847f12c510664cd82fb8036128c20c82fa894f0d3c9a544198c4a00b430c93c70b9647c45858bf927960dec5d48ab71a1a085c52042fb8036128c01682fb278e2fe217dc625098e00b417d86450f4a1dcc847841885f702945fc82fb094d02960f1837b033e029448a84fd24fe1372253c4a717f9131e3128111023a3f1c58544a389462fea253cc9517d5128e312801b094e4064251914a894f129c00d86250c8a04748dc87a50dee130c0b88181175a0bf41ae827727362aea261c4c527861dfa253c01b0c4a19143d28773094e2fbc64a8c12894f3d4c251d32f07f21dcc93e84d9182511f65bc8af72866288a103c6250c8e1e94847847f28be1e8c38c82f723ba010c32387a50f12152c8e19215042a1e6c07a83e322ba0112012d0a30036009421892a7040d00965018025147111de10d90a288631894851931304b64d3a08cc12102322ec2211c47f12d9106620c8a47157a4a9c5884419a4c2101e4fa86e704322a4a1fdc2770ba64e22104d0b704110fce582814b1531005602391c30a96189417b847f042a31fc8ee83e301ea130c00a43df8a9a1754211858a879315342eb887887332e14a1b8aa4872f1e9484787a3250e4bfa1b7d16907f2157c67b4361868e2e2a1a9c4fd20cd0cc62d8855c83d707ac287432f81be22f204fc0cd013d008e0ff802283a303740e841358c1a04d2162c03116c10ade1b083de855f0cc466542a181f219fa12fc061218909361bc88d4846b06bc3b2422f81b60ada105c1a90d41008e00e8022832b13140ca41d183520742104c02517bd081e1c08ab483ef192c3d2908f0ee6152c67d927c83e30c0c24380c70fea0cba09ac613026a46f20ebc3f924f9075661c84f518d506fe27c9066830702ec0eb412f89f2211c38881db07fe121a062c031090d01ee08891c0804f188c3128b848037006c013861b237e01ea013c01b00f61734062812f018a006c03d85cd004e060c9ae8a4f03e214cc740418380f6006c2e680c5025e01ec013801b0b9a11dc2f6859d280104ce2029358804f01ec3fb801b0b9a0314a0a88390af6186c0068641069e009c1bd8209049a04cc1d7919d0305009e03d87f70c8200341a7801b0b9a0314a0a88390af6093409983af004e060c154909483073ef42e6828b22c23e9c103822f01be3d9c0fa82c50305009e006807b0fee20e412683af003617340629415026619041a78f47037e45841578e9f1f7a034c1508f9d004e178c52781a10af607547b3825f0416122c24f8fbb258e3ee20eac00d00f61fdc41c824d075e006c2e680c5282a04cc320834f037e45841578e9f1f7a009c2f182530066121c2458fba837f01ec36e801a804f003403d87f7107209341d7801b0b9a0314a0a81330c820d3c7a381d5001a01ec3fb8839049a0ebc320834f00361734062941502663ef47e184a30be60bbc2bd8021037e009c85988971ece3a7c0d082d304be07dc04480d3046907567e18f470b9a505400e81d504a61bd47dd424d80f609341b9801b0c36467410442b98c2618349488cfc83ab0074203828904a63edc7ce8f670ac2170412f8a7e8307098c82741378a02135c28089171985006e0c1801b018a00b409b418380f61fdc00d80c50042060c5f88a9d26b609340ea88968307006c01082090bc6060c2798c531141060e03d824d05ae08242e888390fee0ae409983c903061a1c1b742b980f6006c2e6824d00264f2a126c7e100f5081e103825303fe0ae2104d2ed00f5009e2f9802100f6225c41c857b0fee0a2c006820704a6082401981f5004e121c09983af1f7a3eec7e18f9d094609320ead10103a9)) (q (ReplayFast.packedGroup 6 0x131e30c8e71094f26e4253816b0149129e12893d289470de41a3913a8233183c08c84da84a309448f983c323e109469ad80a5068e420c9f6825083b7076c416884707d207c223ec6410d71119628e92110a3110ce304908285fb189432387a50dee2a6417e8b04814b10cc8f88379014910ce23289790b96005430c843308fa4d6c2329353003624fc253895288fb259c232c015103e11f4232801b12d62554251862512f9128e323909109451306953909119d9129e86592a689474a9c4be447d88ca250a233caab0b0d1196061801488bf085ca2f445ba7b217b222cc55304aa3e4a09cc63b0271026e04d847509990c9619291c0821b280450189fb021a27da218cbb102050eae1d580c882730eac09c8344884721dc8ce866c852f0a5c37e934c883b344493042fd85fa50fa20cc4c500ae10621f9c421121d0fc6063818a87db3d3c4944389871230da049c65b199e15dc0498bb0818b031448243df8cd2240a135c03b04d50f5688490870a310f264ed920313b90e062a4858c852312b4379404b87020a4402543bfa43617b21d4cabf20a10e7e2a4858b124615921ccc57f0afa3de21c0cbdd18360e045ca4397803e00cc04b8102853318ac3328a170f7906c64918912813b027414c83971ff6111c7fb409d836202747fc84491fe90e5e229844120090e2e7268fef08963fb21c4c3fd18f50e0e9b58518844b0e0c112846508b2117c72a4383844a0e0c22d84531cdd0e0e72d84611ff50896112838308aa115c73943839cda1174808436f940a16e457543598b96154c2bb42cd859a383a19fc33f0afe16047ea433f9ed615f47bb42fb89263a8a166cf6b08963dba112cffd1ff2118c72b42098b32486a096c12d24c1026e04d8382840f183c30583d483fb0fc471f8fdd08963f4a0fbd17524364bd2090c40b024247020eec9a5132a26647ef899e82d70cfc31d87510a5a04c438184b3090e1c2c018818a829718ec098411f898a130c1f4851c822f48243698c2a821b188c9804025899a2c8200ac015004a260c052c0a5004a00549e38b7c814b00545c88025804a029400a8978804b0094086864103c600b4a0186b8814b043401293c70c8213f44238231059a006c32387a5211e49ac20181f1098a045c92a811f006a4ccc31f811126b605ac109831103b90096012801516f2009400a810d278e25fa012c10d002a006c05280250f4a1dcc93e83f908fa13f442340a588fa13f405284a30c4625ea086c015003604345bb897d09b204748dc84c302e2060480b8b830c4619143d286f712fa2ddc57d8b5328821b84553410d802a006c5bb897d023a2e0c311882d238213cc1fc946517190096323862307322be200ac015040e07f429f86250036191c3d2908f0f5e1cdc3d187190dee0bdc6e4811103ee04343208025029626fa012c5cb0c324f2c01241fd83fa2682103c207002a043429f86250036191c3d2908f0f5e1cdc3d187190dee009456092a71495081e00a810d041107de0fb810d002a14fc103822513ba006ca1b895a844b089417b801b0c4a372408881e31ef90896312801b0c8e1e9484786f70f461c643d787370049081e00a810d0a7e07dc1038209860a2752103c01b28be189432387af0e6e1e9437b908f04122b820fbc015183e00540868ac1003650dc29f410d802a04344df81f70c4a006c32387a5211e005429f935108fd07de086801513a90436103801503ee189400d86470f4a423c5dc810d278e189400d86470f4a1bdc0b88359002a06045e44207802a1b8463841f7802a07dc0fed3c7180107de00a8c1682ab15342e9937e81af00b435c4043962a13d459140158086035c00a815503ee07769e381dd12d213d44b241dd880a131c1d44155964a4c9c58c84d912d503ee5d984f51785010e00d81dd002a035c07d815528be084c27993ed28be084c9ad85cb0c4a191c3d2908f08fe010c3d1871905ee47743d787370c82420c2fa85ed0af234d412a854707da0b5c428928b07160e241a78681077e3f4c7ec8fdd1eea03d406e83e5093e023c0fe86a682ab189432387a5211e11fc08889b9028f13cc41640fb83ba035c2798015273647b42e586192796006ca2f821326b6189432387a5211e11fc08886f701f62b4442d8bc481f7172c30c93cb05ee13cc00d91d323de12f48e8814709ea322a06bc0d701f6259c00d80fb02aa035c00a945f04264d6c320834f0992189432387ab0f0226f449f822505f503ee06b801503ba03ec30c85cb23e24f2c1bd836e81f7035c00a81dd003618642ad85cb23e24f2c1bd86250c8e1e94847820701f64a9c5194225936e26f421089a682ab055406b89b8840f03ec557415582aa035c5924155802a035c0ee801b0ab647c41ba80fb1789035e06b84fd003619040aa416b89fa05561a78fe081af035c4b580d7002a07748f886e106ea0fca06bc0150c4a006c32387a5211e190423f811101ae052e1d4834f02d5035e0a5862503ba006c323801528be084c099935b1356274c2a6839707f2271431286470f561e041e4854d28be1e94847847f00860bdc3d187190e8e049c21083df0b1e119c12080d70f92097a0a5c155002903eea2f86250c8e1e94847847f00860bdc3d187190dee052c1c083590d6610c418e80f703f2089407d811282ab006ca2f82130c4a191c3d2908f08fe) (ReplayFast.packedGroup 6 0x30e0618251127d09a617b82f9143909460df81e100be09442fc8625151e21fc9c08af884a30784128821b037e078402f80c30666133420683fd1ea109460f0853f18f2253a0f0c05f13a206fc0b581bf03c218e42f0813083c3017c0df81e104a225144dd82e305f209a414189c684d32b6c57392e709fa09a426691750db50b8e5598b5517a20bdc141d39304d21332128c05f12d907861ce86e303c2161c2d3846683c30e741b881ef07ad06fe00d825100be07840df8ca1286629ea0dfc28305c606fc0f4837705da31a47768e75094643b41da91cf28a50a0e17181bf03d231a47768e7506ca0a0a171c1bf103e07844e1428386ee473c83341e1837e0b8c17685cd03c20a0a171c1bf04a20b8c40f830e85c70b8c02f89d085c70b8c0df430fa86624fa171c2ed0b9a07bc141ce7506fe43d4815425184a22d041418251278e2cba141c97504a3006c0df825121f21eac1bb85cd05da14fc87a828284a3017c59c805f04a24f1c4b6425180be2c9a0dfc2e3061e06fc128800d286e50cc5034251837e2d040df82e3061e09441a981bf12e90946597800d286e2b620dfc30f05c60e6c0df8251001a2b544fe835b04a2003456a90f90f4a1dcc660821b24c2348455a435b84a20ac6158894284a3003412881e9001a2b5487c87a50ee650cc2d289f7192a280a128cad506b624da0dfc39b05c60c3c0df825107922842128c30f05c60e6c12881e9001a43e43d28773081216942008a0c881306fc1e4c00d07910946171830f073606fc00690f90f4a1dcc49c925112120fe44048964837f2a6400690f90f4a1dcc12881bf08022a52128c25113dd100664a853e87370b8c006830f00be100456a89f9001a2b541cd4401952e003420483c9a1f21e943b994390a7d0d661ac893e86b72b54128430f861e017c1718aed16922a0c10b800d068e3d32187c2e3001a017c87c87a5211e0c3c21883c908020d6c26e845914e5137602f835308010d6e21883c90802003459c88650c3643e43d286f7098a51640c18b07177a07a41bc888911a614fc162837f064609dc08b835b02e220a2200c00d21f21e94847840114c90f26218863d001a43e43d2908f128a25b49d883c9132110c654d895715be18f400690f90f4a1bdc84781e906f221141e48ab30e6204440c18199177a05c432a8888879320dc8fc430f85c6017c18783c900be10c400690f90f4a423c1a98a73167211669d88d2117a90f2602f82e3061e003487c87a3204a1e943c4908f128a25b499093b105ea26441b883c88863003487c87a5211e017c53289bb080351645e393b1164d0c3e569830f15be06fc4ab430f801a2b9c5648ae921f21eac3c0861f1fbe2b6a171c01b0802017c22c843105c60c3c4fe443180be100422c843115ca50dc57f847d98f214fa218c05f080210c423e845921f21e943b9925107f22b544848b19265e25aa23ec05f0802116412785f715311166539845921f21e94847824f1672428c5c644318802017c21882e321f229943d289f911a22842218c05f02ce1006200805f018629ac204ca6513f22b545074401880211f421884fd20ce137420488d112e910263d2840889bb13f4833895e88fb100402f845996922e7422f8aec8863100402f8c7d15b250dc59744098c8e50dc57f44018186017c87c87a50ee610042048ad50666242458a4409a1f21e948478b79254e2c9a200cad3073750cc54b4359a866259a187cad514210b8e5038a83286e286a07dc2e301f61042158d43312d50946a19894e82fb0784354416798da50cc59241218436349a08dd30d164102d630c9255098a211c436804c814b49542628c2a80bf4d6c02ed359014a02d431d805d0812017c84193ed0c1e184430c82c527fe10c205ac0b500ba102402f908327da18443048619058a0c3c21840938806102c92a88d9058a2ec4040405d80be4e6c02e805f014a059c31d91f1058a49540908bb10126020420188d880bb059c05285cb0c76017c30c82c5126619741288093199e006408d817d0326032403f805c84a3190405a805f0a1a4d2418282850b96006c841939f1eb63e9402a804f1d6611641588e7282cf11f402f40b580be02d4052863b02734974296839a81f7046c0b340b580be19042e586b921064d6420084090aa617b4a0084b902fe411a02fc0fb24aa172c02f83590aee1544287405f84a203ec052805f016a495426e813903b603ea26ec37d23e104e62058403099e18ec30c88d90c2a154c5d88255027224cc44b91f2898f186430a83d309ad02d631d861905fe02d4262914301024ccc21885510816143a099cc8d1895017e07d813309e61fac0ed88470816017a099c13313b203ec26384dd080607c493544c781f6131c26ec5cb0aee183c4d144c781f6102c92a805f894e017a0eec4fd03b504ce128801b169a19143d5878101f604cc0ee92552106154c2a884c709ba143e66191c089bb19143d286f708162ec44b583f7094e05c45ec898e898f15442a9860f24aa1682253c189023d07765a681dd134103ee05280fb02f305ac4dc40fb93722d3425385cf04a2006c30c81790c8e1e8c3d790250e6e21ec27986190cba137428784c701f6222c670450f97f222a467044dd91e633840ea44c7a126336c9e44179894e131c1b98251132e270c4c6817910d6132629081cb0a81))) (q (q (ReplayFast.packedGroup 6 0x4a9c16e90fa809b2c5c11d8bed06ae08a45b58e970ba20e8431d804d187e31042a68a5309821e7c2b78ac525122ed2260c23b17da08a41a38b6a8453294c2638c4304522b1402684c1187d131e1ab823b21322fb2259c213004d08a611d8bed04520cd461e44a987221f121abc9a904762fb43fb8229187a08ec5f686b91dca2dac17b85cb188a18640268c3f158a31049e5854d0ba62ed413b839106ad08ee1148c3d04762b146168069135108ee620823b176a294c1cfc2dd095108ee1148533187908a6114821b14a508a61148bb5009a30fc2a490ef0e2a1ddc52985ad0ac908a61a8804d0ab6133462286c1187e152462085d314a6086c2d68565083a04b41cf87710ef209d447b877b0dde1cf43a281550b1a435c34b8b6b047e08ec8fc910717da0b7414e8cab04e50136114804d099a311461e84dd0ba231042638c430c3e006c20485312056191c109837f0f4a1e249c4827518d22fb41c38bb505fe0cb2114c04d099a311461e84dd0ba22b1458b821f04522dac83c8bed0506425c621422994a62c5c28d804d89ba178458b854f188a155c56285cf1eca089c2b88213045214e431e804d0966310a026c5390c7a1864462800d25e22ed402682ff2331155e29c828b06b514e65b58ec726b6084c29c8227162e094c13f86351886155600d945e8a732dac26e85e1188a18ac62085d1158a14cc5da86f107221c92299c6190b964f2c4d444dd89ba294a298cc410ab6152c266850f1889137626e8b172632146e61e8c410a96086c2668c450a1e422c621450f80363d5226ed319187a102462184c78c6a12ce96b8c3a8953085c9f4915527611206281915a88cf4fe458442659c663d9c1328fc088b3172c2f6928b09664cd477b443594322a345268f85147510c606a807c85d7172c8d2848726be12cc33b42b185621b9c58882171579051e5699311164d04e600d84090c7a047437081470846156c175824f0f2e04e455042eb8a7e50cc17544238bee1f8a204c28300290c3e1878c2e80a7102490c837523e21e440f18052883310d42f64409860a4862203c21f230d07560ea8c8688031aec39d84e909521f6432643d7807a01dca2b80d51e310a5e16e829687a7118c2248e4487a345d490d86708793432c18843b59ed612a47b943a3801a40aa171c52105c5046620281190ae10e762e585c3145e4fec1e9439b880a2c921adc63d1d8e4d6c13f805b20c90d6626288471a6e100c46c84c68657206c8508570861f086c10c8a9485fb13345fb42eb8a7e087c50142e391da199a167c4c507050ac62ad840682cf059c53142a1843614fa019c03321510a4639889010fd90a0e2ad82798fee0772133c55b03b90946a1b8aae83bb08b401341d79fda16247bf41798a924bfa0b5c92719b21dc209ac01b026a01ec10985f6826b04d44ba896712d6186c03d821321d210644b741358c3e01ec109801b21f240bc3d2854b0ee6423c29f89830ad6499c1fc8111238226fa03dc07b00be274403d805f02f2094400689bb02d627744f090f9026a1e8c81282671376131430d87f31dd6276c43692c90b4105e6013805f00f6267209ac7a3204a1e9437b896d13222f64849817111bd01ee03d825102f20ac431d813480f701ec12881790ea226e20bcc25100f60bfc1ac817903ae08f400682e3001a27ac4f190f90c7a1e9448e808083af0944006943707f20ff46948955101225420bcc00d12ea25ac87c84c50f4a1dcc0bc823d0ac625bc2a3863d010105e61fc83fd1cf2259203dc251001a0a8403d863b02f20a0c0b589d503b613cc32587d10f4a04443b981d682f301ec0bc825080f70a84128800d004e09e414894370bee08540ee807b059e0b8e4e79214859f00344f587f90c3e47141c38ceb13964b5481593130352148c16788e483bb07744c74291804e09441508279001a26944d089890c3e01ec90a4279801a265ca199437137e270c4c687e70fd2187c8e2838719d609e496a902b262606a414842a192ce07744b541358c3604d2141c61b131e04d62628057026901ee1fc83fd0506276403d91328507131442391c11cf213cc088883f135109460138014849b0bfc04041d783ae47020f2c5ad11fd077e1e8864e837f018c15041b5a3aa4d220bed33b03bd049616a81b4821b037419540fb8bca0932061c30119a1009e0df801b01861a0c0df801b0186009c2e682ed09020bac0be83a312b24722013c251037e006c06180fb004e178492f85e50ba2006c0c1824d0cde0c14092943314c650dc410810c824b0d6c6968b24804f06fc07d805f0036030c128925f0bca006c0c18959049a0dfc01340fb837e017c00d80c304a20a0c1bf830524be0de4092863912662cf40f2802705c650cc531861b098a208407d8eae85c70c1417e853e804f0c141bc802714e62ce4171817120f6059a092c1bf00be006c0618251024a0c3c12785f6861f0a0c182925f06f2006c29f830f0a6a2cf417ecafb164a0bf40b8907a861f006c187817106b714fc17e8afa824b06fc092805f0036030c128828306fe0c1492f8b3905c605c41878535167a0de483d8c6c861f43dc33842e38c8e1e9442e8bd48507497c0be86730c020de40c1842284a306fc00d87c30185078610d945e81871fdc0f082b1037e030c1d08cf48187030c0f08251018625aa128d4331285) (ReplayFast.packedGroup 6 0x33fc7af820d01ee023c0458f6d1e02042c34e40f7800601c403c8f151d623dac1ee80e51ec601840418ed9034a3dbc24f80cb01fa438c67f8f5f01ee0adc7b340fd80e200ea07bc07100f23c547588f6b07ba03947b18f6f093e0184117868d0075020e038806100f23c5400184b31ede032c05d82af020e04ec7b3830101063af40b780391d6201dc7b5868d093e0f74072869d1ec63db4047822e8107000c05d810702760c041578f6700f23c547b78143251e3dc47b6808f093a069c7b78dc5090a1b547b1808301ca3a4a03cc0791ed202f405d888d1d263dbc24592111ed902ce00180b705160a4c1478f2f1ebe080c02d88cd050d01e605e80bb111a15ba01dce0f096632ac2188e9301ca1e62001c26b1ed209847b880b31c1e03dc74980e31e2a3dbc0728f6300c201e425980cb017602dc6b382e91ed6127c1f78f7705920cbc00588590e9e3b640018039007608bc3528e2f1d7a3cbc7b381a301fa0ce478087b30a222c721f7cf6f05d23dac24f80f71d2609847b880b31c1e038c78a80e51ec601e425980bd07de10ec00184851ece19bc2a286c2890b0184117848487df3dbc1748f6b093e09847b880b31c1e1a5c3ab87b885d309ac7b480b31c1e03dc74980e31e2a3dbc0728f6300f212cc1f391770af63dd43cc8cbf0d2a1a5c34287690eae0ba42de85bf065e3d9c00682831eee19bc2f5426b84c202cc07b8e931ede0fe413584891eda11ec82140f787de01e2059cf6f01c23a4c27180f701663daa07bc0e11d26039c78a82611ee201e47b7848b1eda144c78081a30b1a23d40ba8ebd01ee15f22c6c6cf0b0f1d5c058458189ca15f609f8ed88adf094c74944e389263da2130c07904c23a4c1f7cf6f09163db424992111ed10f767498e0f1ede020c36a83438d36122c78085131ed9098625980e101ca383c7b183431ede09847b5849f0966032c8c542a586fe0ee411783d9114909ae0708e0f1ed603947b18f6f093e12cc7ba857d2359098603c84b31ede3ac47b48f7504c23a4c07080e51c1e1e647b191ad0d2a12243b48f6d0e8615ec00d85be84c301e47588f6904a7124c7b7420b84163db203ccf6f00f23a4c2bb820b9ede02f424993351ed1043609e8ed8810712cc8718caa80f301e47b58f7301063dcc7b6808f01c63c540728f6300ce3dbc259820b021a3d7a105c0e501c23dbc1058253054a4152129ce0f1c5a09ac797420b8d2e1d5c10540839ede128425980cb010612ea105c4b31ede128406584ba8107038c78a80e11c1e3dbc25980cb0ea61cfc10580e51ec603847078f6f017a359c16382c91ece3ddc243928b07ba0e5c3c6866b223901e67b9807901063db41f782531d26039413042539ee601e40418f6d07de094c70780e904c33d8c16488b71eed094e7b784a10966032c8c584b31955020e7b784a10966020c3a990e304c23d8c07280e904a63a4a130c4b31ede138c74984891ed209840598e0e84c3098462a44e3896603847078343997e3dd2041c4b31ede122c74980e504ba3d8a03ccf6f1ee6128403c8e9301c203940718f630106383c78a8f6f0966032c105c0610ea61d3c871820b000601da041c4b304ba3dba03ccf6f1ee6128406580bd011201e476c806303661abc3b684931ed2149427191b31ee101e67b78f73094212cc06580bd016e020c78a80e70686383c7b180370ade01e42bec6970eae09722b7ce0f04c23d8a041c0891ede3dcc2b7820b010615de2458f6c810701847078083208515be2598f6f01961a34249848b1ed23db4821846b25c2383a259cf6f017a10f42598f7108a6111c7b491651ed512ce25980bd0ade46cc7b445758cf650422b7cf6f08ae383c2b4c0e10abf124c749455d89123db2259cf6f059a3dac21f8f6901c212cc7494539829a3b62259cf6f017a122c99a8f6c84a732ac707420f841e094a242c74f0f710a5e68a865c82cf3f1474840fb82ce03ec5fd8a63051626e41828c71178a0e7c592427586ea0bfc0c0806f06da0dfc13a829681f703ec4dc93cf050631b207dc0fb1649060e9348e9081f726e49e78c6d13720de407d916318e503ee4dc81670516195c242802118e63b940c18b7705ee20ec5e284b306fe0e4463a80fb20e512ce6388167043e09dc8b543c7a7d20f1c37f448582ce087c14589b9060a31c46698bc484470034a1b416782ce2b444dc91e518e6088c006855f0f4a423c2428bc5164a12cc877448593725164111c28316ee31b402f82130aaa2c920b3c9b9090a14e4639855d02ce20ac0378c7506fe4b5429091e104463bca0b3cbc5090a14e42af81670f49157e63986470c46318a0b3d08f18e62c94877821300be059a2aec485002a31ca2abd433146914e600d8c728a6718dc98b448595a247944dc447388e6402a161c9e505863292171c4f3102d0b0e5a582c306fe14e45f28533184e0da403786131742408c1c68cb885870b0c29c8be506ea47c465684850aae32e41718c810ec21ef2171c53917ca320417188568aaf14e45f28cf1190114e61618af1169614cc6138a85073e32d2161cc810c3646fc4f2410d85860432299c9e5194a0d4c6404531870e0a5a28dc08d23090e4e44380910725145657e84dd1552145454f44dd95022aa457544c78426017a260c62b06364d14840435785ba085c979423b8a9e18d4852930e8453)) (q (ReplayFast.packedGroup 6 0x13c01d8f6d008a3dac2528067011e00fc749805500f23b6407781a502521a9403481c303923c047b3838f02e501e67b9804f007e3a4c02a8091004201340228f6b00763db425283e5006e3af40288e0f0072035403b868d0e76109c31690e300ce13cc04780031ace071c03481a3016e069c7808f67020a481444383391eee1ecc2c1803503ea19e407980f50bfe13ba034c09100763db42528067011e000c35280b301923d8c25c8f770a3648a47af4051809e008400180be8043013c21e803b1eda01147b583e5094a019c04780371d7a000c2378f6f1c1e3dd406e803900ee008403e868d0d961cec35d8427067e221c7b381a7045e0acc7af87b10386071c7808ed901e205cc98e87230251013e7b48049807601e2022c03b1eda3ac40288f688077013c01d8f151ede037402484b100890126034803b006e012470782bb27fa144c3f240499ede01247b494570d261b5c034803b1e2a037404b800301060322034c03b1e2a3dbc06e80459ee606a40e780491ed2011436a90e328ae383c03484131ed501a60248f690daa438ca2b8e0f0e7e3dcc05c83e0807701247b48045012e000c7b780691c1e018406c94570d1a1b1c04f803b1ed612bc7ba81491db203243ee827d034206ec7b98f0122363d9c2508363071e05da01dc0450076011404f80491ed201a470794570d1a1aec001864d0fba3dca04fc0371d7a03bc01d406982be0112024c049009f00fc749404987d2011402a8049009e140420a404f8006467c113869d266a015400190b3096205fa024c055000642cc8cf83e9081e01a43304045806e00fc74980cd0092013c0228f6908d6027a027c0af1ee63dc47b584e1076a00dc75e804f1e0203c411a40cd815e03347b940afa4223da4022c0371d7a013c78080f11ee2011435886c701a63c540ba80af0356238476c81451c1d034e01b8ebd009e3c0407880450d6a038a027c1071ede00fc7498f7101a6063c78a81a901ba073c36c8757009e1e72069c03f1d260aec06640cf80060842066cf71006e3af4707803904923dba04fc3e90e91013e223867d1ed500fe7b784e31ede15dc06983e701ee3dc47b780371d7a00fc04f8f7309422164707804f08d61d2204fc0d30cfa3dbc04f8f15019a383c2359042813f034c33e8003019e025c6558513013e3c02069c0f71ee23dbc06980371d7a00fc7b5848b1eda0fa40868f1526be3dbc7b5849f1ee2111c7b988590976383c3a78401028a3b62086c48b1eda034c05887550dae073c34d81a91e02041e2898f7281ef3dbc27180f7000611bc05f40f79ede034c70784931ed203dc655869709161d5c7b68107225a3daa083c469208503de7b782cd0cfa15da04fc0371d7a03c4346868f0d8e43640ba8003035e06b47b98f670962230c451809e81c700dc75e80f103461b2c0ba40e19db203bc32640b989c213a429c8f708107071c0de8ed91cc63c5203cc55d1edd01462448f6e806f3dbc0418f6b006e383c03c8f71088e01440708e92806f3dac03c8f71088e127c01b8581009a13dc3af87391eea1cec3a9825d11ee10a47b18f6d067e165c0a891e281073dbc0288e930916041a028c00300a2460a03cc0831ede01e47b484d300f23da402880031e162d9407b8e928107141c01b4079810601466b380791d26000c02880b8819f08447074079806e094c7b480791c1e033c78a8f6f021a03360668cab01c61a4c4178f72813f3d7c04f8f62821b15142a08eb10599033e03c818d1e0204347078f6f019e3dd2095c1ab0d761b1c35290c324260e3c1898351075a3d9a067c1ab08c632ac34686c7277d01e603c8f6f006e094c7b480cf02b23dc40e5854302163dac223849f0afa069473184e500221b42085c46b22e1033e06781e31e29041e9638f6c8203302c2d68c0881fb1b4416d81d280231cec35d8425002204aa071ccab0d261b5c1a14037806e03ea059c003001e0b1c7bb88871ecd01f670790e300f9020e001808280fb32ac03e8e930f3245fc3ea40379ede02cc7b8803701c6000c22984611ed2383c02c808481c704744d540e199561a4c36b80e109c213947b98ed9027a0d0c78a40e199561a4c3ac84f6806f047421e80b31ee23dbc00180371ed611c423c849f1e1604fc7498ed901a64bdc39c8e06806f02cc423811d1eea02cc7b7800309a23c2c2358e93006e1d0c2bb40379c1e00dc01081371ee2000c6b3842f10da03841248f7281c30ea40de80c88167134c7b48f6f00060474041d1830abd01e60a88f1480830edc70780d90116359c02083c5079e3d9c7b182c70f320e92020c05500061ea4797919f24020a9c7b18e2d051a3d7a01dc1491db1000e0018e930856082a001cf6f00823dcc25080030966032c07080e501c6383c7b18f1500c200ec1578f6707b20ee416381d10da20a9435691a9115d00ee0718f1501c2032c76c8e630daa438c01d404180823da47b7856900823da400180791e2a02dc25980cb1c1e1a441eb40418106383c0708e931ede02cc07b804081673dbc03c8f15000602dc0418e0f01c23a4c0748f631daa02cc07bc48b07d23db205bc1a7034a3d9c1578ed88083038474980030c1a184c05b8d67008200fc7978ebd02022e92041c07900e2020c0b680791e2a020c76c81a500e201840018f6f01963ac47b5849f07ba03947b180fd21c6) (ReplayFast.packedGroup 6 0x24b423483e7016d030e8ad80b98a0603ea05bc23b1c6102c610990a3160901a65db85b316a618bc12092fd043621f45ed807d0e361df418d838106fe4e14034407da11e11da034cb5306fe012c034834d0f3d01a65828ab10d9a11da02dd40300b601f40a5405b80d2016c03ec06924ba17940f6405b8376016c29681310c16145c0c383ac80d3497429686750cee182c2f28517237a07640c380c480b707bca01405783ca248c960403180d244f403e85cb0166145c29685cb016601f402b861900b600c400f93fb19924e7c43d909e80b7172c059807d0a2e14ac034940126b63b1c02d93ad081d01f62e591a500f9015e30c85cb0cba4e6c1bc80b100ae02dc1ad93d2816f02e405b8057016218642e5865d06f24e6c2f691f30186481c9ec40b98b9601a489e80b2816f01a42e5925527fe44f48f44057816201a42e585410a8a14aca00805726b63b1c9ff90a51d62182c94c4057a736172c03485410a564f8c2c885450c324f2c058865d06f20ebc02b85f528020ca49ad8ec7041e084c7589299040e18d428e834f024605c41328434816713148f440b180d2500a02bc0692806015c32080d680fb01a49af854080af18642e5865d00be01f42b883f700ae02c403480b3250646d494f8540816718642e5865d00fa15c41fb8057016215443078ec7092e145c29594008163172c2b885530c1218443078ec70c320ddc43d8255002a46ac1ea834480fb017c2b6805b00fa18642e58069227a415c9ab91e9238e1194434887b045501f626289a30462017c98d84c524aa18642e5865d023e02c4295807d06e20d7c0c48015022e500203ec0b10a5614bc92a86190b9619742fa82a900f902c60348540815f090c2f7409f89d215d204bc5cb0c124db2041d3dd0ae501f643b837c80f309dc298406980d2172c30c85f500f2107c83540798b9601e42fa853b0c32164a03cc0690b96186429e88f10bea17b41e7919d0552210a03bc8f10a7901a62e580690a1224aa035c627255901a603481e30a7a13f402f89c080d301a49ad85cb263214a447840698a5a078c02f84330cea465c40081ec805f00bc0f34061867e244202aca8f141227c410f8a2680a32a845418aed042e2d22027c5151aa9012632c860706d9011619b859a80070de415e93a30502000a020c38b07a63f9c2288e48807f006c90a403b939a10844d94039870e0e8a01bca79183232a45718bdb073e2cfa010ca05151228ec28a93d514310016a118fc08003008478a80491ed200047b7803b1eda122c7498055007e383c21e80371d7a00e406c80770d1e42c45958f0101e2044a000cf6f00763db492c80371d7a00fc707803900020f9c0028f6f0936010442c8f70808300041f38005260642840108f150292000425a8f73007e383c7b780d91eee126c01b8ebd007200ec7b6808f1db206cc0208f6305921e6412f40419eee000425a8f73007e383c06c857b00c2008478a803b1eda023c02081251ecd010606383cb25020ec497c92b2807f0004067804e800300047b780211e2a00ec7b684891ed2122c59a8e928003008478a80010292010401f8e931ede015403c8f688083010470780211e2a01140f18f6b1ee2113c0108f15000206e40288001021200dc75e803900423c5401d8f6d1ed60f94033808f007e3a4c048818f1e023dbc07880d900f201dc7b4868d07d619e40fa803480a33dc40108f15036a40dc01f8383031e3a4a022c4790083008478a81450001000e1b2828880033b647b780371d7a03bc01d8f6d1ed60f9403380211e2a023c001848b09123a4c7b48055233e2cac78081ab0082036406f8e0f1ec6057c15182ab1ee23d7c79784e5000207e415a4041835600dc75e80ef00824f3435e4041835600dc75e80ef00763db47b584a500ce008478a808f27a219342728f731ee206f40af8e0f059a00e403b804102561a32010c0371d7a00840d48f6f01ba073c36a86bf008a3dac02880e0808b00fc74980491ed2000c785805501560dec02283e710de1042028cf6f1ed601a4166844700a101a601d8f6d07ca438c39f8f6f01ba00dc75e806b00d2448c707407980761572022cf6f00763db492c80791ed610f401081a9006e3af423580451c1d01e621e80211ede06a401d8f6d07ca01247b480791ee2138403588990e8101e621e80211ede03740d4846f00fa4462034c0b9004101460a68f70808b00e421d90e51b85008601d8f6d004212747b7402180423dcc02280791eee01447b381a71ee600ec7b6808f006e3af400180691c1e00e406a843b012e1a4c16886d701061ec2034c0791eee01447b380211ee6072c01b800300d202bc04f82d10f62071c0b440af9ee600ec7b680671ed63dbc0859258813f01447b381a700763db404786a50da237147b7409780c2025a03cc0211ee601e4022c0451edd01e60288f6705aa069c01d8f6d011e00dc75e80791c1e018401c80d5012f42ac21d407980923da40288f6705aa3dcc0858f6b00ce3dbc0d3803b1eda023c06e90b880d303747b7405180423dc47b780031ee600fc7498091110e3ddc02280511ed600ec7b683e51eea12ac39f8753016101460018091039212d406440459ee210f422984471ed245c47b540219ee601140108051007e0b342488e9280a300dc75e8f7300a2383c01c80d500ee1a3436386bb21c6)))) (q (q (q (ReplayFast.packedGroup 6 0x3640f48e74817302e451f41279236470c49740d9921a1fbc06c91e5107a022c046830500d240ec10b8822824b0a0c00a8223018d042e08580c682470c2c0634119918e34c208bc5e10be5044e25a8794800f001c8508224821f0ddca33410d890e332205ac8a319c502960138059806208b2023d243059500fe086907100b200fc4d884f5139500fe02c80470a9600fc05b850e807f043402d84f3003619040ea882d108e04441fc8fb1166e00fa023c059021a016c0238031000a13d4648404789e60164023882d0222131400d80a5002a01043d287a3211e1e248128473021e02d408c410f821e001427a8c8e821f017c109831112dd029627990ff0219011e0868031008d0166086805b09e6006c08786230226186c92a882d098a211c0ed811100b20fe41ff840500f6129c58e8609014a045c01f811992da01ec109945f12fe436c020411780f6084c00d853f0bee2772052c9e1026a00fc052823d196d044e0868113006226ea089c10d00b6045a087c10d00b613cc087811318ca045e03d89bf1386084c2a5850e822700c4086410f8c36495441684c5108e076c02c83f907fe101403d84a7006a2c74102861d138e04d401f80a5047a324a086c10f01f613cc00d9255105a211c08883f9022604cc063869f202e3ec4086805f06b2084c30e83c8822703ec42383f9098a20b492a861b07fe10140ed89d500f6129c4e88b1d0c3a00fa087d3e701f50436644800482171cc40344109898a4704330851c820f0bdc9c6838d255e096c2604105a1de01a207bc53f00364982079c2c506f903c631287a70036191a077c54908ee086c2d687fc81c716b416e8219030503860b3934c81bf060408f884681bb4bec20340a58c36029206bc631024d02be49e804b0d8a2952025c93d141a012c1098a5d003602ba025ca5b14ba006c025801500be13340028a5f0a96187c020902f242a1e943d183f9246e186c506830f062a17349e58a30815f17dc002803114a9012e5068a5d004e084c0258a3100364bc452f805b14a9012e52e804b000a186401380af14be3ba400d837104262834a2f8a2120aa4ada057c65f0096001435c893c80970a0c52e4041801a43e2002cc311a3a26b2000c5cf01ae0004763935b125a0f9c11d400180961fdc0638001069e173c1df8041000a2e3c6458c1501f6140c1e0937b04260ebc65382ad1b9d00162e787f7077e01041138257000a03ec06392fd00d2012c3fb8001069e140c1e0937b20d2084c1d7861d21de1c3c38c80af17222e542e9916e815f0c743e282ad14d90106034804b0fee031c000834f00822db452a8c490f8a1c6c84790ef04260f0407d40418fee031c000834f021e012c05781c10082058c05f809c80971fdc0638001069e012c057d37b01f5012e30c887b009500165228b5f17de0fcc6034001844e095c2e78001002a037481c8f430ca2183430490830ae2084c06f80af000a012c196829f0be902be1d792b306e617a48ab80ae800b00047e08005171e29d46538c1504c64bca06fc4690655037695c8b9281b325ac8f2807481a7174c29f40c781f601d4370896a80eb01d459d80c701862cfa03ac57b0a7e2a6450880d9163216cc03a85cb01a601a413b80fb27f6106459884211f422124143407580ea14fa06cc53f01b201d659c807501a601a206cc0c7167e035e0ef80fa80eb2a6413b855b0a9a031c59f8a11049e16b47488605083a1dc458785d10ba61c643bd8b4100ea3a5c57d40cd8b5a3a444918154818f25ac0668b3b018e035c0668b3b0c422a6429f801b060a153432380690f4a1ebc13b87890e6e17142e893cf161e0054949837f23fd035e4b58641019a2cec43080fb01aa031e0638b3881ab172c08c86b8819b033459c8409001a033459c8a991422093c06a89350e422c3c1d382dd00d2092c29f40d5819a284454c8b391682187c23e40cd9746033476340d3860a25aa066c64112d60e6c35c40c7849e43a2058c21f0a960be413b90ef24661c543808787091901d69bf92a50f8901a603a8a3500d2031c5ed80b117aa505c07d40b181622d4c58285b703c1031e0618069946a02c45828bd7018e01a407d40b181f601d444880b1073a2f52058c07501622f6c2ab8b04816f084c03d40b18c6e193a03ac0fb019a02dc5ed84c7016e2f6c06a80cd00ba01d4370898e80eb2c1405b8bdb176e28d406980b101aa2f5c55891b500ea0b5c16e8bad016222445d784a306c2062c16740758b76188432287a5211e2ac499085fd0bf60c443d1875b0f561e043768313111e09bc139823f00e62f3c21084ed0b1613c425681b300e9035605b8bdb176e28d42dd80d30c961e948478b05016e2f6c066854f00be084c058863d06160bd404040b1816e2f6c5db8a350b76034c0668b530c4a19143d2908f0162017a05bc0cd0b964fec84680b700d1034e0698bdb211a034c5ed80cd018a01a2069cbb709ea2f3a066c0cd17b6034c68b80fa81a72edc5ea8b0516a628d4067c3fd0b72086c96d8476819b2c142ab8bd4818f031c00a8bda818f2f6c2d88b53018e117c55840c797b60a0c19a8bd480d32f5c0638bd5146a16b4066937300d1033628180cc80d301a458240cd96a62f5c51a8241250a012c1d782591efd031e5eb8b530b96077c5db832b179e108451a8259121d03168ad85cb1d8e) (ReplayFast.packedGroup 6 0x2e6599807f191e0534161407f95ba02e403f82c281732b744e4861900fa302c538908d170e172c0308c970dca1ccc9e5908f17a64ec4599407d80fa02b651f8509017101f6161807d0506323a03fc07f1665029e0678b8680ff0a2c4e4807f170e04ac01887a5211e017410990ef060a2f4a03fc4c70aa901f60188c8a80ef0e640eb407381f629040188bfd00e6086c585407380e6300c03b8b5b02561e943b9803117fa02b45ff85a9124d01de0398c0300622ff40568bff02422c2a039c0f30b9a22a4039807717d501ce0188bfd148202b40798f0717fe2d6c1208b0b043618bc2d6828b0a92229c053807f00fa301403986eb0e361df4137907526fe0b241ca85d9020503ce0188bfd156e2c2c0598c03015a2ffc5208e910ef21c5c9538f0716b502ce5fe8ab7015a2ffc6958a40815b02cc60180fb00622ff45858c01002a006c09587a50ee602b493040b58f4a04ac20440b3a3b603ea056c21b1481029e2a485b30c5e01f438d877d20ea4a949bf409385ee06da041c03112850186018803581f600468f9801100c2172c01a80b310864fec66185530105004608e80108107420c1b58570802300c401a85cb26ba4fec243808300221cb403091f1098a147405391c103260ca404993f280c3018400885cb27f64d742438031015a275c00d93388107172c018803526ba1cb405a40118b9600442b8833d0af100464168ba300c200d4008805f2106184430c84cf27ea02cc018834f27560e9c01b4011899e0042030c0351451004630c8010806b18242e186390b964fec20c8573010615c431980b30c7600541619255212a03cc01a81ff069e125c1ef806081e7129c07940b38b96348c07f84030166182c30686090ae641546859095098605548da8868816703fc05985cb1a46100c30c925f212a130c499928302aa21a40c288770be902ce20285cb016505562e592df07860baa07fc5cb1a46186426291c1250603fc20d81f082a30dd40c0819d11f50536a198a7082570034095414b845a01ea0a4c2511605051651d8a37024a27ca09fc995136a26bc4bb81071b9e139c37c400380060ad209ec0032171003e001800e8277000c0df413780061a9a099c00305b104c600190f28253000c864412780061aba086c0030e09040e00182e681fb0dc43b38366819b2a5459080cd1635039e1fe8b1481bf0c0c8e040d9843e1ff485140cb901e4a0205fcf571eb2058c2258e08813f18cc94085e1173d01fe12085b300fa086c1384011a08a40a2005c00b0922410c99c400b9fa602fc7ee849f01ce3c840748fa90196124403f809f1fc2111c05780d9027e3b9c272800b034a004407e40d99e423a8c75f80df104e161c351409f800602fc03f8fdd093e019c0738f2101d23ea406584911d4605340ac8ee71d7e069404f8fe301be03648d88827076e0ee418986991f821a943c982c91fc9037e7d48ea305160a4c92d91171e99027e0d2809e817f3f7405f8fcb09220bea06cc49102b23a8c90b8238811f14d429b8876811b427c8da810c811714d445f40899966016c64f405380a63562043c5ad25a5020627980de80832efc88a8bf48007020409887a511d60104040800301120edc00a801b011602343b986f7010e0fe411e8563082e151c2fd863d06ba093444d4087898a268c48380818082000c00d80812385010602089190062241a020c00300360104040c78b0f4e04aa020c00301120edc00a80d9024e105c31e808b011e0234043891f00821e942e386f70a8e23a444982ff0102239a043d35b010e000c00d808f011a42fc22c8fa2810f172c2a780831d8e4d6c30c800301120edc00a863d0036021c047808d05fe1ecc081842d04023e8a093c08f011a04ca06cc00301120edc00a808f011a04c43d286f70f12036420b8129074e049c099c54d0b8d04a606c841702621e943c486f7000602241db80150266049c15f81288267036420b81310f4a1e240018089076e005494985d110561fec094c08f011a04a206cc1310f4a1bdc0018089076e005439083a7174604ca044c0d900060a0c01381370036022209bc00301b2009c116881f11cd022604780890c3225c42e5905d224a1164755413390c63b7444941298a9a1722093c53f1dba226a06cc0d9025222c4093884e8253084c02f800281b3000c45c801b025222c409887a50dee036499887de8263000c00d812b807e192a094d26123ea470a093c21b1025000e0948127000642343eb4003824e1f4c00187df02561f3c3e482f70112023416e8217052904ae09581271006016c3f7412b8256049c045808f011a1f6c3fd81310b9a1ca43c391c31fa21fc420b8e31042640ec3e94131824e000c045808d0fb623a43ef412b86e6519c094c7ff024f04a409581310df61e140188126826304a4098884b0256000c45d80890062246c9378830826304a4477812906aa1b72095c90d02531b1414d80fa81b3221476e884e815302a42a240778a0a01dc2a2400381b2000c051c509147d000e3ff892f10e204ac09480d903d204c448d91c30f1e1cac76e889f0b9a0bb400180a30a820e4c2f8413180620362095c84b125e21c406c812b0062246a095c089011a2152094c87101b207a473a8129113e036468f82d7011202344258831042e0a5417a836882533b7439390610252212c9d888308253)) (q (ReplayFast.packedGroup 6 0xd60148019000a186430b803503d6337407480c1010a366400f84371b4211044038dae806b00a400c86190c06180430b859f07ea00d466e801b002608b428a8cc6806b03a4042801f01d900a6009861b0032185c00280710c321034112850d045a00d404c80290a2a01ec029865903c62dfc0cf402b8c320a2c116802b051600d600c8005007a36ac67c849117d233743da8034807b006400286190c2e006c28a8ce71abe124478f402b81320a2c01e802b092a361201ec28b0c3600f4916854501f500f602780190c3635546c39315008500ae00c86170c36186432c922d02b6067c206807b0a2a0e246ac4025800a186430d8dab087e202a00cc0250122006404a802b1d16147a012c43d007a013403c80e901d611e417880510626004c30c8617045a14540278cc71a76056c0a7802480f302bc00982f2809b10f432c8657009a0c4c0068d8b00f2058c0b0815b029e33746a78119052d0136026850716cd013630d8619081231b201ec43d0cb2195c026803f0036362c6d7816108da11a40ad814f1a9e33746cc82971a6200f446381a5062620541db81cc809b0134057c3330c3603ea026c04d01ca4b1c30c8617002608b428a8d5f1aba122c673404d809a34f40644079807e006c6d7404f8c32185c116804e80a7362c6c28463199901460098d3d0c2e0d3c30c861b045a3554158805502b20ecc028838d1af9013625b82c0806b115c6cc40259a36231c6814005806a00940518053000a2fcc619804d00f200d4012800509f602bc305861d0c6e135c5b88111071a11fc387908f204a1ccc33383bd0a42233a057c0351f160092026c005006a014c0268c5a80f3001458d8053806a476c012c025018600d2025c38d0e361ccc3dd905901ae0eec40291f705a6036c291813c804b3124002c0050096014c012803522c60dec4da4053806a013600084cc809701340258005159e2c84189805280970014025804d16e9012e05780050096013603084cc809700d459080ef00990016066804b004a00d454a92a9019a012c05780351612000403c800508ce034c2d68627244a05ac95687bd04b61dbc1c040cd8096033407080e31316479401a40e3806a000400282f9015e021c10d880c81c300d40008005155a0be4057830f101a021a066c04b00f3009401a861710f6458c1ba89508097012c012803500a601e48b1837512c901e60258053006a000400280af1d221dc43c280350002001458083fb0a7d014e01a8001000a02bc74887790e2e4ec403c8b510c6e014c1a48ba680a73a443bc871726420bd4029803480f300d400080051d221de438b932105ea00947d9916306ea25dc4ca805381c2038c1bf82370a65012e05780350096013600080048097009401a8e9101de0d043b8871909522c247d98b00804b013401a8001004a14fc0258b1b0ba615340668b090b9a2a5400280af061e05d4096848f0539012e01a915b0c2e0004002805309e6205c02540538cb600d4a3380cd009a2c24029804d1529014e026853f015e014c0028219099a013458080791641014e32d93250069013632d803500a605b42ad84cd021e2b3c09f8b75216e1c3c86f82f70236033417e80350c2e317c2a5923310b630e41fc8bc1009a431c25e84d509e613ec40b89aa827f423401a410f815e05b418780cd006a043c0b384fb22b602bc2ad84cd006a01343e38f8b023a18dc09f4167819a2b0c4d38073186a0b7483b92f3176609d45b4410f958e312c5f789ab00f20c145db40cd815e196c01a8053021e03340b3803516e603bc84b8c56821f14fc066c167006a05bc000810f099a001418780af212e033417c8cd7246616b46df8b7115964ec438790df0de103360668af482df05bc32d8035015e05cc0ba8bbb28ce00d451f865b264a13cc002817b009505d632d80350b5a014a0b9d097006905be01a8001000a043c187822d069a3d320b6c65b28ce00d20b3cee50069014e9928004809700d44d384fb135500d601a80530036059c002840902561e943b9804b01ee14fc109927d01ce4f1c03d404b806a059c025800482d300fc0bd41678062014e029800502ce4e6c4d5416780a6001401a816702561e948478b1913560c1402f8cf3176d059e0298005006a055435c89aa80a7349401a404199d6072c020404ba866012a024c11d02f901061c38290806b2c7c0b38acd136600d4002821f00820c140c08169071210340b68053009105b6838881682d3186c1718986808331340b38acd006a001410f8bbf21de423c399870f21be0be42668c61136605a4020804a82d3059c56688d703d230dc2628811177a3174444837f27c100d64d98167006200d435c41678b9a26cc1bd9095186d057e08180608017058c005415980b603ea0aac12100290536067806082431fdc0308278820b093c05c40c5801607f204bc8fd00f50236262909f236a02341f884c2800303146e5800126e60d3404b8650818b423400091f300c203142e5845a80034b0c018908d0001040e96187f700620054095805f0f4a084c4c780ffa11e43bc4b540f38062275a067c7f700624e6c00a89d68173041406340a78a6e4b2a03fc6e1002101f603e8c670dc2272203ec07f191e2b74599821f017229c403e804d19163c1c053407d80fa302c53882dd166601f4605850b211a4a145c392f3192d) (ReplayFast.packedGroup 6 0x346544027801a32a4018800d13d200340448ca902f613cc833401b8b56001200ac00d01e50046006805b19510036008800d00be084c013812b0f4a423c05c801b002a009c69040158022006c00a800d005647e402f931b0fee445a015c0150fee003402f808d00350046006801b0022005492f839c8037009c07d40158c82009c006801501f61cb406a4015802a04ac3d2802b004e0034081805f0426427c07d80ff0036263a013c0310019006e262842d1a0e0c2425c9306801b006c006814a803700f42e6800d00a201ec00d82a91cd200cc96f84c51991006e01389ba801b009c006802b007e0174070801b06f2011c0488039278e2f1a01cc12b0f5e1cdc3d190250f4a423c0138041220600e49e49093222a0b6c17084ad0352210409e404799622bb45f180471845006e02e93c7003501060138abd27622c4200dc0e1012204ac3d286f7211e00fc0158027003601bc5e38c7d004e02cc0208b2680df03840ee403f803600fc87c87a3204a00f40c081dd002a01fc037403f807a00ac00d800d004e2bb401f8c910c4619143d7873700f2009c037945906fe4d34611407f86fe479c08a405d80ba1b8407d405d80ba01e60ee801480bb0c1402e4047873e2d22015c15902aa04ac3d2908f00f200ac3708047060a0412023c159278e00ae03c815502b200ac023807a805701e4090802b02aa04ac3d2908f016e02e203cc15900fe057a03ac3ab014e0322006c075001a020a03ac00d004e2512006c075004e01e404a8a13013e291c013812b0f4a1bdc53f800d06ea0dec51b89ff05f209dc9c7805b15050036013812b0f4a1bdc847800d14ca016c36e8a83008228dc17f8866813f09e404ac03100f301e40138a7300ea031c09587a5211e017c10980b9062204440a84079804e29cc03a812b0f4a423c02f8213258602e203ac015024201d404a80a5018e27f4512806914f609a41c880f10e4e4f8453b4075812a005403a80a5128501d600a933103b9009e03c84c5081201e4058807b023a027c03c8075016201ec1bd802702561e9437b908f0ee600342ad84db09ae0fe493e853f0436292c53b810d00b606045458041147102c6109809f801a00fc211402780f2009c006812b0f4a1dcc109856b07f20ff40028e790aca17ec847812280f31024006812b0f4a1dcc03c821324c20a0c03a85cd0dee423c0ac8073013e0dec0618bcd01ee01045e4409f80f2084c00685f712cd01e603a80e100f501d613380b101d201d40628aaf00ea01e407480fb081201cc04f8ad880eb04e4204800d016a423c3b980e902160fe48e08111021e04043988074821f02d43b98409001a04e407480cf021503a603c8409001a02d409288d101d1042e93e8aee80f302d484780c50ab6190402d8079021504060628068813f003404f40e9a78e2cbc0398409018a00340a4809f870e027a02ec05d0255033e1fc83fd10120012062c1690163156c0a5409f99ca132496a40978c663cf404f87212502178419380c501d21b2425a80ce80f3016c03a8079060a01a40888097003605640aa812b23821e941fc8773211e1bdc87780b115be3274a20817101d502c610f927d15c1025e182806900ea32a457180b1011101e602d89d700f205640aa863b012d01e6088810102b205548e09255105a18ec03c832500bd040602d89d681d7047c8e0408993be022408080eb184104060808c9e821b13e426291fd008904260f9873102e21c3c345851882030d4c63d40eb95022d1c075803d15d6137416e92f3173609d44ef40eb968e2f841db819125622bac07089de81bb0d54028c5cd01d501160848196806b301c5868051008a476c01a407d843e0372028c001006b266403e87a500e600d4608805100fe3022028cb0d00a2290a01acc0f006a01f43d28773000a04046048c951819040632f80350d7101f601a8c0f0256004201acc0f00fa1e9401a407d981e0404039932f07f201f4604801b0ee649f46064101981e01f4604813502561e948478773161a006c03d8213119501f64cc84d900e501463b98051010e01f206ac07f01a901160228a4280a304346078635020216e4028410184361dcc080410d84361dcc2db8101a4c23032022cc09043601f40228c0f10fa0bdc5ae812b0f4a1dcc0434045820201f4604804500e613ec42383f90acd011608887c700e5004e009804481fb004c2cd40ed80260e5a075c0130cb903a600982b881c7004c41d40e1802646fa06bc0130ab1033e009884c819b004c8ce40c5802650d2061c0132795030600992c8815f004c43640998026185202ec7a5211e0412008c091006203ec04880950b9600449ad8ec7002a006c92791b5171207fc13f85ed0b2a004c00285f523220312008c0910b960254008864100ba005482a86b90bea026407e808c8133004c2ef409581221904067409184f20052042c0db021901e6201840b11b101c602190b680a70bdc1c6871280a341f4002404f8b4a0012026c4830931010e1c6870f211e4094399909d100900f6009887a806b04ac00a402b82b2005431d807b002621ec47e40298e5e1dac093813100ca0c62012c0db003306a4086401389d600940158019000a186430b801300360dba012c019006a00a41048024805300a400c86030c0200f49878cdd003e40d201ec0350032486c012c0251b41))) (q (q (ReplayFast.packedGroup 6 0x16407d400d802e016400680fa804f410c8ba8516804300ac0108026805739547fd804f1fe5004e0158012801b46ec006409b80564f5a04cc02b16c5025e9c5800c812b41f400640938c9e0032048c8e30019023e834800c811b18dc006408b89fe0032044c02b183d020e0158c24810300ac5234073805601ca03fc02b075d01f60158b1280f700ac60b40798056307203ac02b149101be0158c2280c700340158795017a12dc11940618a16003201ac02b0069011e005804680bb003426284d507fe456c08987431205016e7ad8e0900ba3d5a02cc5030019015e14d800c808f00344a6829b14d50116284800c80831204006403fa3b6003201bd08d00190006006800114c900c600a8a6e805702b40064021807e011472f4005800a015c023806f1ca100160108e5b000a3992013d00500c639ba010c05b00c23fda00fd15b0019005e81c800c802b0004006c015001a13149ff8037002d007628084d4802f005c00684c5003a00ac00a8eaf07f2007a00ec00d278e0052006c00d01f5005e00e8014801b00c4006801d01d1003600a804103d20de401887f7045a03c403d800d27e206649fe81711b82008475d81e900f609b475c80790a81003600a800d02b6419c020400d801a01043fb805901f5003607d803100ea010403d87f7001a02dc0528e7f0e2a1c0401393291e9603a42498f11002d0106039800b002a01f403f8091016e0be41c380e1014a06dc020407d86ea47c400e406984820a6201dc2f70c56237200fc09f001a031c034821f05f200ea00ec0e3001a03841ba817b09e6060400e86130a3214749af801f0eba02a491f401d83020dd48ab844d003a1d74054819b0e22076203dc0a3002a0de408893f103d2217c03c83db1a3e0f3403d80a1110e41ba03dc379022207a40cc818106f204449f887f703d2217c03c83db1a3e02ac0058347214d01e60f483790332070c1e6852b10ed01d601580f0800b10fc002406f88920012031c44500090186225800480bb113c002405b88ae001202bc4630009013e2288004809716cc00240498b720012023c455000901162218004807f117400240398842001201bc00101a9000e0318002805f0e34399804b0779005607480c9007202e4018800d098a495401780c3043200dc02e80cf007e011c00a80af0b4100fe018800d05ee00ee9198026806f03a40648039017200c4006821900f604bc00283fd0b72220402e402f819200c406480e9098a00dc404838507f20444006802f01e602e403e805c806f03cc00680370076174c013403b800a03cc01b8627124a00ec0d840378192016c03c402f807203a200ac4cb0181004e5cb8ae7183a024c5a1401192fe251412089da8017011401f863b0022016c4998159098a495402b80bb0026005400582d7065221dc17780cd01fa0df4027834b0c7623f426280f11042474c00283d103d602fa00ac00100c24e6c00a400b808a00fc0ac800b1a2e00ba005c045007e18ec0ac84c5002203f401b800b023e03ac28e84d502861d0c19d81570135002e022803f0c760564262801101fa495402b80bb11fa05c406b8049069605c40798021104206540fd8331001501263288f41004100de022803f0c760564009893300b60e843378903090e4a2c0768323006d004e2f98045007e18ec0ac92550bda172c2e6865b0ce6015c05d84c51266004402d82d706520394009804f064602641fb804901ad017e238809d0009015e31d893300e900de3288036809f08b432887d5028a009c078804f078e01ba022c03d0089001e0038004808b011402d863300ad0116008805b060a018406490690ca23b0c022937b1d86103202bc305019101462d68056807f00fc319907d007e18cc834803f0a0600fc319865120d200042068011008b07dc0b1809a807f053401f802f01e100fe006801101e6016c01f87150eee249c2d680a6807f016c063800d008a11dc01f404580b6029a01fd0ef010500be02d80fb0dc20322008c1170c72004483e805b0e5a4a0404780111072016c5d185e10e424a048cd800d05ae0dfc065808b0a6a0ca411680f1222600bc1428027001a011401383f908ea11ec963803f060e056c0cf403f81be03ea017c02700b61c8407183a7005e0d3c0e28f4b1d1a059424987cd00b9004616b80cb2502001401f8ba3011e14d444b8097001a03c4390837f00b600441fe804586421de439b83bb018900fe02d872c8073037436e4027804e00ae06e8050804f00e4059803f01aa003404a8027011a02040bd4027816600fc06a800d004e02d4008805f005602c4314853f070e131417c821f02121c4c8708111039605c41c28044801b00340444037801a00da010c00d004100ee006803a81e7003416140f1801a1452074c00d138103760068354819300344eb40c5801a3062061c00d129502e6006895c816f003459640b5801a30a2059c00d126102c60068c98814f003453c40a5801a2b5a04fc00d15c502560068af281230034643408d801a2f9a041c00d16b101fe0068bca80f700344c94079801a27b2037c00d1409017e0068cba80bb00344b9404f801a2862023c00d130901060068a68804f003406e8027007100fe0068c84807300344f44027801a14fc57980390112087c0138be721de1c543bb8a89005607a40068909009e321201cc0310057) (ReplayFast.packedGroup 5 0x26a004c037000615ec04c400381a6003c004857f0b12000c00c8073097a15ec01a800d07f24b043bc871708fe044402c84d6801b12f494384db09aa1c3c006808b204a009c777831709ce420200cc54905ee189c0bc90af0e1e0fe423f8111238201ca001c0090482019400e800f0a920bdc2ec85db0c4e0e3401288f9009e0214399879b09ce000a004c01d001e0bdc2ec85db00320e3482c806700761c6c38e85ad211e1cd4851800907750066039800f0032006c2a482f70c4e15ec01a80390b1e1df43c1879b0d1212f418f84df004e016480340198ba601cc04580190a8a01ea00ec00f05ee42dc10f87150e1e1ddc38c8179080e249c25e83f90afe006c82c801d00e5003e2e98031002a00bc17b85d90bb6189c04080650b0a091404488f9013a41843ba90a308fe087400792af09ce06cc07c93d122e61af2007c02f0c4e176c2ec8081013a4184851821d00ca1614122808911f20bdc3ba80f908fe0b7c007827b0366139c094400f834a04ec007409d8bb617640178065071a1cd43de83bd0776201416f81a9027902261c682f70e361a2438e908f0f361f0439a90a308fe03d440283bd077608740d482df026604dc3b184bf0a4902061c682f7036e416401d84c10e3a06a439a83bb05be209409e402f85ee174c2e8802f00620e34967871d0e6a0eec16b80150f7e2ba2018c015011100be0178015010100be0178030810b0ef404283ba805f0e3417b85d90bb6189c00a8825004a416447c8585009e139c3cd802e809f09ec04292ae80070bdc01a838d0bb2176c313804f000616b42bf831b103a0092001c0350c4e0e34027854905ee17642ed806700ca0904122802511f2027497992af077608840d987330ee6423c3cd830d01ea000a04ec5d9006a189c1c6804f0bb6019c0328241004a23e4042827b03660bdc1de8733211e0c342a4879b01ea014c3b98221048a000e00183e30ac502160d28084804b1a2438e87c10e6a199c1de80250775019e2a482f7071a189c01d831b098206a438d871f0e3a423c3c0873508ee163c1dd80670109013e2a482f7216e0364387857f25c5006600c882c801b0504006404d82ae0032015c15d001900860b1800c8033054c006400588ea0012004c5490042085411080db0056087c1c682f70c560064032800900ce477414c871b0e3e174c3a6878105ca03442c787070e1a158400d874b0eae1aac026401981b60064010402b83520bdc31584ad23ee1eec3de908f0f361c7423f88f902761b5473140218a920e3417b862b271a2014260890b1f6a09ec10a821f04421eec12381a501b6423c23f813b0e1100160028020802f)) (q (ReplayFast.packedGroup 4 0x1c002800d01ce2ca40288af6800b003400280c68033001c07d401780e6001e02084c5000e016402684d6800f005c4818743000e022c23c4017802e001e02c8006802f022c1f640138436005c83c400f801a000c00780130ba217b200bc38d00060bdc23b821b020e1c3c02992f3095a1c640d482c901b64164014826319aa1772009c5cd002e004c0228019003a285403a807114010076024801d00fa4e0c041401d808a010c23b8b29278e25ba00ccb4314fa01e41ab8ae6802729d400c8079071a004a00cc04916760bdc66a8ca2802f001407d805713a5003e0018009001b007c01f801680132dec262809713010016030853d0a8a00ac1f64003806e000c2e98005002a28ac2d68b98800b000c2e98a2b002a000c2e9857b0ba20014004800d25da08b2006c00d001e00ac89e80fa801f096403081fb001e3ab45c8400f87ce018a006c06100b900260048061012a182c26b804d251a0062004c0150af60024006800f05422e62006c061002a00cc456805e8013018412b802300bd0016002865f00fe17442bd800d0012000c2e9825900ee0e1c5ab40058ba215ec00680150006001402c808f007a182c116805509ae013402d40058ba215ec0068015081a0014010805e8033022c5518092801f3ccc2c48f56801b10e41df85f30b9a) (q (ReplayFast.packedGroup 3 0x1bc5ce82410452012c0168ca08003001c001800500e6000400c82f7071a01a2000c007001e000200cc00f000a0064003800f002a051a00cc00700e6000c313916f002a2b4c5bc8bc705ba0bfc036806a801f001c039801d003616b4007801f003a000c00286270036021c00c8771204a198c29080908037001c00e8005127e006c07090f08037001c49f80730006189c83c916f144628cc04682ff0042025400d4021800601b40b5401f806e25e200ec007000a011c00580ef006e2e02002c007000a283a007c00304820e340074005800e001400a8b26801f47dc14c87bd0bf6236a002c00700162cbc01b855b001e) (ReplayFast.packedGroup 2 0xa800d000a005c00080070016000c01b800f00260022003c00718ed003e0038a668007001c6414001800e01cc00a8037000a003c2bd8001002225fc17b800300162782001c0030a4d000607080070002003c00a89ba800300dc0008047001e001400a800b15da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29838 : (runProg 6 (evenMask 217) (s29838,get4 s29838 0) p29838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h76 h84 h87 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u42 := (R u62 (R u46 (R u38 Z2365 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4116 u14 14),Z7822,(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R Z5068 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,(R (R Z5613 u42 42) u117 117),Z1741,Z1741⟩,⟨(R u121 Z2949 121),(R Z6796 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4356 u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1054,(R Z5181 u84 84),Z1054,Z1054⟩,⟨(R u38 Z1877 38),(R Z5781 u42 42),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3323,Z6926,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),(R Z4654 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5328 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2283 76),Z6110,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3531,(R Z7322 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u109 Z635 109),(R Z4961 u14 14),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1554,(R Z5472 u42 42),Z1554,Z1554⟩,⟨Z2623,(R Z6542 u28 28),Z2623,Z2623⟩,⟨Z3789,Z7612,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4162 u48 48) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z884,(R Z5090 u84 84),Z884,Z884⟩,⟨Z1773,Z5641,Z1773,Z1773⟩,⟨(R u57 Z3020 57),(R Z6819 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z284,Z4416,Z284,Z284⟩,⟨Z1104,(R Z5207 u90 90),Z1104,Z1104⟩,⟨(R u7 Z1986 7),(R Z5842 u48 48),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3378,(R Z6997 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z484,Z4692,Z484,Z484⟩,⟨(R Z1366 u28 28),(R Z5362 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2401,(R Z6194 u28 28),Z2401,Z2401⟩,⟨Z3579,(R (R Z7451 u28 28) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z705,(R (R Z4987 u14 14) u117 117),Z705,Z705⟩,⟨Z1586,Z5501,Z1586,Z1586⟩,⟨(R Z2662 u116 116),(R Z6646 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3854,(R Z7671 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4229,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R (R Z5117 u42 42) u84 84),Z926,Z926⟩,⟨Z1820,(R (R Z5676 u107 107) u117 117),Z1820,Z1820⟩,⟨Z3071,(R Z6847 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z4476 u42 42),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1128,(R Z5243 u117 117),Z1128,Z1128⟩,⟨(R u57 Z2099 57),Z5962,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3427,Z7145,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1391,(R (R Z5402 u48 48) u90 90),Z1391,Z1391⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6310 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3647,(R Z7512 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5019 u14 14) u42 42),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1633,Z5531,Z1633,Z1633⟩,⟨Z2735,Z6734,Z2735,Z2735⟩,⟨Z3886,(R (R Z7739 u28 28) u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4288 u48 48) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R (R (R Z5148 u42 42) u84 84) u107 107),Z976,Z976⟩,⟨Z1836,Z5707,Z1836,Z1836⟩,⟨Z3231,Z6865,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4562 u42 42) u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1199,(R (R Z5294 u48 48) u117 117),Z1199,Z1199⟩,⟨Z2194,Z6034,Z2194,Z2194⟩,⟨Z3498,(R Z7246 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4938 u14 14) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1484,Z5437,Z1484,Z1484⟩,⟨Z2576,Z6386,Z2576,Z2576⟩,⟨Z3727,Z7569,Z3727,Z3727⟩⟩,⟨⟨(R u76 Z796 76),(R Z5046 u14 14),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1666 1),Z5575,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2856 120),Z6761,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R Z4072 u14 14),(R (R Z7764 u28 28) u116 116),(R Z4072 u14 14),(R Z4072 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4127 u84 84) u90 90),(R Z7830 u116 116),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R Z5073 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,(R Z5619 u107 107),Z1754,Z1754⟩,⟨(R u121 Z2955 121),(R Z6804 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4376,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5188 u84 84) u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u38 Z1925 38),(R (R Z5796 u48 48) u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3339,(R Z6944 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4660 u48 48) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u90 90),(R Z5340 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2287 76),(R Z6130 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3547,(R Z7338 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u109 Z644 109),(R Z4966 u14 14),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1558,(R (R Z5477 u107 107) u117 117),Z1558,Z1558⟩,⟨Z2632,(R Z6558 u28 28),Z2632,Z2632⟩,⟨Z3803,(R Z7616 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4168 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z5097 u84 84),Z909,Z909⟩,⟨Z1790,(R Z5648 u117 117),Z1790,Z1790⟩,⟨(R u57 Z3030 57),Z6823,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4432 u42 42),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1113,Z5216,Z1113,Z1113⟩,⟨(R u7 Z1995 7),(R (R Z5848 u48 48) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,(R Z7020 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z514 u12 12),Z4704,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1373,(R (R Z5377 u42 42) u90 90),Z1373,Z1373⟩,⟨(R Z2427 u45 45),Z6210,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3594,(R Z7484 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4993 u14 14) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1595,(R Z5511 u42 42),Z1595,Z1595⟩,⟨Z2668,(R Z6678 u104 104),Z2668,Z2668⟩,⟨Z3861,(R (R Z7695 u28 28) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4236,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,(R Z5122 u84 84),Z938,Z938⟩,⟨Z1824,(R Z5688 u48 48),Z1824,Z1824⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6851 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4490,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1139 7),Z5252,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,(R Z7156 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1427,(R Z5407 u90 90),Z1427,Z1427⟩,⟨(R u57 Z2509 57),(R Z6330 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,(R Z7525 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5024 u14 14) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1638,(R (R Z5547 u42 42) u117 117),Z1638,Z1638⟩,⟨(R Z2745 u61 61),(R Z6743 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R (R Z4051 u14 14) u84 84),(R Z7744 u28 28),(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4296 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,(R (R Z5155 u42 42) u84 84),Z983,Z983⟩,⟨Z1846,(R (R Z5759 u42 42) u107 107),Z1846,Z1846⟩,⟨Z3254,(R Z6869 u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z366 71),(R Z4571 u42 42),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u56 56),(R Z5299 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2207,Z6050,Z2207,Z2207⟩,⟨Z3505,Z7262,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1496 u125 125),(R Z5444 u42 42),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6422,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3754,(R Z7589 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z800,(R (R Z5052 u14 14) u117 117),Z800,Z800⟩,⟨(R u65 Z1692 65),Z5586,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2877 u87 87) u117 117),Z6767,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨(R (R Z4083 u14 14) u42 42),Z7778,(R (R Z4083 u14 14) u42 42),(R (R Z4083 u14 14) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4136 u84 84),(R (R Z7844 u104 104) u116 116),(R u1 Z16 1)⟩,⟨Z859,(R (R (R Z5081 u48 48) u84 84) u90 90),Z859,Z859⟩,⟨(R Z1761 u102 102),(R Z5624 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2962 121),Z6809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4396 u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5194 u90 90),Z1082,Z1082⟩,⟨(R u46 (R u38 Z1935 38) 46),(R Z5806 u107 107),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨Z3353,(R Z6954 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z440,(R Z4670 u48 48),Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5346 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2334 109),Z6154,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3564,Z7399,Z3564,Z3564⟩⟩,⟨⟨Z683,(R Z4973 u14 14),Z683,Z683⟩,⟨Z1566,(R (R Z5490 u48 48) u117 117),Z1566,Z1566⟩,⟨Z2652,Z6602,Z2652,Z2652⟩,⟨Z3823,Z7627,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4183 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5103 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1803,(R Z5666 u42 42),Z1803,Z1803⟩,⟨(R u57 Z3034 57),(R Z6837 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4447,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R Z5228 u48 48),Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R Z5859 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3412,(R Z7030 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z519,(R Z4716 u117 117),Z519,Z519⟩,⟨Z1379,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1379,Z1379⟩,⟨Z2435,(R Z6226 u116 116),Z2435,Z2435⟩,⟨Z3614,(R Z7496 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4998 u14 14) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1603 u87 87),Z5519,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2675,(R Z6702 u116 116),Z2675,Z2675⟩,⟨Z3866,(R Z7723 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4264 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R (R Z5128 u42 42) u84 84),Z958,Z958⟩,⟨Z1828,Z5693,Z1828,Z1828⟩,⟨(R (R Z3119 u116 116) u128 128),Z6856,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4496,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R Z5270 u42 42) u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z5998,Z2171,Z2171⟩,⟨Z3469,Z7179,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z583 76),(R Z4925 u14 14),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1447,Z5419,Z1447,Z1447⟩,⟨(R u121 Z2541 121),Z6350,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,(R Z7544 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5036 u14 14) u48 48),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1649,(R Z5553 u107 107),Z1649,Z1649⟩,⟨Z2825,Z6751,Z2825,Z2825⟩,⟨(R Z4056 u14 14),(R Z7751 u28 28),(R Z4056 u14 14),(R Z4056 u14 14)⟩⟩⟩,⟨⟨⟨Z141,(R Z4307 u90 90),Z141,Z141⟩,⟨(R Z994 u28 28),(R (R Z5160 u84 84) u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R Z5770 u42 42) u48 48) u117 117),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6878,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4584 u42 42),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1228 120),Z5305,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2213,Z6078,Z2213,Z2213⟩,⟨Z3517,(R Z7281 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z599,(R (R (R Z4948 u14 14) u90 90) u117 117),Z599,Z599⟩,⟨(R u126 Z1530 126),Z5449,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2607 u116 116),(R Z6454 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3775,(R Z7593 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z804,(R Z5058 u84 84),Z804,Z804⟩,⟨(R u65 Z1700 65),Z5592,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6773,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨(R Z4099 u14 14),Z7791,(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4144 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,(R (R Z5086 u84 84) u90 90),Z877,Z877⟩,⟨Z1765,(R Z5636 u48 48),Z1765,Z1765⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6813 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z247,Z4404,Z247,Z247⟩,⟨(R Z1099 u54 54),(R (R Z5201 u48 48) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R u38 Z1947 38) u54 54),(R (R Z5812 u107 107) u117 117),(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,⟨Z3372,Z6971,Z3372,Z3372⟩⟩,⟨⟨Z473,(R Z4679 u117 117),Z473,Z473⟩,⟨(R Z1362 u28 28),(R (R Z5356 u48 48) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6174,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3572,(R Z7418 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4982 u14 14) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1580,(R Z5495 u117 117),Z1580,Z1580⟩,⟨Z2658,(R Z6622 u116 116),Z2658,Z2658⟩,⟨Z3833,Z7636,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4206,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z919,(R (R Z5111 u84 84) u117 117),Z919,Z919⟩,⟨(R Z1816 u107 107),(R Z5671 u42 42),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z3055 121),(R Z6842 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4455 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1124,(R Z5238 u107 107),Z1124,Z1124⟩,⟨(R u71 Z2023 71),Z5868,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3418,Z7084,Z3418,Z3418⟩⟩,⟨⟨Z531,(R (R (R Z4905 u14 14) u84 84) u90 90),Z531,Z531⟩,⟨Z1386,(R (R Z5397 u48 48) u90 90),Z1386,Z1386⟩,⟨(R Z2452 u107 107),Z6278,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3620,Z7503,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5014 u14 14) u42 42) u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,Z5526,Z1614,Z1614⟩,⟨Z2682,Z6719,Z2682,Z2682⟩,⟨Z3881,(R Z7734 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4276 u42 42) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5133 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1832,Z5700,Z1832,Z1832⟩,⟨(R u126 Z3206 126),Z6860,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4510,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1184,(R Z5276 u42 42),Z1184,Z1184⟩,⟨Z2186,Z6014,Z2186,Z2186⟩,⟨Z3475,(R Z7217 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z587 76),(R Z4932 u14 14),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5429,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),Z6370,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3703,(R (R Z7559 u104 104) u116 116),Z3703,Z3703⟩⟩,⟨⟨Z788,(R (R Z5041 u14 14) u48 48),Z788,Z788⟩,⟨(R Z1657 u128 128),(R (R Z5568 u48 48) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2842,Z6757,Z2842,Z2842⟩,⟨(R Z4064 u14 14),(R (R Z7757 u28 28) u116 116),(R Z4064 u14 14),(R Z4064 u14 14)⟩⟩⟩,⟨⟨⟨Z164,(R Z4342 u48 48),Z164,Z164⟩,⟨Z1038,(R (R Z5176 u48 48) u84 84),Z1038,Z1038⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5775 u42 42) u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z3317,Z6918,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z402 1),(R Z4603 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R (R Z5318 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2279,(R Z6094 u116 116),Z2279,Z2279⟩,⟨Z3525,(R Z7290 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z626,(R (R Z4956 u14 14) u42 42),Z626,Z626⟩,⟨(R u126 Z1542 126),(R Z5467 u42 42),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2612 u116 116),(R Z6486 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3783,Z7598,Z3783,Z3783⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5063 u42 42) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R (R Z5608 u42 42) u107 107),Z1712,Z1712⟩,⟨(R u57 Z2941 57),(R Z6788 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4105 u14 14) u117 117),(R Z7808 u104 104),(R (R Z4105 u14 14) u117 117),(R (R Z4105 u14 14) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4119 u14 14),(R Z7823 u104 104),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z5069 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R Z5615 u42 42),Z1746,Z1746⟩,⟨(R u121 Z2951 121),Z6797,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z185 76),Z4364,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5182 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1897 u45 45),(R Z5782 u42 42),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3324,(R Z6930 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z422 65),(R Z4655 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R Z5330 u42 42) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),Z6114,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3534,Z7323,Z3534,Z3534⟩⟩,⟨⟨Z637,(R (R Z4962 u14 14) u117 117),Z637,Z637⟩,⟨Z1555,(R (R Z5474 u48 48) u107 107),Z1555,Z1555⟩,⟨Z2625,(R Z6546 u28 28),Z2625,Z2625⟩,⟨Z3792,(R Z7613 u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4163 u48 48) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,(R (R Z5092 u42 42) u84 84),Z885,Z885⟩,⟨Z1782,Z5642,Z1782,Z1782⟩,⟨(R u57 Z3021 57),Z6820,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z287,Z4422,Z287,Z287⟩,⟨Z1105,(R Z5212 u42 42),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R (R Z5843 u48 48) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3380,(R (R Z6999 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z491 u90 90),(R Z4695 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1368,(R (R (R Z5373 u42 42) u90 90) u107 107),Z1368,Z1368⟩,⟨Z2418,Z6198,Z2418,Z2418⟩,⟨Z3589,(R Z7472 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z707 7),(R Z4989 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1589,(R Z5504 u117 117),Z1589,Z1589⟩,⟨(R Z2663 u116 116),(R Z6654 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3858,(R Z7676 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4231,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,(R (R Z5118 u84 84) u107 107),Z928,Z928⟩,⟨Z1821,(R Z5678 u107 107),Z1821,Z1821⟩,⟨Z3079,Z6848,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z327 71),(R Z4478 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5248 u42 42),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2105 u42 42) u45 45),Z5966,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3428,(R Z7150 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1392,(R Z5403 u90 90),Z1392,Z1392⟩,⟨(R (R Z2505 u104 104) u128 128),Z6314,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3649,Z7513,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5020 u14 14) u42 42),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1634,(R (R Z5542 u42 42) u107 107),Z1634,Z1634⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6738 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3898 u14 14),(R Z7740 u28 28),(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,(R (R (R Z5150 u42 42) u48 48) u84 84),Z977,Z977⟩,⟨Z1837,(R (R (R Z5754 u42 42) u48 48) u107 107),Z1837,Z1837⟩,⟨(R (R Z3232 u61 61) u64 64),Z6866,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4563 u42 42) u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R Z5296 u48 48),Z1203,Z1203⟩,⟨Z2196,Z6038,Z2196,Z2196⟩,⟨Z3500,(R Z7251 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4939 u14 14) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1485,Z5438,Z1485,Z1485⟩,⟨(R (R Z2581 u54 54) u58 58),Z6390,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3729,(R Z7578 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5047 u14 14) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1668 1),Z5576,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2857 120),(R Z6762 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4074 u14 14),(R (R Z7766 u28 28) u116 116),(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4128 u84 84) u90 90),(R Z7832 u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z5075 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,(R Z5620 u107 107),Z1758,Z1758⟩,⟨(R u121 Z2956 121),Z6806,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4384 u42 42),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z5189 u84 84) u117 117),Z1076,Z1076⟩,⟨(R u38 Z1928 38),(R (R Z5797 u48 48) u107 107),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3341,Z6947,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),(R Z4666 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5342 u42 42) u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2288 76),Z6134,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3550,Z7367,Z3550,Z3550⟩⟩,⟨⟨Z646,(R Z4967 u14 14),Z646,Z646⟩,⟨Z1559,(R Z5480 u107 107),Z1559,Z1559⟩,⟨Z2634,(R (R Z6562 u28 28) u116 116),Z2634,Z2634⟩,⟨Z3805,Z7622,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4170 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5098 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1791,Z5652,Z1791,Z1791⟩,⟨(R u57 Z3031 57),Z6826,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4434 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1114,(R Z5218 u117 117),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R (R Z5849 u48 48) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3386,(R Z7025 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z515 u12 12),Z4707,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1375,(R (R (R Z5378 u42 42) u90 90) u117 117),Z1375,Z1375⟩,⟨(R u109 Z2429 109),(R Z6214 u104 104),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3596,Z7489,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4995 u14 14) u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1598,(R Z5512 u107 107),Z1598,Z1598⟩,⟨Z2669,(R (R Z6682 u104 104) u116 116),Z2669,Z2669⟩,⟨Z3862,(R Z7703 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4247,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R (R Z5123 u84 84) u117 117),Z940,Z940⟩,⟨Z1825,(R (R Z5689 u48 48) u117 117),Z1825,Z1825⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6853,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z334,Z4492,Z334,Z334⟩,⟨(R u7 Z1141 7),Z5253,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5982,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3445,(R Z7161 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4919 u14 14) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),(R Z5410 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2512 57),Z6334,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,(R (R Z7526 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨Z758,(R (R (R Z5025 u14 14) u107 107) u117 117),Z758,Z758⟩,⟨Z1640,(R Z5549 u42 42),Z1640,Z1640⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6744,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R (R Z4052 u14 14) u84 84),(R (R Z7746 u28 28) u116 116),(R (R Z4052 u14 14) u84 84),(R (R Z4052 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4298 u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,(R (R Z5156 u42 42) u84 84),Z986,Z986⟩,⟨Z1848,(R (R Z5760 u42 42) u107 107),Z1848,Z1848⟩,⟨Z3255,Z6871,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4575 u42 42) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,Z5301,Z1222,Z1222⟩,⟨Z2208,(R Z6062 u28 28),Z2208,Z2208⟩,⟨Z3509,(R Z7273 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z4945 u14 14) u48 48) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1497 u125 125),(R Z5445 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6434,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3756,(R Z7590 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5053 u14 14) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1694 65),(R Z5588 u42 42),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2908 120),Z6770,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R (R Z4084 u14 14) u42 42),Z7779,(R (R Z4084 u14 14) u42 42),(R (R Z4084 u14 14) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4139 u84 84),(R Z7849 u116 116),(R u1 Z17 1)⟩,⟨Z864,(R (R Z5082 u84 84) u90 90),Z864,Z864⟩,⟨Z1762,(R Z5632 u48 48),Z1762,Z1762⟩,⟨(R u121 Z2963 121),Z6810,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4399,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z5195 u90 90),Z1088,Z1088⟩,⟨(R u38 Z1937 38),(R (R Z5807 u107 107) u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3355,(R Z6961 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R Z4672 u48 48),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1341,(R Z5347 u90 90),Z1341,Z1341⟩,⟨(R u109 Z2336 109),Z6158,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3566,Z7404,Z3566,Z3566⟩⟩,⟨⟨Z686,(R Z4977 u14 14),Z686,Z686⟩,⟨Z1571,(R Z5492 u48 48),Z1571,Z1571⟩,⟨Z2655,Z6606,Z2655,Z2655⟩,⟨Z3824,(R Z7628 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4184 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R (R Z5105 u42 42) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1813 u107 107),(R Z5667 u42 42),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z3045 121),(R Z6839 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4448,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,Z5229,Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z5862,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3413,(R Z7032 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z520 76),(R Z4720 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1381,(R (R Z5385 u90 90) u107 107),Z1381,Z1381⟩,⟨Z2437,Z6238,Z2437,Z2437⟩,⟨Z3615,(R Z7499 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z723 7),(R Z5000 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1604 u87 87),(R Z5522 u42 42),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2676,Z6714,Z2676,Z2676⟩,⟨Z3868,(R (R Z7725 u104 104) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4266 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5129 u84 84) u107 107),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1829,Z5696,Z1829,Z1829⟩,⟨(R Z3120 u128 128),Z6857,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4498 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5271 u42 42),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z6002,Z2177,Z2177⟩,⟨Z3470,Z7185,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4927 u14 14) u42 42),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1458,(R Z5424 u48 48),Z1458,Z1458⟩,⟨(R u121 Z2542 121),Z6354,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R Z7547 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5037 u14 14) u48 48),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R Z1654 u128 128),(R Z5554 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2836,Z6752,Z2836,Z2836⟩,⟨(R (R Z4059 u14 14) u90 90),(R (R Z7752 u28 28) u116 116),(R (R Z4059 u14 14) u90 90),(R (R Z4059 u14 14) u90 90)⟩⟩⟩,⟨⟨⟨Z160,(R Z4308 u90 90),Z160,Z160⟩,⟨(R Z996 u28 28),(R (R Z5172 u48 48) u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1866 u104 104),(R (R Z5772 u42 42) u48 48),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6879 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4588 u42 42),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5308 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2242,(R Z6082 u104 104),Z2242,Z2242⟩,⟨Z3519,(R Z7283 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4950 u14 14) u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1535 126),(R Z5450 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2608 u116 116),Z6462,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3776,(R Z7594 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z808,(R Z5059 u84 84),Z808,Z808⟩,⟨(R u65 Z1701 65),Z5593,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6774 u104 104),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z4100 u14 14),(R Z7798 u104 104),(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4150 u42 42) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,(R (R Z5087 u84 84) u90 90),Z879,Z879⟩,⟨Z1767,(R Z5637 u48 48),Z1767,Z1767⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6815,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4407 u117 117),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5202 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R Z5838 u48 48),Z1977,Z1977⟩,⟨Z3373,Z6976,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z477 76),Z4687,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1363 u28 28),(R Z5358 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6178,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3574,Z7437,Z3574,Z3574⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4984 u14 14) u48 48),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1582,Z5497,Z1582,Z1582⟩,⟨Z2659,(R Z6634 u104 104),Z2659,Z2659⟩,⟨Z3835,Z7637,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4226 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,(R Z5113 u84 84),Z921,Z921⟩,⟨(R Z1817 u107 107),(R (R Z5673 u48 48) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z3057 121),(R (R Z6843 u28 28) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4463,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1125,(R Z5240 u48 48),Z1125,Z1125⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5871 u117 117),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3422,(R Z7093 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4906 u14 14) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,(R (R Z5398 u48 48) u90 90),Z1388,Z1388⟩,⟨Z2487,Z6294,Z2487,Z2487⟩,⟨Z3642,Z7504,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5015 u14 14) u42 42),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5527,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2686,Z6722,Z2686,Z2686⟩,⟨Z3882,(R Z7735 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4278 u90 90) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,(R (R Z5134 u84 84) u117 117),Z971,Z971⟩,⟨Z1833,Z5701,Z1833,Z1833⟩,⟨(R u126 Z3208 126),(R Z6861 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4512,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1187,(R Z5279 u107 107),Z1187,Z1187⟩,⟨(R Z2187 u110 110),Z6018,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3489,Z7218,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4933 u14 14) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5433 u42 42),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2560,Z6374,Z2560,Z2560⟩,⟨Z3716,(R Z7562 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z790 76),(R Z5042 u14 14),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1658 u128 128),(R Z5570 u48 48),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2843,Z6758,Z2843,Z2843⟩,⟨(R Z4067 u14 14),(R (R Z7759 u28 28) u104 104),(R Z4067 u14 14),(R Z4067 u14 14)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4351,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1041,(R (R Z5177 u48 48) u84 84),Z1041,Z1041⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5777 u42 42),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z3318,Z6919,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z404 1),(R Z4616 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1245 57),(R (R Z5320 u48 48) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2280,Z6098,Z2280,Z2280⟩,⟨Z3527,(R Z7292 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z628,(R (R Z4957 u14 14) u107 107),Z628,Z628⟩,⟨(R u126 Z1546 126),(R Z5468 u42 42),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,Z6490,Z2613,Z2613⟩,⟨Z3784,Z7599,Z3784,Z3784⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5064 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1715,(R (R Z5610 u42 42) u48 48),Z1715,Z1715⟩,⟨(R u57 Z2946 57),Z6793,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4107 u14 14) u117 117),(R (R Z7810 u104 104) u116 116),(R (R Z4107 u14 14) u117 117),(R (R Z4107 u14 14) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4123 u84 84),(R (R Z7825 u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5071 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,(R Z5616 u42 42),Z1752,Z1752⟩,⟨(R u121 Z2952 121),Z6799,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4371,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5185 u84 84),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u109 Z1908 109),(R (R Z5784 u42 42) u117 117),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z3326,Z6931,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4658 u48 48) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z5333 u48 48) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,Z6118,Z2285,Z2285⟩,⟨Z3545,Z7335,Z3545,Z3545⟩⟩,⟨⟨(R u109 Z638 109),(R Z4964 u14 14),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1556,(R Z5475 u107 107),Z1556,Z1556⟩,⟨Z2626,(R (R Z6550 u28 28) u104 104),Z2626,Z2626⟩,⟨Z3799,Z7614,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4165 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R (R Z5095 u48 48) u84 84),Z887,Z887⟩,⟨Z1787,(R Z5643 u117 117),Z1787,Z1787⟩,⟨(R u57 Z3022 57),Z6821,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z290,Z4423,Z290,Z290⟩,⟨Z1108,(R Z5213 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5845 u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3382,(R Z7004 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z493,(R Z4696 u117 117),Z493,Z493⟩,⟨Z1369,(R (R (R Z5375 u42 42) u48 48) u90 90),Z1369,Z1369⟩,⟨(R (R Z2423 u45 45) u48 48),Z6202,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3591,(R Z7477 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z710 7),(R Z4990 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,Z5508,Z1591,Z1591⟩,⟨(R Z2664 u116 116),(R Z6666 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3859,(R Z7683 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4232,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,(R (R Z5120 u48 48) u84 84),Z932,Z932⟩,⟨Z1822,(R Z5679 u107 107),Z1822,Z1822⟩,⟨(R (R Z3092 u58 58) u64 64),Z6849,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4480 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5249 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5970,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3430,(R Z7153 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4915 u14 14) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1393,(R (R Z5404 u90 90) u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6318,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3651,(R Z7520 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5022 u14 14) u48 48) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1635,(R (R Z5544 u42 42) u48 48),Z1635,Z1635⟩,⟨(R (R Z2741 u54 54) u61 61),Z6740,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z3947 u48 48),(R Z7741 u28 28),(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4292 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R (R Z5151 u42 42) u84 84),Z980,Z980⟩,⟨Z1838,(R (R Z5755 u42 42) u107 107),Z1838,Z1838⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6867 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4564 u42 42) u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R Z5297 u48 48),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,Z6042,Z2198,Z2198⟩,⟨Z3501,(R Z7254 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4940 u14 14) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1487,(R Z5439 u117 117),Z1487,Z1487⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6394 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3752,(R Z7586 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z798,(R Z5049 u14 14),Z798,Z798⟩,⟨(R u1 Z1672 1),Z5579,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2859 120),Z6765,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R Z4076 u14 14),(R (R Z7768 u28 28) u116 116),(R Z4076 u14 14),(R Z4076 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4130 u84 84),(R (R Z7835 u104 104) u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z5076 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u102 102),(R (R Z5621 u107 107) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2957 121),Z6807,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4394 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5192 u84 84),Z1077,Z1077⟩,⟨(R u38 Z1931 38),(R (R (R Z5798 u48 48) u107 107) u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3351,(R Z6949 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R Z4667 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5343 u90 90) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2289 u107 107),Z6142,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3551,(R Z7381 u116 116),Z3551,Z3551⟩⟩,⟨⟨Z679,(R (R Z4969 u14 14) u42 42),Z679,Z679⟩,⟨Z1560,(R Z5488 u48 48),Z1560,Z1560⟩,⟨Z2635,(R Z6566 u28 28),Z2635,Z2635⟩,⟨Z3806,(R Z7623 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4171 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5101 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1794,(R (R Z5663 u42 42) u107 107),Z1794,Z1794⟩,⟨(R u57 Z3032 57),(R Z6829 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4442 u48 48),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1115,Z5223,Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3388,(R Z7028 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z517 u12 12),Z4708,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1376,(R (R Z5380 u42 42) u90 90),Z1376,Z1376⟩,⟨(R u109 Z2430 109),Z6218,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3608,Z7490,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z719 7),(R Z4996 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1600 u87 87),(R Z5514 u48 48),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2670,Z6690,Z2670,Z2670⟩,⟨Z3863,(R Z7716 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,(R Z5125 u84 84),Z941,Z941⟩,⟨Z1826,(R Z5691 u48 48),Z1826,Z1826⟩,⟨Z3107,(R Z6854 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z335 7),Z4494,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5256,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5990 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3446,(R (R Z7165 u104 104) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4920 u14 14) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1439 76),(R (R Z5413 u90 90) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2518 57),Z6338,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3672,(R (R Z7529 u28 28) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5027 u14 14) u107 107),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1643,(R Z5550 u42 42),Z1643,Z1643⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6746 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R Z4053 u14 14),(R (R Z7749 u28 28) u104 104),(R Z4053 u14 14),(R Z4053 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4299 u90 90) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,(R (R (R Z5158 u48 48) u84 84) u107 107),Z989,Z989⟩,⟨Z1853,(R (R Z5768 u42 42) u48 48),Z1853,Z1853⟩,⟨Z3256,(R Z6874 u104 104),Z3256,Z3256⟩⟩,⟨⟨Z387,(R Z4582 u42 42),Z387,Z387⟩,⟨(R u120 Z1223 120),Z5302,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2210,Z6070,Z2210,Z2210⟩,⟨Z3512,Z7275,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4946 u14 14) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1498 u125 125),(R Z5447 u48 48),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2596,Z6438,Z2596,Z2596⟩,⟨Z3757,(R Z7591 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u76 Z802 76),(R Z5056 u14 14),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1695 65),(R Z5589 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6771,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨(R (R Z4094 u14 14) u48 48),(R Z7780 u116 116),(R (R Z4094 u14 14) u48 48),(R (R Z4094 u14 14) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4140 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,(R (R Z5083 u84 84) u90 90),Z873,Z873⟩,⟨(R Z1763 u102 102),(R Z5633 u48 48),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6811,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4400,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5196 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u46 (R u38 Z1939 38) 46),(R Z5809 u107 107),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨Z3357,Z6962,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z467 76),Z4675,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1355,(R (R Z5353 u42 42) u90 90),Z1355,Z1355⟩,⟨(R u109 Z2339 109),(R Z6162 u116 116),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3568,(R Z7413 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z689,(R Z4979 u14 14),Z689,Z689⟩,⟨Z1572,(R Z5493 u48 48),Z1572,Z1572⟩,⟨Z2656,(R Z6610 u104 104),Z2656,Z2656⟩,⟨Z3825,(R Z7633 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4188 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5108 u48 48) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1814,(R (R Z5668 u42 42) u117 117),Z1814,Z1814⟩,⟨(R u121 Z3046 121),(R Z6840 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4451,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R Z5231 u117 117),Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R Z5864 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3415,(R Z7051 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z522 76),Z4732,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1384,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1384,Z1384⟩,⟨(R u109 Z2441 109),Z6242,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3616,Z7501,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z725 7),(R Z5001 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u87 87),(R Z5523 u107 107),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2680,Z6715,Z2680,Z2680⟩,⟨Z3875,(R Z7732 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4267 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5131 u48 48) u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1830,Z5697,Z1830,Z1830⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6858 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4506,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R (R Z5273 u42 42) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u110 110),Z6006,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3471,Z7195,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4930 u14 14) u48 48),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,Z5425,Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R Z6362 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3692,Z7548,Z3692,Z3692⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5038 u14 14) u48 48) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1655 u128 128),(R Z5566 u48 48),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2837,(R Z6754 u28 28),Z2837,Z2837⟩,⟨(R (R Z4060 u14 14) u90 90),(R Z7753 u28 28),(R (R Z4060 u14 14) u90 90),(R (R Z4060 u14 14) u90 90)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4322,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1023,(R (R Z5173 u48 48) u84 84),Z1023,Z1023⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5773 u42 42) u48 48),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6881 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4594 u48 48) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R Z5315 u90 90),Z1235,Z1235⟩,⟨Z2250,Z6086,Z2250,Z2250⟩,⟨Z3521,(R (R Z7285 u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4951 u14 14) u90 90),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u126 Z1536 126),Z5453,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2610 u116 116),Z6466,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3778,(R (R Z7595 u28 28) u116 116),Z3778,Z3778⟩⟩,⟨⟨Z811,(R Z5060 u84 84),Z811,Z811⟩,⟨(R u65 Z1703 65),Z5596,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6776,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z4103 u14 14),Z7799,(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4153 u84 84) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z881,(R Z5088 u84 84),Z881,Z881⟩,⟨Z1768,Z5638,Z1768,Z1768⟩,⟨Z3018,(R Z6816 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u38 Z266 38),(R Z4408 u117 117),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5204 u90 90) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R Z5839 u48 48) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3375,(R Z6990 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z479 76),Z4688,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1364 u28 28),(R (R Z5359 u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6182,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3575,(R Z7442 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z703 u110 110),(R Z4985 u14 14),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1583,Z5498,Z1583,Z1583⟩,⟨(R Z2660 u116 116),Z6638,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3837,(R Z7643 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4227 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R Z5114 u84 84),Z922,Z922⟩,⟨Z1818,(R Z5674 u107 107),Z1818,Z1818⟩,⟨(R u121 Z3059 121),(R Z6844 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4464,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,Z5241,Z1126,Z1126⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨Z3424,(R Z7097 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4909 u14 14) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1389,(R (R (R Z5399 u48 48) u90 90) u117 117),Z1389,Z1389⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6298,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3644,Z7506,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5016 u14 14) u42 42),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5528 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2689 u56 56),Z6724,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3883,(R (R Z7736 u28 28) u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4286 u48 48) u90 90),Z87,Z87⟩,⟨Z973,(R Z5136 u84 84),Z973,Z973⟩,⟨Z1834,(R Z5703 u117 117),Z1834,Z1834⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z6863,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4554 u42 42) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,(R Z5280 u107 107),Z1193,Z1193⟩,⟨(R Z2188 u110 110),(R Z6022 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3493,Z7224,Z3493,Z3493⟩⟩,⟨⟨(R u76 Z589 76),(R Z4935 u14 14),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5434 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2564,Z6378,Z2564,Z2564⟩,⟨Z3722,Z7567,Z3722,Z3722⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5043 u14 14) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1659,(R Z5571 u48 48),Z1659,Z1659⟩,⟨(R Z2848 u56 56),(R Z6759 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4068 u14 14),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z4068 u14 14),(R Z4068 u14 14)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4352,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1044,(R Z5178 u84 84),Z1044,Z1044⟩,⟨Z1871,(R Z5778 u42 42),Z1871,Z1871⟩,⟨Z3319,Z6920,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R Z4618 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z5321 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2281 76),Z6102,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3528,Z7308,Z3528,Z3528⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4959 u14 14) u48 48),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1547 u90 90),(R (R Z5469 u42 42) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2619,(R Z6534 u28 28),Z2619,Z2619⟩,⟨Z3786,Z7602,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5066 u48 48) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u38 Z1724 38),(R Z5611 u42 42),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z2947 57),Z6794,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4108 u14 14) u117 117),(R Z7813 u116 116),(R (R Z4108 u14 14) u117 117),(R (R Z4108 u14 14) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4124 u84 84),(R Z7828 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5072 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,(R (R Z5618 u48 48) u107 107),Z1753,Z1753⟩,⟨(R u121 Z2953 121),(R Z6801 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z194,Z4374,Z194,Z194⟩,⟨(R Z1074 u117 117),(R Z5186 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5788 u42 42),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3333,Z6939,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4659 u48 48) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5334 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2286 76),Z6122,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3546,Z7337,Z3546,Z3546⟩⟩,⟨⟨(R u109 Z641 109),(R Z4965 u14 14),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1557,(R Z5476 u107 107),Z1557,Z1557⟩,⟨Z2629,(R Z6554 u28 28),Z2629,Z2629⟩,⟨Z3801,Z7615,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4167 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z5096 u84 84),Z897,Z897⟩,⟨Z1788,Z5645,Z1788,Z1788⟩,⟨(R u57 Z3029 57),Z6822,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z294,(R Z4429 u42 42),Z294,Z294⟩,⟨Z1112,(R Z5215 u48 48),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R Z5846 u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3384,(R Z7007 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z512,Z4703,Z512,Z512⟩,⟨Z1372,(R (R Z5376 u42 42) u90 90),Z1372,Z1372⟩,⟨(R Z2426 u48 48),Z6206,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3593,(R (R Z7481 u104 104) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4992 u14 14) u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1592,Z5509,Z1592,Z1592⟩,⟨Z2665,(R Z6674 u104 104),Z2665,Z2665⟩,⟨Z3860,(R Z7688 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4235,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,(R Z5121 u84 84),Z935,Z935⟩,⟨Z1823,(R Z5687 u48 48),Z1823,Z1823⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6850,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4486 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z5251 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3441,Z7154,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4916 u14 14) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1426 76),(R Z5406 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2507,Z6322,Z2507,Z2507⟩,⟨Z3656,(R Z7522 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5023 u14 14) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,(R Z5545 u42 42),Z1637,Z1637⟩,⟨(R (R Z2744 u54 54) u61 61),Z6741,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3955,(R (R Z7743 u28 28) u104 104),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R (R Z5152 u42 42) u84 84),Z982,Z982⟩,⟨Z1842,(R (R Z5756 u42 42) u107 107),Z1842,Z1842⟩,⟨(R (R Z3234 u61 61) u64 64),Z6868,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4567 u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1206 u56 56),Z5298,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2202,Z6046,Z2202,Z2202⟩,⟨Z3503,(R (R Z7255 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4942 u14 14) u42 42) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1495 u125 125),Z5441,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2584 u58 58),(R Z6410 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3753,(R Z7588 u28 28),Z3753,Z3753⟩⟩,⟨⟨Z799,(R Z5050 u14 14),Z799,Z799⟩,⟨(R u65 Z1689 65),(R Z5582 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2868,Z6766,Z2868,Z2868⟩,⟨(R (R Z4081 u14 14) u42 42),(R Z7777 u104 104),(R (R Z4081 u14 14) u42 42),(R (R Z4081 u14 14) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4132 u84 84),(R Z7838 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5078 u42 42) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u102 102),(R Z5623 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4395 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5193 u90 90),Z1079,Z1079⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z5802 u107 107),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z3352,Z6950,Z3352,Z3352⟩⟩,⟨⟨Z436,(R Z4668 u48 48),Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5345 u48 48) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u109 Z2332 109),(R Z6150 u104 104),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3563,(R Z7393 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z680,(R (R Z4972 u14 14) u48 48),Z680,Z680⟩,⟨Z1564,(R Z5489 u48 48),Z1564,Z1564⟩,⟨Z2637,Z6586,Z2637,Z2637⟩,⟨Z3809,(R (R Z7625 u104 104) u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4172 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z5102 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1797,(R (R Z5665 u42 42) u48 48),Z1797,Z1797⟩,⟨(R u57 Z3033 57),(R Z6834 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4443 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1116,(R Z5225 u42 42),Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z5856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3390,(R (R Z7029 u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z518 u12 12),(R Z4715 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1378,(R (R Z5381 u42 42) u90 90),Z1378,Z1378⟩,⟨(R u109 Z2431 109),Z6222,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3613,(R Z7491 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R Z4997 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1601 u87 87),Z5515,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2674,(R Z6694 u116 116),Z2674,Z2674⟩,⟨Z3864,(R Z7721 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4263 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R Z5126 u84 84),Z943,Z943⟩,⟨Z1827,(R Z5692 u48 48),Z1827,Z1827⟩,⟨(R (R Z3118 u116 116) u128 128),Z6855,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4495,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5257,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z5994,Z2164,Z2164⟩,⟨Z3449,(R Z7168 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4921 u14 14) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5414 u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R Z6342 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,(R Z7530 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R Z5028 u14 14) u107 107),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨Z1646,(R (R Z5552 u48 48) u107 107),Z1646,Z1646⟩,⟨(R u126 Z2816 126),Z6749,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4055 u14 14),(R Z7750 u28 28),(R Z4055 u14 14),(R Z4055 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4300 u90 90) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z992 u28 28),(R (R Z5159 u84 84) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1859,(R (R Z5769 u42 42) u48 48),Z1859,Z1859⟩,⟨Z3257,(R (R Z6876 u104 104) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z389 1),(R Z4583 u42 42),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),(R Z5303 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨Z3515,(R Z7276 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4947 u14 14) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1499 u125 125),Z5448,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2605,(R Z6442 u116 116),Z2605,Z2605⟩,⟨Z3763,(R (R Z7592 u28 28) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5057 u84 84) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1698 65),(R Z5591 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6772,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R (R Z4095 u14 14) u48 48),(R (R Z7789 u104 104) u116 116),(R (R Z4095 u14 14) u48 48),(R (R Z4095 u14 14) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z875,(R (R (R Z5084 u84 84) u90 90) u117 117),Z875,Z875⟩,⟨(R Z1764 u102 102),(R (R Z5634 u48 48) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6812,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4403,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5198 u42 42) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z5810 u107 107),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z3359,(R Z6966 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z470 76),Z4676,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1358,(R (R Z5354 u90 90) u107 107),Z1358,Z1358⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6170,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3570,Z7416,Z3570,Z3570⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4981 u14 14) u42 42),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1579,Z5494,Z1579,Z1579⟩,⟨Z2657,Z6614,Z2657,Z2657⟩,⟨Z3830,Z7634,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4191 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5109 u84 84),Z917,Z917⟩,⟨(R Z1815 u107 107),(R Z5670 u42 42),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z3048 121),(R Z6841 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4452,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1123,(R Z5237 u42 42),Z1123,Z1123⟩,⟨(R u71 Z2022 71),(R Z5865 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3417,(R Z7066 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4904 u14 14) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1385,(R (R Z5389 u90 90) u107 107),Z1385,Z1385⟩,⟨(R u109 Z2443 109),(R Z6254 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3619,(R Z7502 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5012 u14 14) u42 42) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,(R Z5525 u48 48),Z1606,Z1606⟩,⟨Z2681,Z6718,Z2681,Z2681⟩,⟨Z3880,(R Z7733 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4275 u42 42) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R Z5132 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,(R Z5698 u117 117),Z1831,Z1831⟩,⟨(R u126 Z3204 126),Z6859,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4508,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R Z5275 u42 42),Z1182,Z1182⟩,⟨(R Z2185 u110 110),(R Z6010 u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3472,Z7203,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z586 76),(R Z4931 u14 14),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5427 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6366,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3696,(R Z7550 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z787,(R (R Z5040 u14 14) u48 48),Z787,Z787⟩,⟨(R Z1656 u128 128),(R Z5567 u48 48),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2838,Z6755,Z2838,Z2838⟩,⟨(R Z4063 u14 14),(R Z7755 u28 28),(R Z4063 u14 14),(R Z4063 u14 14)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4334 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1032,(R (R (R Z5174 u48 48) u84 84) u117 117),Z1032,Z1032⟩,⟨(R Z1868 u116 116),(R Z5774 u42 42),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6915 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4602 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R Z5317 u42 42) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6090,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3524,Z7287,Z3524,Z3524⟩⟩,⟨⟨(R Z625 u45 45),(R Z4954 u14 14),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u126 Z1541 126),(R (R Z5466 u42 42) u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2611,Z6478,Z2611,Z2611⟩,⟨Z3780,(R Z7596 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z814 1),(R Z5061 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5597,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2939 57),Z6786,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4104 u14 14),(R Z7801 u116 116),(R Z4104 u14 14),(R Z4104 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4154 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z5089 u84 84),Z882,Z882⟩,⟨Z1770,(R Z5639 u117 117),Z1770,Z1770⟩,⟨(R u57 Z3019 57),Z6817,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4415,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1103,(R Z5206 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z5841 u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3376,(R Z6992 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z481 76),Z4691,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1365 u28 28),(R Z5361 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6186,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3577,(R Z7446 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R Z704 u110 110),(R Z4986 u14 14),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1585,(R Z5499 u117 117),Z1585,Z1585⟩,⟨(R Z2661 u116 116),Z6642,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3840,(R (R Z7650 u28 28) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4228 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R Z5115 u84 84),Z924,Z924⟩,⟨Z1819,(R Z5675 u107 107),Z1819,Z1819⟩,⟨(R Z3069 u107 107),(R (R Z6846 u28 28) u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4474 u42 42),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1127,Z5242,Z1127,Z1127⟩,⟨(R u57 Z2097 57),Z5958,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3425,(R (R Z7135 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4911 u14 14) u42 42) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1390,(R (R Z5401 u48 48) u90 90),Z1390,Z1390⟩,⟨(R (R Z2503 u110 110) u128 128),Z6302,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3645,(R Z7507 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5017 u14 14) u42 42) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5530,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2691 u56 56),(R Z6726 u104 104),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3884,(R Z7737 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4287 u48 48) u90 90),Z88,Z88⟩,⟨Z974,(R Z5137 u84 84),Z974,Z974⟩,⟨Z1835,(R Z5704 u117 117),Z1835,Z1835⟩,⟨Z3211,(R Z6864 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4556 u42 42) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1196,(R Z5292 u48 48),Z1196,Z1196⟩,⟨Z2193,Z6030,Z2193,Z2193⟩,⟨Z3495,(R Z7236 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z590 76),(R Z4936 u14 14),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1479,(R Z5436 u48 48),Z1479,Z1479⟩,⟨Z2570,(R Z6382 u104 104),Z2570,Z2570⟩,⟨Z3725,(R Z7568 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u76 Z795 76),(R Z5045 u14 14),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1663 1),(R Z5573 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2850 u56 56),Z6760,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4071 u14 14),(R Z7763 u28 28),(R Z4071 u14 14),(R Z4071 u14 14)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4354 u117 117),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1046,(R (R Z5179 u84 84) u117 117),Z1046,Z1046⟩,⟨(R u38 Z1874 38),(R (R Z5779 u42 42) u117 117),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z3321,Z6925,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),(R Z4650 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R Z5326 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2282,Z6106,Z2282,Z2282⟩,⟨Z3530,Z7309,Z3530,Z3530⟩⟩,⟨⟨(R u109 Z632 109),(R Z4960 u14 14),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1553,(R Z5471 u42 42),Z1553,Z1553⟩,⟨Z2620,(R Z6538 u28 28),Z2620,Z2620⟩,⟨Z3787,(R Z7603 u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z840 65),(R Z5067 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R Z5612 u42 42),Z1740,Z1740⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6795,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4115 u14 14),(R Z7821 u116 116),(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29838 ok29838)
