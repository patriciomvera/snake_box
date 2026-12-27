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
private def s41861 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981870490002604060) (lf 7010483408616565243930) (lf 155653)) (node (lf 29139809902597) (lf 11543199788) (lf 29139809902597) (lf 29139809902597)) (node (lf 114912724082885) (lf 15301640264) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 1130507971483648042) (lf 2056437) (lf 2056437))) (node (node (lf 42334217805837) (lf 9060728938) (lf 6494019617145101828134) (lf 42334217805837)) (node (lf 130304007577741) (lf 105561572507700) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 14630764634) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 1130534363252768862) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161240211) (lf 864776898818342940) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 918834385984782390) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457348688) (lf 1130514566271811592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260709) (lf 8560181037701221892104) (lf 3260709) (lf 3260709))) (node (node (lf 15944730714125) (lf 105557411708968) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 786490) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 1130531059885998102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 8559964871516177481748) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 100064886702132) (lf 7674737332057157451802) (lf 1204363)) (node (lf 1324114369164148775) (lf 94565114216492) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 8707854109071898132620) (lf 981896877409255500) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958565) (lf 1130514568956166192) (lf 958565) (lf 958565))) (node (node (lf 647185) (lf 774704901304713244) (lf 8191246172719034187814) (lf 647185)) (node (lf 105564995944592) (lf 8053751860) (lf 105564995944592) (lf 105564995944592)) (node (lf 1108007568218308758) (lf 15301853284) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3416479) (lf 7674512142180183867400) (lf 3416479) (lf 3416479))) (node (node (lf 1237139) (lf 981870487116922908) (lf 1237139) (lf 1237139)) (node (lf 1432213954964701238) (lf 12214599734) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 57731139264581) (lf 1130496974353940492) (lf 57731139264581) (lf 57731139264581)) (node (lf 3260721) (lf 7231790286609372577804) (lf 3260721) (lf 3260721))) (node (node (lf 8117414157133615890572) (lf 125351037042728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468216364308684866) (lf 8456699962) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 61030211084331) (lf 1130534358689366042) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391845) (lf 828753600833699860) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 119856096297018) (lf 7305766425083811184672) (lf 4630683653)) (node (lf 57727112224777) (lf 94566456573996) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966989007) (lf 1026940568519524436) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161204) (lf 138003608961118) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5435957261) (lf 85770363109404) (lf 936856486981271620) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 15435874356) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 138000118751274) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 6272613635771236352008) (lf 3326221) (lf 3326221))) (node (node (lf 10805747849) (lf 1035913684256079900) (lf 10805747849) (lf 10805747849)) (node (lf 106115557105825) (lf 105558753935418) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074083391570215076) (lf 1130493676355878932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162431) (lf 8781343810401557757964) (lf 3162431) (lf 3162431))) (node (node (lf 1297071879269613584) (lf 125351037239336) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 57729259970569) (lf 981890278997311552) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 1130534359092019232) (lf 7315497005) (lf 7315497005)) (node (lf 3473779) (lf 8560226080294565445652) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1122313) (lf 1035947770391609434) (lf 7010528450110397169700) (lf 1122313)) (node (lf 26941055131685) (lf 119852807700532) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 8456585300) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056381) (lf 1130514570432561222) (lf 2056381) (lf 2056381))) (node (node (lf 14027202705) (lf 981870486714007580) (lf 8560181070686570725444) (lf 14027202705)) (node (lf 101717107859607) (lf 12214288438) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 1103472077786349576) (lf 6241755165) (lf 6241755165)) (node (lf 3162395) (lf 6494019600652427411464) (lf 3162395) (lf 3162395))) (node (node (lf 1270046982634954770) (lf 11543085096) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 6644359235) (lf 112158239719482) (lf 6644359235) (lf 6644359235)) (node (lf 135805726957799) (lf 1130491477466808342) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260743) (lf 882806691430170636) (lf 3260743) (lf 3260743))) (node (node (lf 6644129827) (lf 864785690750517292) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 112155823800392) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902862) (lf 1103478676869480486) (lf 16040902862) (lf 16040902862)) (node (lf 3473789) (lf 7674638250666331865110) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 85771236130844) (lf 6272631660065350516762) (lf 548883)) (node (lf 125905692565667) (lf 864785692898099244) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871749) (lf 8456585288) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056439) (lf 1130517867088445482) (lf 2056439) (lf 2056439))) (node (node (lf 9887797121271134814221) (lf 1106046) (lf 7674638259462424887334) (lf 9887797121271134814221)) (node (lf 8707709976289488486564) (lf 8456306740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726246480931749908) (lf 125352782102624) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105536) (lf 5682227753418909384712) (lf 2105536) (lf 2105536))) (node (node (lf 46732801187861) (lf 85770363273244) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 918834387998048310) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 1103509461182251016) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 8560226073697495678984) (lf 3260711) (lf 3260711))) (node (node (lf 10478164982626875817996) (lf 126450682773544) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 97926681079912863791333380) (lf 15301640250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 1130494776270176282) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 7010456383720266088468) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 9329000500) (lf 8560027928508030550048) (lf 1597587)) (node (lf 126455045701766) (lf 119858310889516) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 112158239883340) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 1103509463866605616) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 94568469331996) (lf 1044936280029069354) (lf 1302673)) (node (lf 1466419) (lf 14630469684) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 983146) (lf 51133398278219) (lf 51133398278219)) (node (lf 3383707) (lf 6272568599774962565128) (lf 3383707) (lf 3383707))) (node (node (lf 100615985488019) (lf 981870489130188828) (lf 100615985488019) (lf 100615985488019)) (node (lf 12886466718) (lf 125356540198966) (lf 12886466718) (lf 12886466718)) (node (lf 57731139018789) (lf 138001058463756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 8191020978444014092300) (lf 3424565) (lf 3424565))) (node (node (lf 14966595743) (lf 13690830888) (lf 14966595743) (lf 14966595743)) (node (lf 1468229558850871362) (lf 918839882737614912) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 61030076801067) (lf 1130500274231050272) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 7674638249566820237332) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074084997) (lf 9329164346) (lf 7674737335355692335136) (lf 11074084997)) (node (lf 1400875) (lf 864791188308672564) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 126450683084884) (lf 16040714443) (lf 16040714443)) (node (lf 1007723) (lf 1130512370872401982) (lf 1007723) (lf 1007723))) (node (node (lf 3288604689) (lf 819740899725983772) (lf 1044943977549987910) (lf 3288604689)) (node (lf 34638307680279) (lf 8456585268) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224362949183415074970) (lf 138001997799494) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 7305631303900850290696) (lf 3260687) (lf 3260687))) (node (node (lf 1220745) (lf 85770363551772) (lf 1220745) (lf 1220745)) (node (lf 7121298999747529801888) (lf 12885426234) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029942616103) (lf 134702523645972) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 7674566187574735667212) (lf 3350935) (lf 3350935))) (node (node (lf 10805829789) (lf 8456503336) (lf 10805829789) (lf 10805829789)) (node (lf 50033081294923) (lf 12885688384) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307430383788) (lf 1130500274499485732) (lf 130307430383788) (lf 130307430383788)) (node (lf 3408249) (lf 5903651740395191353366) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1188989885118226436) (lf 119855828156506) (lf 7674638258362913259556) (lf 1188989885118226436)) (node (lf 59926403964965) (lf 475188) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912791199888) (lf 1026940568519573594) (lf 114912791199888) (lf 114912791199888)) (node (lf 2105533) (lf 1130531063107223622) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 10469457948) (lf 8560289157077627813956) (lf 1812111379)) (node (lf 105015642742935) (lf 864791189650931766) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 1130496974085505032) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 7674638242969750470664) (lf 3293467) (lf 3293467))) (node (node (lf 120407194837147) (lf 105557411659816) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624713411) (lf 7114227770) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 1130500273559961622) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195211) (lf 1044936278015803404) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 94565113954348) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 13690830920) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1007735) (lf 1130507971215212582) (lf 1007735) (lf 1007735)) (node (lf 3383707) (lf 1044936278686892054) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 126453166161960) (lf 7305703371390492999706) (lf 1138821)) (node (lf 1026915284114751620) (lf 864785694911365164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301381) (lf 112156629172300) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 1130534359763107882) (lf 2056419) (lf 2056419))) (node (node (lf 112710479093893) (lf 864776894657396764) (lf 909828290939273254) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 112157300195380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827015) (lf 8053932128) (lf 1827015) (lf 1827015)) (node (lf 3219847) (lf 828739306377019400) (lf 3219847) (lf 3219847))) (node (node (lf 10537312389) (lf 918820093944234012) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 12214501430) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1103463281961631756) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 5682263784414951669772) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 105558753935400) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358017388738) (lf 15435874362) (lf 125358017388738) (lf 125358017388738)) (node (lf 66527500738601) (lf 1130507970409906202) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244383) (lf 6272613642368306118676) (lf 3244383) (lf 3244383)))) (node (node (node (lf 872488965) (lf 918834388870463542) (lf 7305676353091263610912) (lf 872488965)) (node (lf 26940786663461) (lf 125355869110316) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 126457528238156) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 138001461477438) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302663) (lf 864776894657495068) (lf 7305793455477668479024) (lf 1302663)) (node (lf 3557187603) (lf 7114326068) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905947) (lf 137997837049864) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 7674521149379438624776) (lf 3260681) (lf 3260681))) (node (node (lf 12416376981) (lf 10469769244) (lf 12416376981) (lf 12416376981)) (node (lf 35738356162593) (lf 126456051843126) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678058756990325784612) (lf 1130514566540247052) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359031) (lf 7674521151578461880332) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 7114227752) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 105559559405632) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261609002) (lf 1130511269347491872) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3211631) (lf 936849887495585812) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13221601413) (lf 9060728904) (lf 8560226086891635212320) (lf 13221601413)) (node (lf 1342130966025822242) (lf 100062672109620) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8781650092566125297862) (lf 8456503380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007725) (lf 1130531062570352702) (lf 1007725) (lf 1007725))) (node (node (lf 10805715085) (lf 8486322014807327686684) (lf 1044949475108126800) (lf 10805715085)) (node (lf 65425170161687) (lf 864791188308705334) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241869909) (lf 134705744666728) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 6272631650169745866760) (lf 3227925) (lf 3227925))) (node (node (lf 1515681) (lf 819749693805658152) (lf 1515681) (lf 1515681)) (node (lf 9445602264933327044768) (lf 7114129466) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 56631493189671) (lf 1130512368053829652) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506497) (lf 8560027917512914272268) (lf 3506497) (lf 3506497))) (node (node (lf 12953329821) (lf 126450951569448) (lf 12953329821) (lf 12953329821)) (node (lf 58829979623499) (lf 126456722931776) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 1130511269615927332) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506553) (lf 8560009908611962896406) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9731907717) (lf 9060679776) (lf 1044936279626416164) (lf 9731907717)) (node (lf 11068532859376786292772) (lf 105558753935412) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 125358956118106) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 1103509465611436106) (lf 1941725) (lf 1941725))) (node (node (lf 3422773267) (lf 864776895999770652) (lf 8781695128555888640080) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 864791191127326774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576312652513886286) (lf 134702523547656) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3522845) (lf 936849886690279432) (lf 3522845) (lf 3522845))) (node (node (lf 8043492070650799079562) (lf 8053489704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 119853210615866) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 1103489670912180246) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 7674737324360576057356) (lf 3178833) (lf 3178833))) (node (node (lf 12013887651) (lf 819749695013699628) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140427) (lf 125351037141064) (lf 51132727140427) (lf 51132727140427)) (node (lf 1007715) (lf 1130514568285077542) (lf 1007715) (lf 1007715)) (node (lf 3539327) (lf 7674737329858134196246) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138823) (lf 94567328546860) (lf 1044936278955327514) (lf 1138823)) (node (lf 30239321546787) (lf 8412634126500250615852) (lf 30239321546787) (lf 30239321546787)) (node (lf 130305886822541) (lf 112158239785036) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 1103489672657010736) (lf 1859763) (lf 1859763))) (node (node (lf 7526974222789667537028) (lf 85769020833820) (lf 1071957877524906022) (lf 7526974222789667537028)) (node (lf 1369121227708629008) (lf 119852807913524) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1630359) (lf 8456700000) (lf 1630359) (lf 1630359)) (node (lf 3285391) (lf 6272559592575707807752) (lf 3285391) (lf 3285391))) (node (node (lf 18656452626) (lf 1026906483659014172) (lf 18656452626) (lf 18656452626)) (node (lf 69823216705591) (lf 119858981978166) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 1130488178260787212) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 6272559594774731063308) (lf 3391789) (lf 3391789))) (node (node (lf 8117288054694580748428) (lf 105560230330408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026932878448541828) (lf 8053932090) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638249700) (lf 1130514567479771162) (lf 15638249700) (lf 15638249700)) (node (lf 3408225) (lf 8560009907512451268628) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 100064887128118) (lf 855785095008075808) (lf 1409392645)) (node (lf 57727649128487) (lf 1035922480349102124) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 13691191372) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 138002266783818) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 1026906483658752028) (lf 8560226095687728234544) (lf 1187857)) (node (lf 100067571941522) (lf 125351439925300) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584825608357357961242) (lf 137999045009434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 7674539163777948139528) (lf 3195149) (lf 3195149))) (node (node (lf 1319063) (lf 1026906485001322524) (lf 1319063) (lf 1319063)) (node (lf 106115691389105) (lf 100064014712886) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474179749) (lf 1130534357749841932) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 828747003226963980) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 1035947767908483112) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 12885590080) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742797) (lf 1130517866417356832) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 7674737328758622568468) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 9329000532) (lf 828753601907441700) (lf 1122439)) (node (lf 11544125578) (lf 105557411708980) (lf 11544125578) (lf 11544125578)) (node (lf 53331750363153) (lf 15435874388) (lf 53331750363153) (lf 53331750363153)) (node (lf 1711434936395595868) (lf 1103496271069052996) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456905) (lf 819740902544556060) (lf 7674728344649111994430) (lf 11879456905)) (node (lf 105015777091763) (lf 100062001053750) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321741) (lf 1130484879457419272) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 828753600028393480) (lf 3227927) (lf 3227927))) (node (node (lf 32437539397651) (lf 981879282806915112) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033730115) (lf 1026932871938015290) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 1103509461987557396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 8560054939110678544396) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 8456585256) (lf 2617548835) (lf 2617548835)) (node (lf 12175328513094859710530) (lf 105561572851776) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1648386740300070990) (lf 1130525563267301412) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3375485) (lf 8560027923010472411158) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1400971) (lf 126453166194790) (lf 8191246171619522560036) (lf 1400971)) (node (lf 130304007577771) (lf 1035933474257109044) (lf 130304007577771) (lf 130304007577771)) (node (lf 1794259) (lf 14630600794) (lf 1794259) (lf 1794259)) (node (lf 69826975227999) (lf 1103509466014089296) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12013707411) (lf 8486367050803601473564) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 12214403126) (lf 12886417590) (lf 12886417590)) (node (lf 14967070879) (lf 1103489669972656136) (lf 14967070879) (lf 14967070879)) (node (lf 3277089) (lf 7674728314962298044424) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 1026920777309929512) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 119855223881786) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1130514567211335702) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277139) (lf 8781587004781436207116) (lf 3277139) (lf 3277139))) (node (node (lf 55528088969251) (lf 864785690750566444) (lf 55528088969251) (lf 55528088969251)) (node (lf 42336231399437) (lf 14630469704) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 1130531060959739942) (lf 811059) (lf 811059)) (node (lf 819740903416971292) (lf 8560289131788860375062) (lf 819740903416971292) (lf 819740903416971292)))))) (node (node (node (node (node (lf 286725) (lf 85770967449628) (lf 7305631313796454940698) (lf 286725)) (node (lf 55528894308389) (lf 94566456180780) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301387) (lf 15435874376) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007267) (lf 1130511270018580522) (lf 2007267) (lf 2007267))) (node (node (lf 9887652997286160605188) (lf 9329164394) (lf 828755801064947750) (lf 9887652997286160605188)) (node (lf 103915460010125) (lf 6443040820) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995625029) (lf 125351439925344) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902529086) (lf 1103512766159634536) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7748434236364146507923) (lf 85768350007324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 8486421108292781178934) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457348640) (lf 1103496267042521096) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162407) (lf 7674755336560062316552) (lf 3162407) (lf 3162407))) (node (node (lf 51129237069837) (lf 5637619752) (lf 51129237069837) (lf 51129237069837)) (node (lf 55530505183301) (lf 8053850170) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 1130534358420930582) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 6125012668180596998164) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 112159514787892) (lf 6272631663363885400096) (lf 1335435)) (node (lf 1324114369164140578) (lf 11543412780) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8707854107422429315212) (lf 1026932871938179148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958549) (lf 1103496269726875696) (lf 958549) (lf 958549))) (node (node (lf 18120032272) (lf 7527046286976412385308) (lf 8560181054193896308774) (lf 18120032272)) (node (lf 12886352044) (lf 8456405044) (lf 12886352044) (lf 12886352044)) (node (lf 1794139) (lf 125352782266468) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 8559955857719852957704) (lf 3449251) (lf 3449251))) (node (node (lf 12282224791) (lf 8486484144393913319452) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 100063611977782) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930162520133) (lf 1103478675124649996) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309873) (lf 7305577262904345001996) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 589864) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106405347394) (lf 105559559307328) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 59930565173291) (lf 1130493677161185312) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457381) (lf 7305658332095684329492) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630814725) (lf 9329000506) (lf 7305793446681575456800) (lf 4630814725)) (node (lf 57727649128457) (lf 11543707692) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040730831) (lf 14630469716) (lf 16040730831) (lf 16040730831)) (node (lf 206716307144808) (lf 134705745166440) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 2214731785) (lf 819740897981153308) (lf 1044942878038360132) (lf 2214731785)) (node (lf 1387172460461588500) (lf 126451891093556) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956933029675210) (lf 138000521404464) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 6493974564656153624584) (lf 3162383) (lf 3162383))) (node (node (lf 12416458901) (lf 1035913684658733084) (lf 12416458901) (lf 12416458901)) (node (lf 106115288670369) (lf 981890277923356730) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074085041038983332) (lf 1130494775867523092) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244351) (lf 6272613637970259607564) (lf 3244351) (lf 3244351))) (node (node (lf 1297089471455658000) (lf 7114326056) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 57729796874249) (lf 119859653066816) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 1130494776941264932) (lf 15906676941) (lf 15906676941)) (node (lf 3506547) (lf 8781587009179482718228) (lf 3506547) (lf 3506547)))) (node (node (node (lf 40134925950981) (lf 119856096428122) (lf 8560054952304818077732) (lf 40134925950981)) (node (lf 26941055131661) (lf 6442926132) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027440332) (lf 983124) (lf 14027440332) (lf 14027440332)) (node (lf 2105589) (lf 1130517868967493702) (lf 2105589) (lf 2105589))) (node (node (lf 7674638256168252833928) (lf 85768349892636) (lf 8781541999571487998020) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 100063611666486) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853197) (lf 1130493675550572552) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 7010528434717234380808) (lf 3195163) (lf 3195163))) (node (node (lf 1270064574820999186) (lf 94566053412904) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 5570650179) (lf 112158642372666) (lf 5570650179) (lf 5570650179)) (node (lf 131407277777095) (lf 1130493676490096662) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293511) (lf 891813890684928012) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 94562832252972) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 981896874993221704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958094) (lf 1130500274633703462) (lf 1958094) (lf 1958094)) (node (lf 3506557) (lf 882806692101259286) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 112159246352424) (lf 828753601236353050) (lf 548899)) (node (lf 125905692565637) (lf 8412580083304722071596) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 983112) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 1130525563669954602) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 774704900767809564) (lf 855785095410728998) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 112155823800372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308438262509764628) (lf 15435874400) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3162371) (lf 5903588682303826657288) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122309) (lf 918820091528314908) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559213) (lf 100062001266742) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 1130531058946473992) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 8781587002582412951560) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875768844) (lf 7114014760) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 97926681115941660810297348) (lf 125352379449402) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500754985) (lf 1130496975293464602) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539291) (lf 7453178241490100633620) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597603) (lf 1138740) (lf 828753601639006240) (lf 1597603)) (node (lf 1035927981061849222) (lf 1026915279752134700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 112158642536524) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 1130531061630828592) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 774704906270769180) (lf 7674737340853250474026) (lf 1695889)) (node (lf 3691421747) (lf 119855223881780) (lf 3691421747) (lf 3691421747)) (node (lf 51133398278171) (lf 1032298) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178761) (lf 828744803935240200) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 1026906483659112476) (lf 12282159251) (lf 12282159251)) (node (lf 105565935550622) (lf 1026920778652483638) (lf 105565935550622) (lf 105565935550622)) (node (lf 59930162274341) (lf 1130507969470382092) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473717) (lf 8559955859918876213260) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 119852807913512) (lf 10671579287) (lf 10671579287)) (node (lf 15503777987) (lf 918839883542921280) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 134702523744288) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 855785094202769428) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221568645) (lf 1105992) (lf 8560181050895361425440) (lf 13221568645)) (node (lf 58827831877675) (lf 100060390408244) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 7114326100) (lf 14966972615) (lf 14966972615)) (node (lf 1007707) (lf 1130514569895690302) (lf 1007707) (lf 1007707))) (node (node (lf 5436088337) (lf 8043600157037493141532) (lf 936859785516154954) (lf 5436088337)) (node (lf 30239992635415) (lf 983092) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 138002266234954) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 7453205256490795139080) (lf 3293455) (lf 3293455))) (node (node (lf 1515669) (lf 10469965852) (lf 1515669) (lf 1515669)) (node (lf 9445602264933595545776) (lf 105561169854522) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273252903) (lf 138001058529300) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 8560009903114404757516) (lf 3375425) (lf 3375425))) (node (node (lf 106113677910173) (lf 15301640232) (lf 106113677910173) (lf 106113677910173)) (node (lf 58829174317131) (lf 105561572769856) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 134702523777060) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 7674539171474529533974) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205152083120300036) (lf 119856096591962) (lf 8560081973902582349860) (lf 9740205152083120300036)) (node (lf 26941055082509) (lf 8053538868) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027440272) (lf 14630518874) (lf 14027440272) (lf 14027440272)) (node (lf 2007277) (lf 1130534361642156102) (lf 2007277) (lf 2007277))) (node (node (lf 5570207763) (lf 85769960505372) (lf 8560226107782356140102) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 8043645207327418089526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 1103478674856214536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 882806691161735176) (lf 3391773) (lf 3391773))) (node (node (lf 120407060603027) (lf 5637570600) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 688186) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 134702523662358) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260747) (lf 7305793435686459179020) (lf 3260747) (lf 3260747))) (node (node (lf 11476983971) (lf 11543150636) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 112158642372680) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 1130511269750145062) (lf 974947) (lf 974947)) (node (lf 3408255) (lf 7305793441184017317910) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 9329000488) (lf 855785094605422618) (lf 1204357)) (node (lf 125355399856260) (lf 11543314476) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 1026932871938080844) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 134702523875376) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 85767544438812) (lf 936849888703545382) (lf 112711552835717)) (node (lf 1450033) (lf 13690830900) (lf 1450033) (lf 1450033)) (node (lf 2023647) (lf 8456585312) (lf 2023647) (lf 2023647)) (node (lf 3227907) (lf 7231754255613330292744) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 918820094346887196) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244535) (lf 100064014532662) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 666609718919331852) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 5903624713299868942348) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186389) (lf 981890277923356712) (lf 103914386186389) (lf 103914386186389)) (node (lf 112163408068740) (lf 126451891093562) (lf 112163408068740) (lf 112163408068740)) (node (lf 57731139051561) (lf 1130511268944838682) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277151) (lf 7010483405318030360596) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409359877) (lf 100064886947894) (lf 828759099197227040) (lf 1409359877)) (node (lf 22542605918217) (lf 1026915281094344748) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 1035940072937799756) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 134703329247300) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 85767544537116) (lf 7674728336952530599984) (lf 1695879)) (node (lf 3959873587) (lf 786484) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 137998105485324) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 8559964864919107715080) (lf 3293449) (lf 3293449))) (node (node (lf 1237141) (lf 85769960816668) (lf 1237141) (lf 1237141)) (node (lf 175926223028272) (lf 1035927978309894198) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474425541) (lf 1130517865075179532) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408183) (lf 8559964867118130970636) (lf 3408183) (lf 3408183))) (node (node (lf 14966579351) (lf 688168) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 1026926274868314176) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288167125515646877738) (lf 1103490771094913056) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3244399) (lf 1044936278552674324) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074183301) (lf 112159514853452) (lf 8781587015776552484896) (lf 11074183301)) (node (lf 1342130966965354539) (lf 12214255668) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1712209) (lf 15301640276) (lf 1712209) (lf 1712209)) (node (lf 1007709) (lf 1130534361105285182) (lf 1007709) (lf 1007709))) (node (node (lf 11879456909) (lf 819740901202378780) (lf 1044957171689521246) (lf 11879456909)) (node (lf 65424633159703) (lf 918834384642457654) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869901) (lf 138004682154094) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 828752500516749320) (lf 3277077) (lf 3277077))) (node (node (lf 1515657) (lf 94561892663336) (lf 1515657) (lf 1515657)) (node (lf 9445602263833815416992) (lf 589882) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 65428391780423) (lf 1130514567077117972) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522881) (lf 828753600296828940) (lf 3522881) (lf 3522881))) (node (node (lf 106113677893777) (lf 15435874344) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979639883) (lf 1035933475465379904) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291535) (lf 1130512369127571492) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539321) (lf 6272631657866327261206) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79174032212100) (lf 9060728928) (lf 7305766427282834440228) (lf 79174032212100)) (node (lf 11068532859376786243596) (lf 981890277923356724) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5704933443) (lf 1035947768177016922) (lf 5704933443) (lf 5704933443)) (node (lf 1941693) (lf 1130531063375659082) (lf 1941693) (lf 1941693))) (node (node (lf 5570256915) (lf 8043645193033766928412) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357932669026382) (lf 101164197568520) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178785) (lf 1044936277747367944) (lf 3178785) (lf 3178785))) (node (node (lf 981871590655615114) (lf 8456142888) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235342531) (lf 1035947767908483130) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 1130511268676403222) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 8560181039900245147660) (lf 3211601) (lf 3211601))) (node (node (lf 15235113123) (lf 8412535047308448284716) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162635) (lf 688200) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007699) (lf 1130517866820010022) (lf 1007699) (lf 1007699)) (node (lf 85771235426332) (lf 8560181045397803286550) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 1204359) (lf 819749699509993516) (lf 7305793443383040573466) (lf 1204359)) (node (lf 56628540153895) (lf 918828889097732140) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898132676) (lf 112158642438220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 1130511270421233712) (lf 1728691) (lf 1728691))) (node (node (lf 7527046280383705464964) (lf 10469310492) (lf 7305793449980110340134) (lf 7527046280383705464964)) (node (lf 1369129474381414416) (lf 6443139124) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14967005383) (lf 126459138850916) (lf 14967005383) (lf 14967005383)) (node (lf 3293443) (lf 828743704423596040) (lf 3293443) (lf 3293443))) (node (node (lf 18656706583) (lf 10469670940) (lf 18656706583) (lf 18656706583)) (node (lf 1432179870104240182) (lf 981884782781349942) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1035953273856082082) (lf 1130491476795719692) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457325) (lf 6493920523659648335884) (lf 3457325) (lf 3457325))) (node (node (lf 8117414157133615939732) (lf 12885426216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125358017388676) (lf 8456585274) (lf 125358017388676) (lf 125358017388676)) (node (lf 1908966) (lf 1130517866014703642) (lf 1908966) (lf 1908966)) (node (lf 3440993) (lf 7305649324896429572116) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 12214951990) (lf 891813892027105312) (lf 2483134469)) (node (lf 57727112241161) (lf 1035922480751755308) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449862223) (lf 13691240524) (lf 7449862223) (lf 7449862223)) (node (lf 2023607) (lf 134704134553680) (lf 2023607) (lf 2023607))) (node (node (lf 1140957193) (lf 85769020932124) (lf 882809992917844030) (lf 1140957193)) (node (lf 29140480991253) (lf 15301640244) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584816600607743361050) (lf 137999447662624) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 8559982879317617229832) (lf 3244301) (lf 3244301))) (node (node (lf 12416376969) (lf 1026906485403975708) (lf 12416376969) (lf 12416376969)) (node (lf 106115691389089) (lf 12214796342) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074085041039229124) (lf 1130485979774369812) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 7010456379322219577356) (lf 3391803) (lf 3391803))) (node (node (lf 35736342732817) (lf 119853881704488) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729259986953) (lf 105561170018368) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742765) (lf 1130525562998865952) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 8560181044298291658772) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1237127) (lf 1106004) (lf 7305658340891777351716) (lf 1237127)) (node (lf 94569476931722) (lf 4832313396) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553310987325458780586000) (lf 126451891093588) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105595) (lf 1130525565414785092) (lf 2105595) (lf 2105595))) (node (node (lf 14026940553) (lf 864776894657544220) (lf 7674737351848366751806) (lf 14026940553)) (node (lf 101717107957927) (lf 1026920777309962294) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 1130485978969063432) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 7231871349203642138632) (lf 3277079) (lf 3277079))) (node (node (lf 50029725442067) (lf 94564442800168) (lf 50029725442067) (lf 50029725442067)) (node (lf 5570601027) (lf 1035940071326974010) (lf 5570601027) (lf 5570601027)) (node (lf 131407277777123) (lf 1130531059751780372) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162439) (lf 828759097855049740) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 983080) (lf 2885984291) (lf 2885984291)) (node (lf 12175328519692063703115) (lf 12885884992) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 13503584176538450182222) (lf 1103509463061299236) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3391869) (lf 828753600967917590) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1663115) (lf 126452897923174) (lf 8560181053094384680996) (lf 1663115)) (node (lf 95119232770189) (lf 105560230330420) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 119854821359706) (lf 1728707) (lf 1728707)) (node (lf 69826975227967) (lf 1130534362313244752) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14161191059) (lf 864776897476165660) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115755) (lf 100064014434358) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610177917086) (lf 1130511267736879112) (lf 122610177917086) (lf 122610177917086)) (node (lf 3326241) (lf 8560172030501967134728) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 100062672109608) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 125351037239354) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1130517865746268182) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 8560289126291302236172) (lf 3375445) (lf 3375445))) (node (node (lf 55528894275619) (lf 918828887084318764) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388872717) (lf 119855223881800) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 1130534359494672422) (lf 679987) (lf 679987)) (node (lf 864776899690758172) (lf 6125039693076896153626) (lf 864776899690758172) (lf 864776899690758172)))))) (node (node (node (node (node (lf 548869) (lf 10470121500) (lf 7453205266386399789082) (lf 548869)) (node (lf 55528894341157) (lf 864785692092792876) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 126452293746760) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 1130512369530224682) (lf 2007251) (lf 2007251))) (node (node (lf 9887797112474236461060) (lf 1106040) (lf 828759099599880230) (lf 9887797112474236461060)) (node (lf 130303739076749) (lf 589876) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509879364) (lf 15301640288) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14093884496544902398014) (lf 1130534363923857512) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1220629) (lf 10469572636) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 918834386655871030) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457250336) (lf 1130517864806744072) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211559) (lf 8560199052099731406856) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 119852807700520) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 8456503354) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 1130491477735243802) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 6272586620770541846548) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 9328820276) (lf 7305649331493499338784) (lf 1597579)) (node (lf 127005875298467) (lf 8486484153190006341676) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898083468) (lf 112157300359244) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958517) (lf 1130517867491098672) (lf 958517) (lf 958517))) (node (node (lf 1187979) (lf 8043555121041219354652) (lf 8560226090190170095654) (lf 1187979)) (node (lf 11879678096) (lf 119853210615860) (lf 11879678096) (lf 11879678096)) (node (lf 52233044189259) (lf 15435907174) (lf 52233044189259) (lf 52233044189259)) (node (lf 3514795) (lf 5903633718300100444168) (lf 3514795) (lf 3514795))) (node (node (lf 1302679) (lf 981870487788011548) (lf 1302679) (lf 1302679)) (node (lf 105565935550622) (lf 100064014630966) (lf 105565935550622) (lf 105565935550622)) (node (lf 59930430971973) (lf 1130500272888872972) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375413) (lf 7453151215494289850380) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 112155823800360) (lf 10805829783) (lf 10805829783)) (node (lf 1468229558448218178) (lf 105560230395968) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 59930564976683) (lf 1130494776672829472) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506533) (lf 7674593213570546450452) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9463472261) (lf 1138746) (lf 7674728328156437577760) (lf 9463472261)) (node (lf 10920940892388331929636) (lf 11543756844) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198023) (lf 119854821228628) (lf 13893198023) (lf 13893198023)) (node (lf 2056315) (lf 138004682702958) (lf 2056315) (lf 2056315))) (node (node (lf 3288473609) (lf 7084369465202851627036) (lf 936857586492899398) (lf 3288473609)) (node (lf 1499191) (lf 868404) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 16845832309) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 828750301493461000) (lf 3211535) (lf 3211535))) (node (node (lf 1319061) (lf 10469851164) (lf 1319061) (lf 1319061)) (node (lf 141300197695665) (lf 105559559241786) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 1130496974890811412) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 7010483400919983849484) (lf 3277119) (lf 3277119))) (node (node (lf 10625756967207516209168) (lf 786472) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12101532530700077023300) (lf 981890280339488832) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906676909) (lf 1130496975964553252) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 8560289130689348747284) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926016521) (lf 14630838362) (lf 828759099465662500) (lf 40134926016521)) (node (lf 59926672416811) (lf 125351036928052) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912791199888) (lf 1032276) (lf 114912791199888) (lf 114912791199888)) (node (lf 2105581) (lf 1130525565549002822) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 1035913683047759900) (lf 7674755369545411149892) (lf 1204243)) (node (lf 105015642841255) (lf 100064014319670) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853149) (lf 1103473177297993736) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 828759097586614280) (lf 3244315) (lf 3244315))) (node (node (lf 1270064576834273307) (lf 94566456066088) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 6644392003) (lf 6443139130) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777063) (lf 1130494776001740822) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342663) (lf 909828289194442764) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 918828887084269612) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 112156629106760) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902862) (lf 134702523793446) (lf 16040902862) (lf 16040902862)) (node (lf 3539325) (lf 891813891356016662) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1161964990027153412) (lf 9060384808) (lf 7305658335394219212826) (lf 1161964990027153412)) (node (lf 94569074278532) (lf 864785693569187884) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849485) (lf 1032264) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 1103509463463952426) (lf 2023635) (lf 2023635))) (node (node (lf 112710479126669) (lf 85765396955164) (lf 882806693175001126) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 112156629106740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1827027) (lf 126451891093600) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 6272523563778688778248) (lf 3187075) (lf 3187075))) (node (node (lf 10182981046450943836164) (lf 918820092333621276) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559197) (lf 1026920777310175286) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 1130534357481406472) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 8560289124092278980616) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397525) (lf 475176) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311491) (lf 125352782102586) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273269289) (lf 1130500273828397082) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162463) (lf 7674539170375017906196) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7158066364012550996100) (lf 100064886734902) (lf 7305658338692754096160) (lf 7158066364012550996100)) (node (lf 126456052375686) (lf 11543511084) (lf 126456052375686) (lf 126456052375686)) (node (lf 6376005711) (lf 1026932872340865100) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 1130534360165761072) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 819740897712701468) (lf 936849889374634032) (lf 1302667)) (node (lf 3959857203) (lf 125351037239348) (lf 3959857203) (lf 3959857203)) (node (lf 51133398212635) (lf 8456700010) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 7231799291609604079624) (lf 3211529) (lf 3211529))) (node (node (lf 10805764245) (lf 1035913683048071196) (lf 10805764245) (lf 10805764245)) (node (lf 12819284126) (lf 1026920779055136822) (lf 12819284126) (lf 12819284126)) (node (lf 107598678076773038304280644) (lf 1130511268005314572) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 8781316788803793485836) (lf 3506485) (lf 3506485))) (node (node (lf 12819095707) (lf 6443139112) (lf 12819095707) (lf 12819095707)) (node (lf 15503843527) (lf 112163071557696) (lf 15503843527) (lf 15503843527)) (node (lf 58830516477995) (lf 138001058627616) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 882806691967041556) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000375941) (lf 1138760) (lf 8781541979780278698016) (lf 10000375941)) (node (lf 58827831861283) (lf 100062001020980) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714439) (lf 786516) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 1130517868430622782) (lf 1007675) (lf 1007675))) (node (node (lf 5436219409) (lf 819740900531290140) (lf 1044946176573243466) (lf 5436219409)) (node (lf 34638307581975) (lf 1032244) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 138002668888144) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 7674566185375712411656) (lf 3326223) (lf 3326223))) (node (node (lf 12416458889) (lf 10470015004) (lf 12416458889) (lf 12416458889)) (node (lf 9445602264933595545760) (lf 105561572507706) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808365639) (lf 1130507970007253012) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408193) (lf 6272631652368769122316) (lf 3408193) (lf 3408193))) (node (node (lf 12953329823) (lf 125352379449384) (lf 12953329823) (lf 12953329823)) (node (lf 50032947060803) (lf 125357211287616) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324327) (lf 138001058660388) (lf 69826438324327) (lf 69826438324327)) (node (lf 3449251) (lf 7305631311597431685142) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989886728839172) (lf 1106016) (lf 891813892295540772) (lf 1188989886728839172)) (node (lf 59926672416805) (lf 8456192052) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027423888) (lf 119854821277786) (lf 14027423888) (lf 14027423888)) (node (lf 2007261) (lf 1130517869235929162) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 85770363158556) (lf 8560289158177139441734) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 864791190456238134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701903) (lf 1130500272620437512) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440925) (lf 891813890416492552) (lf 3440925) (lf 3440925))) (node (node (lf 120407194820755) (lf 6442876968) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235326147) (lf 8053751866) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 138001058545686) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 7674728317161321299980) (lf 3293515) (lf 3293515))) (node (node (lf 12013854883) (lf 94566053478444) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 119852807913544) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 1103490771497566246) (lf 974931) (lf 974931)) (node (lf 3441023) (lf 7674728322658879438870) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 1138728) (lf 891813891624452122) (lf 1335429)) (node (lf 125355869642884) (lf 94566053642284) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510062301325) (lf 112157300260940) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056371) (lf 138001058758704) (lf 2056371) (lf 2056371))) (node (node (lf 112711552966797) (lf 85768349745180) (lf 999900283486847014) (lf 112711552966797)) (node (lf 35737416605737) (lf 112158239719476) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826967) (lf 983136) (lf 1826967) (lf 1826967)) (node (lf 3252619) (lf 7674476113383164837896) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 981870486714220572) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 8486484158687564480566) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 1130484879725854732) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 6051198665889813790732) (lf 3260715) (lf 3260715))) (node (node (lf 88521223348365) (lf 105559559241768) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 126452293746746) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500509225) (lf 1103490770692259866) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 7305631310497920057364) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 981884783653765174) (lf 7305703374689027883040) (lf 2483101701)) (node (lf 57727112241189) (lf 1026915281496997932) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 13691076684) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 134703463465030) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 981870486713958428) (lf 7674737344151785357360) (lf 1695903)) (node (lf 12282388643) (lf 8053850164) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 137998642356244) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 5903651732698609958920) (lf 3326217) (lf 3326217))) (node (node (lf 10805764233) (lf 85770363469852) (lf 10805764233) (lf 10805764233)) (node (lf 175926223028256) (lf 12214681654) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474425509) (lf 1130525561656688652) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424567) (lf 6125012663782550487052) (lf 3424567) (lf 3424567))) (node (node (lf 14966841503) (lf 8456405032) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 1035933474257272896) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1130512368859136032) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 7305793440084505690132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 981896878281670732) (lf 8560289137286418513952) (lf 13221666949)) (node (lf 1342130966965346338) (lf 100063611633716) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 53331750412361) (lf 125352379449428) (lf 53331750412361) (lf 53331750412361)) (node (lf 958573) (lf 1103490773510832196) (lf 958573) (lf 958573))) (node (node (lf 14026940557) (lf 100066027552796) (lf 1071984267011932264) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 100061195747382) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869853) (lf 1103458883646619656) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 7674584199774221926408) (lf 3162391) (lf 3162391))) (node (node (lf 828750302433935496) (lf 864785690750451752) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1597507) (lf 112155823800378) (lf 1597507) (lf 1597507)) (node (lf 65428391780391) (lf 1130517865612050452) (lf 65428391780391) (lf 65428391780391)) (node (lf 3547567) (lf 7674593209172499939340) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745649808) (lf 126452293746728) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829979607107) (lf 12885770304) (lf 58829979607107) (lf 58829979607107)) (node (lf 1648378493627318350) (lf 1130514568150859812) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3187075) (lf 7305649325995941199894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155211) (lf 125353654567012) (lf 7305793448880598712356) (lf 1155211)) (node (lf 97318390292645) (lf 105559559241780) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 126458467762266) (lf 5704933395) (lf 5704933395)) (node (lf 1810621) (lf 1130534361910591562) (lf 1810621) (lf 1810621))) (node (node (lf 10134659219) (lf 864776896805077020) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 864791192066850870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1576329145188302926) (lf 138001058430984) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3211553) (lf 7674701293364533772296) (lf 3211553) (lf 3211553))) (node (node (lf 981870491076804746) (lf 100059450884136) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161633475) (lf 119853881704506) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 1103490770423824406) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 8781541968785162420236) (lf 3244369) (lf 3244369))) (node (node (lf 1351717) (lf 819749697295401004) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1026940568519524424) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 1130525563401519142) (lf 1007667) (lf 1007667)) (node (lf 774704907143184412) (lf 7674755344256643710998) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1335431) (lf 94567328989228) (lf 7674728324857902694426) (lf 1335431)) (node (lf 1324087979945549858) (lf 112161729380396) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 8117504253868195217548) (lf 981896875395989580) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224480056518695862450) (lf 1103490772168654896) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046286980976582794) (lf 85769960357916) (lf 7674728331454972461094) (lf 7527046286980976582794)) (node (lf 1369129474381381648) (lf 125351037141044) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 16577716423) (lf 15301689444) (lf 16577716423) (lf 16577716423)) (node (lf 3318163) (lf 7231790284410349322248) (lf 3318163) (lf 3318163))) (node (node (lf 152835740327954) (lf 85769960718364) (lf 152835740327954) (lf 152835740327954)) (node (lf 1432213955031851066) (lf 1026920777310273590) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1876069) (lf 1130493675819008012) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 828743704692031500) (lf 3178801) (lf 3178801))) (node (node (lf 8117414157133615939724) (lf 112155286896680) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 983098) (lf 1630279) (lf 1630279)) (node (lf 1908964) (lf 1130525562596212762) (lf 1908964) (lf 1908964)) (node (lf 3490145) (lf 7674584206371291693076) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 112159514787898) (lf 936849888300892192) (lf 4630618117)) (node (lf 26940786647049) (lf 11543593004) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 112158642733132) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583272) (lf 138002669437008) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214731789) (lf 10469408796) (lf 1044939579503476798) (lf 2214731789)) (node (lf 1387172460461703204) (lf 125352379449396) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 137999716098084) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 6051252706886319079432) (lf 3260685) (lf 3260685))) (node (node (lf 1237129) (lf 1035913683316555804) (lf 1237129) (lf 1237129)) (node (lf 106115691323553) (lf 12214845494) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041039229092) (lf 1130488178797658132) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 7305604284502109274124) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293661) (lf 14630469672) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 105561572671552) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693645) (lf 1103509462792863776) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 8781541973183208931348) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1368199) (lf 1138772) (lf 7674593222366639472676) (lf 1368199)) (node (lf 11476942986) (lf 112155286782004) (lf 11476942986) (lf 11476942986)) (node (lf 12396576851988690042896) (lf 868436) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056429) (lf 1103509465208782916) (lf 2056429) (lf 2056429))) (node (node (lf 11879587985) (lf 918820090991296540) (lf 8560181067388035842110) (lf 11879587985)) (node (lf 105015777091751) (lf 1035927976698921014) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 1130488177992351752) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 7305658325498614562824) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 1035922479140667432) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 112157300195386) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 1130534358286712852) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211591) (lf 8560081960708442816524) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 1032232) (lf 2886000675) (lf 2886000675)) (node (lf 12175328519692063694914) (lf 12885934144) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040902862) (lf 1130534359360454692) (lf 16040902862) (lf 16040902862)) (node (lf 3416479) (lf 7305658333195195957270) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 1138794) (lf 8560199067492894195748) (lf 1155085)) (node (lf 97318390243469) (lf 12885426228) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 119855224012890) (lf 1728659) (lf 1728659)) (node (lf 69826975096895) (lf 1103509466953613406) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 918834385179476022) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690051105) (lf 1103490769484300296) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195173) (lf 7674737322161552801800) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 12214255656) (lf 18143888236557) (lf 18143888236557)) (node (lf 42336097181763) (lf 126450683084858) (lf 42336097181763) (lf 42336097181763)) (node (lf 9076870068535266394278) (lf 1130525562327777302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 5682272796012252938260) (lf 3391829) (lf 3391829))) (node (node (lf 29140078370853) (lf 981879282807029804) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928820162573) (lf 786504) (lf 59928820162573) (lf 59928820162573)) (node (lf 111830139851395718072385586) (lf 1130500274902138922) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85770967351324) (lf 6272613645666841002010) (lf 85770967351324) (lf 85770967351324)))))) (node (node (node (node (node (lf 286739) (lf 85770967646236) (lf 8781370839695903424538) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8043645201829859950636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793849541) (lf 868424) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007219) (lf 1130514568553513002) (lf 2007219) (lf 2007219))) (node (node (lf 9887797121270329483268) (lf 1138808) (lf 7305703377987562766374) (lf 9887797121270329483268)) (node (lf 6936768500368374268044) (lf 8053653556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308438262509879316) (lf 125352379449440) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14093884496544365527102) (lf 5460866824533992112136) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 46732801122323) (lf 85769960620060) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957843482) (lf 112162400469046) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401323032608) (lf 1130525561388253192) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3227943) (lf 8191291192222633558024) (lf 3227943) (lf 3227943))) (node (node (lf 10478164982626875818004) (lf 6442926120) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 55531042086981) (lf 125351439925306) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 1130493676758532122) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391835) (lf 828747003763834900) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 119856096297012) (lf 7674584212968361459744) (lf 1335443)) (node (lf 100066766635142) (lf 981879283881033772) (lf 100066766635142) (lf 100066766635142)) (node (lf 1695823) (lf 13690994764) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 1130525564072607792) (lf 2007269) (lf 2007269))) (node (node (lf 1187975) (lf 8412490002516081475612) (lf 8560081977201117233194) (lf 1187975)) (node (lf 12886352016) (lf 119853881704500) (lf 12886352016) (lf 12886352016)) (node (lf 52233044189211) (lf 15436021862) (lf 52233044189211) (lf 52233044189211)) (node (lf 3547567) (lf 6124994647185017716744) (lf 3547567) (lf 3547567))) (node (node (lf 1499287) (lf 119857237147676) (lf 1499287) (lf 1499287)) (node (lf 12886466742) (lf 1026920777712959542) (lf 12886466742) (lf 12886466742)) (node (lf 59930430971941) (lf 134702523580428) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391797) (lf 7674512144379207122956) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 112156629106728) (lf 12819112095) (lf 12819112095)) (node (lf 1468229558850879559) (lf 12885491776) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 61030076801099) (lf 1130496975696117792) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457383) (lf 8781397857995132813332) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 9060728890) (lf 8560172043696106668064) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 100059450884148) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14966972619) (lf 125351037239380) (lf 14966972619) (lf 14966972619)) (node (lf 1040507) (lf 1130511271360757822) (lf 1040507) (lf 1040507))) (node (node (lf 5435957257) (lf 7527091322972686172188) (lf 999907981276201030) (lf 5435957257)) (node (lf 34638307680295) (lf 8053932084) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029609626) (lf 138001460928574) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 7231844327605877866504) (lf 3244303) (lf 3244303))) (node (node (lf 12416360585) (lf 85769960898588) (lf 12416360585) (lf 12416360585)) (node (lf 141300197630113) (lf 105560230330426) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616135) (lf 1130500273425743892) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 7305631306099873546252) (lf 3309887) (lf 3309887))) (node (node (lf 1297089473536073744) (lf 8053850152) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 1663051) (lf 1026926274868412480) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 1103478676735262756) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 8781695095570539806740) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188972292932182020) (lf 14630871130) (lf 7305703376888051138596) (lf 1188972292932182020)) (node (lf 24741897609229) (lf 7114014772) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912791199888) (lf 8456699988) (lf 114912791199888) (lf 114912791199888)) (node (lf 2105565) (lf 1103509465343000646) (lf 2105565) (lf 2105565))) (node (node (lf 1543675923) (lf 85769020981276) (lf 8560226106682844512324) (lf 1543675923)) (node (lf 100617327796375) (lf 7527136373262611120182) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 1130494775062216712) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 7231916385199915925512) (lf 3277083) (lf 3277083))) (node (node (lf 1270064576834265106) (lf 100059182432296) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 13356277955) (lf 125351037141050) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 1130496975025029142) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457353) (lf 936849886958714892) (lf 3457353) (lf 3457353))) (node (node (lf 12013838499) (lf 94564442865708) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 1026932871938015304) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040902862) (lf 138001058676774) (lf 16040902862) (lf 16040902862)) (node (lf 3359103) (lf 936849887629803542) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 9060483112) (lf 6494019610548032061466) (lf 1106053)) (node (lf 125355869642914) (lf 105564659515436) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871693) (lf 981896874993287244) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 1130531061228175402) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 85765799608348) (lf 891813892429758502) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 1026932871938015284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728711) (lf 868448) (lf 1728711) (lf 1728711)) (node (lf 3195139) (lf 6493884492663606050824) (lf 3195139) (lf 3195139))) (node (node (lf 10537312403) (lf 112160655638556) (lf 10537312403) (lf 10537312403)) (node (lf 12684992669) (lf 100062672355382) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 666609718516678668) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 5534689831825006821388) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397517) (lf 8456192040) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311429) (lf 126450951569466) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500738633) (lf 138001058578458) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211615) (lf 8781343814799604269076) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1089541) (lf 864791193341919286) (lf 7674593220167616217120) (lf 1089541)) (node (lf 1035927981061849222) (lf 1026915280154820652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 125358016593996) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 134702926594110) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 85765799706652) (lf 1044936280431722544) (lf 1695883)) (node (lf 3557187619) (lf 126450683084852) (lf 3557187619) (lf 3557187619)) (node (lf 52232909905995) (lf 1032312) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 7305586267904576503816) (lf 3227913) (lf 3227913))) (node (node (lf 10134659209) (lf 85769021292572) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 1035927976967716918) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304280612) (lf 1130512367516958732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 5682272791614206427148) (lf 3522869) (lf 3522869))) (node (node (lf 14966579355) (lf 125351037141032) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 918839885153534016) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609034) (lf 1130507970812559392) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539307) (lf 891813891221798932) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074117765) (lf 9060679752) (lf 7674755349754201849888) (lf 11074117765)) (node (lf 1342104577746755618) (lf 1026920777309929524) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 16040845519) (lf 8053850196) (lf 16040845519) (lf 16040845519)) (node (lf 2056411) (lf 1130525565012131902) (lf 2056411) (lf 2056411))) (node (node (lf 9731940489) (lf 8412535038512355262492) (lf 999913478834339920) (lf 9731940489)) (node (lf 65425170161703) (lf 8456699956) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321755) (lf 138003608412254) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 8560009900915381501960) (lf 3195157) (lf 3195157))) (node (node (lf 1319049) (lf 85770363666460) (lf 1319049) (lf 1319049)) (node (lf 9445602264933595480224) (lf 119852807815226) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808365607) (lf 1130511268542185492) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440961) (lf 7674584201973245181964) (lf 3440961) (lf 3440961))) (node (node (lf 10805813393) (lf 125352782102568) (lf 10805813393) (lf 10805813393)) (node (lf 58829040083011) (lf 1026926276210622528) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076833871) (lf 1130507971080994852) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473785) (lf 7674566193072293806102) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1188989886728896521) (lf 1138784) (lf 936849888569327652) (lf 1188989886728896521)) (node (lf 59926403915789) (lf 918839882200645684) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 119855223930970) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 1130525565817438282) (lf 2007229) (lf 2007229))) (node (node (lf 5570224147) (lf 7527136358968959959068) (lf 8560289163674697580624) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 8412580088802280210486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451407) (lf 101164197519368) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 909828288926007304) (lf 3490077) (lf 3490077))) (node (node (lf 711654513434574986) (lf 426024) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624729795) (lf 8456405050) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 1130507970141470742) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391821) (lf 8560172032700990390284) (lf 3391821) (lf 3391821))) (node (node (lf 15235080355) (lf 94566456131628) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 6443139144) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 1130512369261789222) (lf 974899) (lf 974899)) (node (lf 3506559) (lf 8560172038198548529174) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 9060679720) (lf 936849887898239002) (lf 1597573)) (node (lf 1368103) (lf 918828887621337132) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 13690896460) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 1130507971886301232) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 1026906483658653724) (lf 1044936279760633894) (lf 6346382602072256233604)) (node (lf 11215908654132547092496) (lf 112158642372660) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023623) (lf 1032288) (lf 2023623) (lf 2023623)) (node (lf 3260675) (lf 5903624711100845686792) (lf 3260675) (lf 3260675))) (node (node (lf 152835740327954) (lf 85768350105628) (lf 152835740327954) (lf 152835740327954)) (node (lf 69823350956087) (lf 981884781439172662) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 1130485979237498892) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867))) (node (node (lf 6936696433977169445004) (lf 1026926274868150312) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125357547602052) (lf 868410) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638249700) (lf 1130512368456482842) (lf 15638249700) (lf 15638249700)) (node (lf 3342687) (lf 7674566191972782178324) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630585349) (lf 100064618692662) (lf 7674638256163890004000) (lf 4630585349)) (node (lf 26940786663433) (lf 126455380754476) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 112158642618444) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 138001998348358) (lf 2023655) (lf 2023655))) (node (node (lf 927828394321723526) (lf 85768349843484) (lf 8560181059691454447664) (lf 927828394321723526)) (node (lf 12282388627) (lf 8456503348) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 137998776573974) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 7305604282303086018568) (lf 3178765) (lf 3178765))) (node (node (lf 12416458903) (lf 125354795368476) (lf 12416458903) (lf 12416458903)) (node (lf 175926222913568) (lf 100063612059702) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909316706469) (lf 1103509461450686476) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 6272586616372495335436) (lf 3522871) (lf 3522871))) (node (node (lf 8191210140627843104918) (lf 119853210615848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874311) (lf 105560230494272) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742821) (lf 1130514567882424352) (lf 7315742821) (lf 7315742821)) (node (lf 3309935) (lf 7674728321559367811092) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 112159515033676) (lf 6272640672762163413028) (lf 13221798021)) (node (lf 94569476931722) (lf 100064014286900) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750395977) (lf 125352782102612) (lf 53331750395977) (lf 53331750395977)) (node (lf 893021) (lf 1130512371275055172) (lf 893021) (lf 893021))) (node (node (lf 10805715081) (lf 819740902141902876) (lf 7305793463174249873470) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 981884780365168694) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321749) (lf 1130480481410842632) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 6272640657369000624136) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 918828887084204072) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 981896874993221690) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1130525562193559572) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 828755799320117260) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 868392) (lf 1335331) (lf 1335331)) (node (lf 12175256455500821782594) (lf 105561170198592) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1648386740300103758) (lf 1130517866685792292) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3219847) (lf 7674584207470803320854) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1269899) (lf 15301959780) (lf 7674737337554715590692) (lf 1269899)) (node (lf 97318390292621) (lf 1026926274868150324) (lf 97318390292621) (lf 97318390292621)) (node (lf 12470404363979179180050) (lf 1035947769519194202) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 9445858999802391134396) (lf 1130525566220091472) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10403094675) (lf 8412580074508629049372) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 864791192469504054) (lf 12953526455) (lf 12953526455)) (node (lf 14967070927) (lf 1130507969201946632) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 7305793433487435923464) (lf 3244321) (lf 3244321))) (node (node (lf 981871590588432522) (lf 100060390408232) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 14630469690) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 1130512368188047382) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 8560226075896518934540) (lf 3342673) (lf 3342673))) (node (node (lf 29139809902627) (lf 100067101294636) (lf 29139809902627) (lf 29139809902627)) (node (lf 59928551710789) (lf 119853881704520) (lf 59928551710789) (lf 59928551710789)) (node (lf 811091) (lf 1103509463195516966) (lf 811091) (lf 811091)) (node (lf 85771235524636) (lf 8560226081394077073430) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1597575) (lf 11543863340) (lf 7453376403172240179226) (lf 1597575)) (node (lf 1324114368224616482) (lf 1026915279752036396) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8707800064226900869260) (lf 119860458373196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 991349) (lf 1130512369932877872) (lf 991349) (lf 991349))) (node (node (lf 7527046286980775231620) (lf 85770363011100) (lf 7674737338654227218470) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 688180) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966907031) (lf 15301804132) (lf 14966907031) (lf 14966907031)) (node (lf 3350935) (lf 7305577260705321746440) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 85770363371548) (lf 12282159251) (lf 12282159251)) (node (lf 1432213955031851062) (lf 100062672453686) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 59930430972003) (lf 1130494775330652172) (lf 59930430972003) (lf 59930430972003)) (node (lf 3244337) (lf 7010429357724455305228) (lf 3244337) (lf 3244337))) (node (node (lf 8117414155484147122316) (lf 5637734440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630151028807) (lf 1032250) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030211084363) (lf 1130531060154433562) (lf 61030211084363) (lf 61030211084363)) (node (lf 3514795) (lf 8560027921910960783380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 119855827861562) (lf 1044936279357980704) (lf 2483200005)) (node (lf 57727649128485) (lf 94566053920812) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448519) (lf 119853210615892) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583272) (lf 134705074077790) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473613) (lf 85769960456220) (lf 891820490707484740) (lf 3288473613)) (node (lf 1387172460461703188) (lf 125352782102580) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 137999850315814) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 6125039683181291503624) (lf 3293453) (lf 3293453))) (node (node (lf 1515671) (lf 126454307012636) (lf 1515671) (lf 1515671)) (node (lf 106115557171377) (lf 100064014827574) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003056068993060733092) (lf 1130491477332590612) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 7453178237092054122508) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293649) (lf 119855223881768) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120437257) (lf 981890278326222912) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 1130531060557086752) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 7674755343157132083220) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1630343) (lf 1035947770123173978) (lf 6494019616045590200356) (lf 1630343)) (node (lf 1417261) (lf 5637619764) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 8053932116) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056413) (lf 1130534361507938372) (lf 2056413) (lf 2056413))) (node (node (lf 14027071633) (lf 85767544586268) (lf 7674737355146901635140) (lf 14027071633)) (node (lf 105015777091735) (lf 100062672142390) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820701) (lf 1130491476527284232) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 7674593206973476683784) (lf 3326231) (lf 3326231))) (node (node (lf 50031738707987) (lf 94565113888808) (lf 50031738707987) (lf 50031738707987)) (node (lf 5570617411) (lf 13690830906) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643239) (lf 1130488178931875862) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227975) (lf 855785093665898508) (lf 3227975) (lf 3227975))) (node (node (lf 3422904355) (lf 819749693805723692) (lf 3422904355) (lf 3422904355)) (node (lf 120410416455883) (lf 105561572966464) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958118) (lf 1130496976098770982) (lf 1958118) (lf 1958118)) (node (lf 3441021) (lf 7674593214670058078230) (lf 3441021) (lf 3441021)))) (node (node (node (lf 24740152582149) (lf 9329115242) (lf 8560226089090658467876) (lf 24740152582149)) (node (lf 130304007577765) (lf 105561169854516) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 14630715482) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 1130531064717836382) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 864776898415689756) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 8043699250522946633782) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 1130512367248523272) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 8191246156226359771144) (lf 3227941) (lf 3227941))) (node (node (lf 51129505521691) (lf 100064014286888) (lf 51129505521691) (lf 51129505521691)) (node (lf 46734143692867) (lf 7114326074) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076843046387410583718) (lf 1103509462121775126) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 7674521155976508391444) (lf 3424597) (lf 3424597))) (node (node (lf 55528357437477) (lf 94565114003500) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344827939109294114897932) (lf 8456503368) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023669) (lf 138001058709546) (lf 2023669) (lf 2023669)) (node (lf 85771235786780) (lf 828750302701420570) (lf 85771235786780) (lf 85771235786780)))))))
set_option maxRecDepth 524288 in
private def p41861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x382c7038737819203b421d91f68b1b198432e858d239601d439b91ad24160a24906c1eb04b9482e8d691ed1c8948260ed8413080a397c73a804306b20032903c5450751481619781c0a3db0ce416e8326a35b1cdc6ee91cb23da37ec8d682331a1a480e02c91ff808a01ca8d6c7371bba37ec0ec91cb00ea47b48ff8e2d240646b41968329058a0ce410e87070f8a473436380b7084e028a8d6c58d239609dc70881b51d02463405186c70d2a1c1c8c182c52359480e8e591ff1c5a0cf46e080c30196343473d8045222146b68d68326a4031c2434cc6990db6045a8ffc7371bba37ec0ec858d04be198432e8293051247fc8d880c91b8246ec72251ffa39601d412e801d23da109c8c680b7036a3a028d8c0a323321b1c1978695064e1c1c162821c8e6f472c2c6827d1c5a1cdc0da81b1035a069c7408d831b4237048c680c9239146be19782c5064d45c68d88702842b193c8c991991cf6463410a4737a396163413e8e2d23fe34348d79171046e1cdc6fd5171a39646bc162858d04f63844900868d0daa1c0c8c18dfb05d2360c8b88116a403472c2c6827d1c5a47fc68680c504be1c7414b832f065147e60c791d0a35f47e46e091af064d47fe8fc8dc1029a39128fec68d0daa046289dc297227608728fdc7d50e0547e60dc91cb0b1a09f4330865b065a0ca417b8352a39734e42c691f5067a370405e91cb0b1a47d48d68328a3ef12cc8ef51f58cc219748f9c28d052247be03c91eea3db1634330865d014a02a4194829f23da0a348f8c29123df079412e51ed8b1a02a4194829f1c5a0cbc8c0825f0cc2196c06a80d1019e39ec1a98d0d05ba37ec11b9192a3d7193c89f840b080a39ac72f8e7b06ae0ec48f251e9888e13ea8f3c7d50eb5479621580a30d8e478e34a875f074147863eb86c4a3bf058c8eec6e323b71a443b5c6c501450cf60d3833d065116362c68e448dcf1b9c3da876aa3b31bcc0e151d781da47128bdc6610cb645ea8eac329016e0cbc21391d38382028c8ca86f2a3a3193c8e7c07702e546468c8817d00ea34e28e6c6150c12016c02e82f1231116368dd858d1c5a0ce419480a9054146f634686ab00cd46ee0d3833b065116368d58e110b1a09846ee82631a72013c03a864f1b82470468691bd02f2025c054918102e60b1416f82dd1b42360c6fd80ed03ba46ea8dec0c9237a472e0da81b1035a3a046c18da1231a472607691c78146471636391c38d2a1b6408c51bd865a0ca416e832f237a37ea8e0c04f00ea198432f80cf041a025c0138147033646fe0d6916ca37b08dc06481c10df21a64390829ca37708dc8dcc117043a46de36d87b50e1146d608b806723671b548d8c7d50d551b3e3eb86cea35f0cec72251ad867239128d5c07904b146a620283e6a2e303940769170a34f1a7438551a5a27e12828d1c14d1a191ea63ee87a8a3431c2c051869d0d95466e327919a842b443c740420f841e005410a519f85be0cec193519d80ee466a8c1c1dd043916362c691892305466e07e8176a3330a5c8cbc0a30e3a46563ea86c2a327193c06682970e3a1a3436180a3085210ac8c5519182f205ec0be8d5d1a72463e0268096a31b193c21b8433231739ac89f8e74a31302c419651838b1a0c9c19681b51d02460c68691851c8a0ce47168237047a37ec8c3d17d1bb94616327896512b213ac4ad518382a639128c0c0a9065945fe02e917d83c6089a2c6c58d1486160c3228311147229128bdc0d922f30d4c19451778cba184430080490096150251cc62b0d06285687e863c8b1b16345098e850b2a25822c6c6111d0a182450a89630b1a28e439b857ca2eb005c015820ca2e7012c8885171a2da36828b7c6830d531f9c35487d98fb219628b6c64f22d701dc0bb50ff8c5643fa39bc2dd1c891a9e3538736a2d30c1439c873b0d521a8439287c70e660af431f823505a945468a88738a2cf07b40f7861c811b0c34273808c8d4b1a943e85165824e0bc28b1c15d030d45863159156a297452c39c515f8f9245763ee87268d471f2c351874f0665456e0f4802c8e971aa43a551598c661a12398c7e90e61455e3238684a2ab1ca419a86a30e9d454e3f391518fd21c928a7c2bf225b19648968728a29b187c32047bf8f7e17f23bfc7cd0efd1dee3bd87858fd21e128a5c7e90f8d4526351873505ad451e37681d38f9a1ca2046c1d3011a06728a2c50108db1f2c3e6879a88c7118c055846ca28718cc18b82d4a283004c0148392a2370dbc88d513f80f611141b783eaa27b0a6489dc7030faa1c723a0c7d50e8144e602f8637075d44de3b091358f6a1b6a899c05f088a44c61d7855d0ace1872897c0af016600b2896c7cd0fbd07a60f381e90c3944ae22780b6a25310a422f478d8faa1e32893c44108d5449606c8072a2470164039512181ba447e1a182a6a23b1f543b8511b80f611141f151199a0212cc683510b80f60da48855117887e445602f8367075d444e21f846aa223016406d8072a21f06a4886c44109f5442e200843d07c5442632c83330fb61f743a6510789ce0c3c33b44b789a6192c1e885b9096e19643c291058fd21f6212bc1eb04ad440e30f863f0a5e44063e487a18fba1e8287fc63f0d0643f63e390fb8fd21f9a87cc61f0b2a190a87bc61f0c5e190287ac5bb13ad43ce32682b306260c0a31ec61f0c79) (ReplayFast.packedGroup 6 0x16ac6f852b18c9e10d421c92af9be244fc6f752ad818a4aae0a68ce6a543039407692a0a55303340515151857a454418252a78fd21ce2952c5490aae39a2951c0c5017e486c8d48cd6a54346fc6c4529f8c9e01ec89f83e71a5e1014731529d8192031466f529b8c4a0af494cd15f0c7d4a5e8d580c9018a369c94ac14d19d14a4e1308d1ca52300cc033528f8e4e0af2946c6150c12069c8dd82f106594a2e6f885571cc14a263eb86b8a50f0b148c152858c9e36246cc8557227e365a882c5fd0cb244143dd46a98d521a12941ce63093e39da940c0d524ff013c04b527da4d249b293dc6c70d2a1c1c1109279858a0cb293bc1dd249a094438292758fae1c428fbd1f70e0d44f66f88d01249a031489e527382fa49c6051808524df1b0c3ea86b6a4db01d40228096a4d7193c63a8b9102ba24fa934c6610cbe04d4097c12f0335499e330865f008a011c0cf51a9887a46a2932c43508723982931c7650d3f028c34f86cca4c31a5492fc6c70145497690d8e0519d210e492dc0a30d861b1c34686950d561d7c910d22100d5496605183a30d8e495e3e2875ea4ab1c8c14c469d8d3a10bc6528b910496494e8cb8298a4a31a3436180a28d3b37cc731924d08721c2c34e8763074d493e0eb825ca49b077410f524b9c3e49262ab9242a35301d432791a8a48f092c5c852458cc2196c30a860905e20d4c193524386ba0ea2920c557074548fe013825ca47b08748c181d704ba37f291dd1f91b5148e63278435087248de710913f1c3d48d62d5835d09660f728cdc0772335207613180bf23311cde89f8e648d431a848fa91ab0b1a1cdc40e8dfea2f3193c217843b1c12443c70549d981ca03b48df8d8a903b163435087370cc2196c4ec881d06a60c9c19482c505d206d40d69178a467365c89f8d98903b27642c686a10e6e47d40d38329065a0b14174881d1a5148b64eb824b131948960338001022d486602491229c2b03342179222903b20746b64a2792be25942e89198903b017451380ed10393746912842f1a09207605f8263103a374405b84272455374632780ab09f639045228a2909d628b240ec07b103a16ac71c4a279b1e07448e849d98b1a1a8439b8e14914b01ec21e80b68e6f47d48d5805d0cc2197c32782dd23760cb411380ad016a06d40d6802b03ae078c0ce83eb0e6e27646d48d8d1a4a37246fe8e271c4205f42598267114927664ec8dd1144e09841318d1c9ba336dc6cc92191cdd2766330865f033a193c6908dc51b16369c7038e0b04d605f425988a48e6f06c405691ab1ba2359a350c05d0d42078c39b858d0cc2196c4ec81b5036206b40d38353064e0b149165231a44e028a917c7c50db12f465ee8bd50b9a2f42916ce1522f335b46d68d8f01da032408b9179244f1b648fbc7c50d8d27664ec86a103c6013c03a805d06520cb405b832f05d247dc12f82291c2a109c02e86110c12489c2bd843f00e64892913c05d0ad601cc913522b81461b1c914c6950db20472913c4270c26182491284410941489690d922381461b2c14d87238d3a1c8a910c0050745487e2d58d78a43703340628d04a3ef078c373c04f04191a8603a920d00ba198432e865b0c2a184c14486a10dce0ca4196832f05ba0ba44ec8353016e47e48fb81950206486c70a842700ea184c3089199019a031471e8cf5008a10f421f809b225e104c1bc521b9c2a486c6e6419580ea06548c7521b84c237fa905c7d50da947de19682dd241601148fb46e78d4201742c680a9036a06c40d681a724361b9c11382dd23fe472a90ec20313d5486e6e48d631b0e368c6ec92198192483e21d91c88dcf163403a920d0d421b9c0d381ad036206d405486610cba0a24327920f1b5236346b48e270876485c6768045013647240658e25080a38842d584b31375485e01a92158186484e0339211814646568ca86aaa41f163403a920d0d421b9c0ed81a7035a06d405a86610cba0a2402e82610e6e483c03a864f019203345138db9235236da907c2990e3a1a3436191799c8210ec051497b80ba1cde16e82268dcf017411382dd1bfd1a86330865d00ea4834144858d0cbe193c00a8027005646fc350920b015202d40da81a70136025c1f5819b07da05e437381b112f51b9e01391bf03ae198432e920d051245e439b920f1b1a389c71080ed087612cc2d583db0dce058a907c23d04c2289c71c81471a01289e32784350b56289c12887110d221b1405180c91b0a12cc6dd47379b92361c6d18dd90e6e3752905c6610cba01d490682890cb60ca419682dd13b20d4c0e88096a3ef37348e5ce15047a33d28bcc6610cba48341448dd1065a0b741748d6c9ba3009c8df802b0c9e02d40da81b107d635a46b18d5f1af235f413085ab0966289a4bdd1cb1acd1a86330865d00ea4834144858d0d420b74112895d13ae25ec6ff49d98cc2196c05480d122f126266e88ce3076a374a4bdc24b131e17344c4495d92be25942e6895c8d43009c8df802b002a198432e8075241a0a2410b864f06220c9c8c0832d065e025c05a81b50362069c0bc83eb0d4235a46b38d611afa27646b146a18cc2197414491cb23ee16ac350897aa3ef38846ea8db71cde276613080c908764662350c64f0c8a16ac4af898b13762764159863305aa1ccc350873b060a12cc6ec82611c4d472e6d38dfd1b16)) (q (ReplayFast.packedGroup 6 0x275c32281170db6294459b87b5055a18ac32087150f921f74393873b057a0c240fb81fd04a12206342864f110201dc07b8175031a4ada99fc64f1672454458b52b78cc22bc4989865b0622052c1a648818d0a0c4457893130282337499d8d5f020a2e5c95b883791020c6441b52b799722e5c4eb92b71672294459b82ad057e1cbc3aa87d31562090411d8d8722fa362295bccb9172e1a144eb82b306320b441668ac9195a362415f917d0e5e361c3aa8241256d0506330865b0282051c1a6533d8bc6368299dc6610cb604b6098812d06994ce605a81af1afa19fc99bc5e31b051a963528780a2d308f46c3468593ae1a14533862522d22e642ca8b50a66b08c46e751698c9e2dd45cd916917314cc6473810916d14cb6330865f0152068c99682a0a6170ce4193516995621f1c3f487e722c213ac5bf515189d62c7a342c68514a21a144eb8645055a0c1439c87e90e4a1f1c59b862516721804308865d0c5618fc15e85830b2207d429e8b26956318ac31f4685a6161914159868503ea2ac41938cc722a229ea558cab122d238c2995c1a7067a46fc8fc8027002647d41065169865a06b46c74ab1a2d22ac41965329a3861c4a558d169265606b40da8d9d0c66275c3278645156145a6342932b0c66275c32786451b224cc470b8343266606bc7278ab1a65245a455384eb15614cce03b864f02ee05cc330865f004e004c07b932d04194cc603b86610c9e196c149834f265f068c0e88172a65b09f40d04ab9a33e378a3c3c7dd0f0d1a1699586330566191455c83050e7e1d543f893290d092ae631989d70c8a187c8b48ab90c7e1f243ee873b25e12ae630086110cba160c2c8853d157145a630f82b322d14cae15989d70c8a32b430f862f22d22b22985c32f064e2cd4655864505660c1439e87cd0e6a1ce43f48725198e275c985914304620af45625329995a193c63d84eb19214c9e1288117264b48bc38953238f9a1f2a990c6cb01454c7e6c8919b1add4c7619e91f4a637466c6c7477d8fba1df298cc625055a0afa98bc3eb1c954c2612e8e0095e30cbc578930917354c564ff8a41062a2832989caf1168d4c468c1821d249e362a987cd891b2218543048d5f05ea0b3456f8af195e20c4c18c8bd895e32ce418a8af0a61b1d2c182530ba5e21d2e199874b0e714c2618b8adea60f49342eec5450bb94c1615682bca6074a7c72553019c9610d472952ff80ee096297ec1ad06594bee0eb825aa5f309241a191f9252634941338dc8a5ef068c8fc519b8356466a979c0770c9e4bca97ac0770c9e00c40198d2b1a9a4bce07b819102e94bc61598319060906560688194a5df110c2f152e38fd21f9c8b0433b867625824accd8b0b56366219dc29312b21a8419d91cd1bce08c411b8dcd19ea4b8c8bdc0a901ae45ea971c04900e5256619d82930cc21854304865b25c60cb4194835325de0bc44ac8de7046e04d467a5119a23233724acd2e30c121854196833b25de0bc48cd8329065e193c4ac85e3084e1124221844f2332033473b8e6d0966366a977d2e3065a0ba42ef86090c2615dc976c4a125d7113c2f152e386760a4c3048613016a06c40da81a70bce4b8c92252e9888602da973c44f09f527664ec811ca5cb0d7400652af886e10cc95752e38aee1282970c1b105be0cb296fc23d1b854b66067926ca57703dc8df433b86760a4c8cf929712b94a8e0f1820ca31f02a4056918ea36346c49518d1502f63462951c18502fa34f28d8cd3f1b0a060468d433b82a60cea34ac6250d29461605585e286770cec8dd895d253a182430980b5036206d42f39185046e08e46858563094146160da91ab2362461470551b183ba289c8d85297816a178a513c4270bc5257619682f706511a5615691508d23160489f913c867716348d5813f148a0cec4ae82370d2205340a18cdb19d233640ee80e7022e1b6c3da87150ba6094495192ba8d23257411b82310b1a46ac513815319d21a5434846998d32174a8e0c11701da039c69e45d38d921c2405185d30445289e05c929d019248646d1495d948a163410b864f0c2218244ae895f0b02174489f925325764a5c064814d25b10cee522858d042e193c3088609058a0c9c197833b238225744af8a270b024a5c064913f25b316ac6db51c1858a0c9c19d832f230246ac11882370432470496c8ce92432371296ec25125b7028c8f08710a5b3488c14d85d10e3a0944387c7d50e1d470605f929d0192346c8e08da2a56f1f4c31f5293a56e4a4c6904695886a10e494846918b1a028c36386950e0e1b14348871103ba09442d592910aae088c1629223065e0c9a96bd29f25ab00c403352d18c9e381c89f8e048d1b028c36386950e0e1b0c346871d25a14b4e03c825904ba097c0eb91b0a5a3460c1628327065e0a72967c64f07ce4a7c1f692cd80620212965c1dd0aae088a964d1830442155c70252c781464b168fb9182a5871f1438352c181da48aa95fc1171acd4af606280bf19ad4aee06292970b56340295cc231046e338a95bc26b04c63712956c6f725431f1435752918c9e340489f8cfea3a708dc948519f8b1a1a8495892ad254206c48cd82df233e36241938da5065e04c46a1817b23a54a8635092a1255b03249568da4a5431a846b2858d2562028c36386950db24a8295ac2c524554a869508118a567) (q (ReplayFast.packedGroup 6 0x1dc4eb85db0c9e068c0b991f91b9a07440e78ac71b9e4c5494982a11b912b1e19e82dd1b9208dc6e143c5853613bc03b864f034605cc34a89d70c8a07445eb8b99078a2b1a533c29b0bb61ce4106919b0c2a182401381e3237e0bd251fc295066d1ce603b86610cbe193c0098053009e05d40bb81a303411ca614a8bd48d2b2b2414d8729034645b401391f917360aec8cd80770bb61854304873914821cec34a932b05dd1a5633086150c12191432e869506221d9e17a920d22420a3239cc1a322da004c01391f923361854304825f25fe08349498dc9067a037417782f705410aee14d807713ae07d415d8729034645b48fc80270e762b240fe8a4085771d9c30f89d7048208f414d85db00c22ac43e587cd0e9e1ce415d92bb05ee299c53d831506651ce64eb82410ece187c55887cb0f9a1d3c11e81f50536466c03b85db00c206e40d1873922da47e4013873b25fe28fc0fe833714f64be41a18dfc947f0a6c03b81f5034647e48b680270e7601844eb85db23361ce432289e913fe0f1417b8a0c8ecf275c0fa829b00ee13bc0d1916d23f2009c56381fd147e1cee330865d04ba0a3a39cc6150c120bbc19e91ca89df2b1c39485db0536018495d82f713ae19145eb8b99078b0c5499f42bb93ae07f4120823d03ea176c14d806125760bdc3128729233601dc33086150c12197455883c50f960ab415d87cd168e27fc3a7833306220bd49068bd9051e4bcc6a243c593ae090431285db0536018495d872915621f2c3e6879b0e9e1f1c3f487e70f9e1ee43b387c90fba1cec393862b040607f40fb823d03ea0bdc8cd8077058a180432786150c221824322865d057e1ce40618ba506660c4418a931505ea2dd45c3854106f62d445ec83c501461b1c3e286d9241a359c07392be878b13bc340842f08720f125ecc65d0cc24d625d2c64f0c8a2f045a3830904a21c445d287d70d8a1bd405181c1038e13bc26a84550a011ce614d919b0bb60b143228d61066e039c5a3932706111ca62ed829b00c24aec17b89d717362f645648cad0c4a0ab439c8729057a08f412083370ea6190c3aa87d28e531ce44eb85db0536018495d82f717b22b2465686250e5e1ca43aa87cd0fa61d3c19b82430c851ce632289d70bb60a6c03092bb17360bdc5ec8ac9195a4cfc8cd86150c124cbc17a8217055a18941988739057a1cac3dc870d048a165460447398c8a275c2ed829b00c24aec5cd82f717b22b24656933f055a198432e81f5048207f498a93530fd21ce4184935984920a249abc28f26ab034c15353538c4a1f1c321533f855a1a54182823d0e954cbe0d6895ca577466c30a860902aa4aec177530f8fd64c363ee873aa56f030c0e08117238348bc37b515181520a9a65cc0dd054d1b063bb87490d8132d635587d50daa046a14dc29b1a7a052c6c74b398e2e2cde3ca86be962f361c45dc0d305bf09f4150429b9b1e054414d8d8d0cc2197c082819b1b1e176c17b88bb236229446c380d300ea0b1416f8b3705c2357c90682a12382362c12f86db03b62c5a59bc5db1b1e0bdc4eb8d89261e08cc09d8cdc85bf0a6c6c686610cbe04140cd8d8f0bb60bdc45d91b114a2361c06982c505ba0b7c6c48d5f054207648e0825f04ee1b6c6c58b178f6a1c5412848bb8c8a22ec47d894911ce0ab418a930c8537198432f8105033636142ed8d8f05ee275c322829b117623ec47383310d2a364411882dd1b110a6e08291b11b0a03242ed8d8f058a275c09f81531abe33748e0823d046e1b546c38d890faa013c16e81e30e3a3644106833104be0a6a528c07501a609f493f4881867a363241bd3230e9d1a7e34f87768d0b0ed46c945db8cc2176c0dc865f110220dc0cd8b970d0a294418c89491a7a2b240848c6094a319842ed81b9110220dc69e8cb90d0a2bc4989865b06220d3409f92b71abd20de32d86610d0a2bc498983110bb606e41a78881172e20dc4eb932f22a206bc8b68027044e2c5c6a18cb5167229449998b37055a0afc6a0872f046a1d543e98ab0962f275c3428b971102176c58b932f14a2189495b515193ae1a145cb88810bb62c5c997933f1aae333c95b4b17a65e2ce43278b17233606e49a99355035e45446be53558cb619845789313062206e4999834ea6a7193c58b8b39233601dc32d866115e24c4c188834f0cbe358c52881f7040207f44fa933902e645b40d080950052039413b8b0507d2359c6bc8251079a4d4638b800d0f2a1a6a99cd19b26714d3e13e82a48c7f18fc9a6c6590f921f743ed534b83824d0e8e186f6a65f0c646554c378f721c323d8c56b0941176e4408685172e20dc4eb86610cbe193c9a1831918fa220c9978d85233635841668da5045a48348be82270a8a369c6d180270056075c56481fd02ea05dc5208251034202d404a871107d6178c61b87d71b6e37041e487b10bb54cbe5cb86850632220c57893130c9e4cbc9a4c1511b1d4d163048613027212829a1c8810d0a2bc4989864f16722c5c41c9343268a07440e68173163e34f427580331b3a13ec88784270896366c6cb80c7268f0ee48cac0a3232a01a29a2c14f0d0a2ce43278b1715e24c4c66e919b034645b48fc8cdb01ca335c58f84eb19ea341c1a184fb19da109c05f922aa68722046c28cbb1a7e466c95b8d60a683004c02281a102e94ade0738b971672) (ReplayFast.packedGroup 6 0x4c946c15387a33606bc6be9369035a35bc0d18d610186028c36487b50e8a02d49af9336a70713fc230535f815219fc18f935b865e0a9a992c0b5240b15942f343cfa33608846b28ab11ace055c0b980b5016202b4327917d044e08b46b1802b04820fac6c08d790aca16ac6c1422182ae05cc0d181af035a466c05a80ad0c9e1854304821705ea4d7c1108d611ade35f40619369264a48140518d170d861b1436380310faa1f5c3e286b70d1e1c1c99c82331ac61f2c6b381dd079e088c0ba854502f2179c0418d83049619fc5725339815a460c10e924f1acd4c968cd81ad0442068c6b080c302ae05cc330865b069e4ce46b44221834601841109325264f030c94e8da8a64b08849af815702e606bc05a9325046e08cc6e4935b0f6a4dc2992d35f1a7d46d60569183043a493c6d34d3fa44a1e54385821d000e000c8da4221a6be06bc05693271a7e088491287950e16460c10e924f1c15489635986dd244934fe993935f0346030c05d8d1b25e64a4c69f8da701ce48048c14221a64e4d7c05a93830f6a1b24384932504414e1621d918ca7074d7c9b851f7a3ee08829c0ccb500cd4c9e0549327054d4df63278b1b062a2b5a9bacdb7227e36d29b8c6db02354c9e0d18233269e4d7c0d780b5015a0cbc9b8937526fa37146ec825d03ae178c9938ddd26ff19fc18f537d835e1f2c70587cb016a178c708937b887619fc051831f0d924de63da8744a6ef369c3e58da2a69f02a406180bb1b464d3c68d5375a6be055c0b981a3035e02d49ad87b50db61be43a2831f26ce36ec33f93738bc637029b3c0ad0c9e4d9a9b8d35f02ae05cc0d181af035a02d4056864f1b5e373c06187cb1c024d6c3da86db0df24d9e08b81c101ca4d9a9afc15702e6068c0d781ad016a02b43279371059a4d7c6d78e4f046e08cc10d80c31c2e373c3e58e010bc6394c21d85ab0146392c363913f07d61f1472483550ebe0ea29b8c15702e6068c0d6919b0cc2196c6b080c326e20d3c9969339846e466c0d18d61035a35bc19881af1afa4da48cc825f25fe359c125933916994dc68cd92051a2e00c40d78d7d26d2068c6b080c301461b143eb868f0d861f5437986ab0d6e055c0b980a9015a193c0338219079e05d40bc81c101064dbe197936d84be0a821e7d19b0346358405a80ad0c9e00a407280f707d6003469d8d79079e06140425205a33606bc6be93690346358406180a30d861f5437986ab25e634ec01980670466358c9028a50a6d74a4c68b53698c9e10cc21b8d79227e35da9afc1a3035a0b3497a8daf0186019c35586ad0faa1f5c36186d50d724d7a9b3c17902e94d7e0d6935f26cb35349b1c0e702314d8621980a2a6bf06b40d18daf018606bc72780b5015a193c07b817502f2028c219842d086e4b3c725532d9c2e0b346b4520582f2068c8cd8d631ac24814996535d8152198432e828f1b464814150535b83ba1b2438480a3044615142e785e726b50b7e05c80c30176361468c834305bd4d6e8c68e80a6b303b417f82cd02c213bc9a9d22f0dc94cfe5788b46a3c3003405191e10d1d4cf6365824f0e2f1e5438b4dc99b9247bc6fe532f83ba4c9c18d831f05fe4cae33f933ca64f1d0c3a387c50f2a1c1c3658223264b028c2a2843b0bce463298ed31d1b411f2e0f287caa63b0bfc70852f987d6388297bc1e505191d963a48764a55b0ce4153529380ea09dc12c528f884e4ac48e5c5e31bf51ba618d81610e8e1e54374511da4de028a6dfc04f04f635060f2820c995b028c230911d0d85302606180bb1b4a4bdc68f4b5181d2039c6c4919b1ac92b1e6fe82ff1c2d2ac603c920c92f720dc19b47e782f205f45288d288f9701e413a825a8ecf05e40e0473ba55a0702393c1e312f51c3617f81608d2b02ec04180690c834a8435d44ef81da045a1e2c2ff049d0aee0d6832882e7018430a860913ae176c14d919b05761a541e2873b0ece13bc95d82f70e1a1f9c32082f5035a4ccc0b9823b1bc519064eb85db05761a5414d83c50ece13bc03092bb05ee1c343f3862b0c3e085c56385950c821f243e587dd0f9a1c9c3a78ab106660c545a84ac794ce091461b87ce8fcf187c12182371bf2299c6df82dd0f9239443ee83310e4e2ac2386c29b0bb60aec34a83c50ece13bc30f858314ce1f243ee8727158a4c145cb41738536176c03083c50ece4aec8cd86150c1205cc4ae82f482e70f1439d89d70bb60a6c15d86950ece198403b864f02e6197c8b680f7034209ec072806125760bdc277861f14ce1f243ee872715621f3c3dc870d04be466c162821705ba091406287e71ac2369c6d78315022e4c9412947e794ce1f1c3f487e70c3e1914198931f21fe458408b843b24612ac65a3930514f51d9e8cd80770cc21854304865d034647e498e876705dd299e30f8ab08e770f1414d807714ce068c8b691f9004e1cea533c2bb197a0a6c8cd8d63078a1a5403b85db058a275c03086610c2a182432e84ef2576368c31580c3265e0bd410b920d051e0a2497982931a8200cc0738641022e1f3c36a87b90faa1c3435582450b2a01a21e2c69505760a6c2ed89d700c2299c1e28ac725760bdc99792ff1b8a32f46e7931517b23724121829515622d1c53d87c905f61f749474bd980ee198432f864f054202a40698173174b45b407b81a0958f0a6c15d8a6725fe)))) (q (q (ReplayFast.packedGroup 6 0x97c9d78ddf05fe4ec45288dc32653076c994824ea763097c6f192971bf64ac491153af84be4a4c13d8de31b864eb611e8035052e019c950871e8e434eac68f82211b122c5c06180ad03824dc437c82ff0f6a377c390825d04b24a4c0f2825f1bc6370c11e8296a75708846c48b17018602b40be81c126e21be417f87b51bbe1af412c825f274b00c4041537181da4e92947c22101860b346c880ed251e4d2e0bc934aa51f0b340618115015202b496693ab1c9a4eb40178031006a00dc6958dcf1c8e025c04c8a5104be102c9968e4b046e10a48cc4b178186045405480ad065e4a3c162832726e20b3458b92cd275639349d6802f006200d401b8d2b1b9e391c04c8a5108164cb472582370852484403753ad8442364407680c327594eae96682211b2203b406193ab275b01a48fed1fd0d554eae05480ad005e00c401b8d2b274e391a984c0ad03ae077498452cd8372045411081b7275639349668e47076a4ea29d5c3b92753124472452cd8442364407680c3016a02a408c86d50faa1adc9d4846507da104c9668d2aa75302a4056817b02fa3534695804d274f104c04c4b178cc2197c0dc8221033a0b1419382cd1b2203b408a81b7016a02a408c86d50faa1aac58b84911c920ed41dc8e471c9a104c2324b178cc2197c0dc8221033a05e41628327059a364408a81b709d2030c034806f006a08dc58b932ca6e30cbc94782c5064e08846c48de901da0c4c18b8de726e205e49d2c1612727470c372537184423624476817b0296350a947c32f018608841e78d8909de1b6c3da86c9251e028a910c03124410f3e11080a926ce0f3c1538d8c879f4d9c1e780c309de1b5436d87d50f6a1aac364870922a2349460480310466019a9b3c0c3046e34fa910c17d01051ec670887cb1bb90f3e06180a90f6213bc36d87b50d921c241e7823704660a9c604c0b51b9207740518223247215145a8c5e71c592c5e94988bb1bb237140da93591b9d1ec60618d3f0e73088411b8233162e36321e7c0c31a7d08be01b8068844302b432781ad035e068c11083cf045e1ce46048de91bea36949cc93931bbe4bfc12e825f004e05d40bc87b10662378c9b892930f6a347c35e80828f634e6460481c1256e1be45a887b51a861af497980831a3d1ce605a87b124421ce2993d1a51c0d1ce655881a30e72369c06193668e734c9c11783cf0e724e7e000922a8e734c9c11783cf015a193c39c8175272f0394915535d8d92028a993c0bb26b91ce60d180610e724c9c9b347398e724d749b3c0a3045e0f3c9b386c6a6bb055c0b981a3016a030c0638db91a3646a49cb8db68e7305e455881a300fa02ec9cf825f04ce028c36187d50de64d740f1873904194e7e05d822f079e020c35d93678f8a1b6408d47b1845e0f3c0d181af035a02a4056864f1c9e36ec06187b101461b0c36387d50f8a1adc37986d926ce045c197833101ca00040738e2702ea355c150817925e6097c0418d348f6306bc05a864f274639bc89f8e650872178c740422f8442068c0d780b5016202b432782c50f6237d46dd80c3270e376401a939f242e019c35587d50eb64e8c737913f07d63994015835506d208bc72d8545076a0e929d1c0b5086210d47328e81274315dc2f3539f8f6206bc16282211bea4e1c6ec8ab11c16055c0b980b5016202b43278241044e39fc015932507d63a049cec5ab1cdd1ec611081a3035a02b432787b1181237a46d292af27324e4c6ef92ff04ba097c01381e502ea370c0bc876b0fae1ae40418d1f2526378c198939b847a46629c9c221255e30240ab8173016a028c36387c50ebe4e4c6f885ab23954e6601880331a3e4bcc6a15395806e0f04034539384424abc05a80ad0c9e44fc1f58def06aa0da41d083b51bd54abe32792ae8f6302d43d892218876178c8c647b1a4421d7c3e286c71562068c3d893931b4d1ec69ca92210ebe1f14363815702e6068c05a80a301861ec49cbc5ab26e54e56910875f0f8a1b1c16281a3270e368c9c9c0c301454e3e198829ca4430b140589221271e45f44c4c0b5015a01843278dd5227e0fac6e9835506d226241d0539195624e1c6e2538fa4421ec2903c0b5016202b43278e4b227e0fac724802b06aa481c11747b1858a068c0d7919b016a02c4056864f0c12184c113822d00560fac6db921704821ec4739522195620b140ab8173034602c491085ab1b4e4e1c6e29217048208b470785450ad6490c7025387816245f2910c2c5016248849c3938f0a8a490c8c3857722fa374a8c3c2c50162461a9c7c0b5016208bc2f381e31bb94e1e0d180b5270e179c2a292430aee485c6da5387a42e3702910c0b1044e08b40f18545248639a47358ddd0ad609047424e698aee4c946e982411cd10f3e110815702e6068c0d7919b1aca35846be8ab101864da46b380a30d861b1c3ea87c50d561d7c9c382c5271a35e42d58d83079e48829c6c0b5016202b4327913f07d635dc015835506d208bc6b9854527170ed41d15387a33606bc6be9369035a35bc1108d650346358406180a30d921ed43a286c70f8a1d7c36187d50d564e1c9108d830cfe0c7c198935f1ad14e262a28228a44302d42f38577264a15146bb8d81077648829c3d19b035e35f49b481ad1ade08846b281a31ac2030c05186c90f6a1d149c38d690662090c18f8d810cfe) (q (ReplayFast.packedGroup 6 0x8540d98d650ba608846af81b51ade06a46b080c30c2a182417a80b50c9e086410f85450d5e179c6b48d830aae35dc89f8d79086a028c36186c50faa1f5c35b871105be359c17f85ab04a91abe6b786610cb60a4c1a79313252e360c2e7927e8ba702b40eb81dd04ba359a10cc215036606d46b782211abe35940d48d610186086438187d50e3a174c14e932c8ba706cc10a81a91ac2030c1108d5f1aca06d46b7870b0f2a1b2c05187070f8a1d0c38986bf016a0b7c6b381dd05fe0c7412a85d1266d0b7e11081b31abe06a46b080c3015a0964949825f2442345a10cc0b5015a193c99c870b0e0e1e543e286cb0e86028c18d82ff1ace097401583eb1af210d499b42158c2a182408a82190d5e1c8440e831105ea085416682df0ba603b4188811504422f040db89751a7a07648dc4bc1859a0b7c2e980ed035246d259bc64f086a10e49ba4975862208840db8e411c4e0d0c5758b3715a1085610c86af0e42207416681150c2a182418882f505be174c14980c5252e08545e089751d012f0616682df0ba60c44330865b03520d3c8cf49759782382c17f8974978302d4056864f04ba0964015825f07d6466421a8e6e842b0b3416f80c5252e174c11080ad27362f049bd8215263a177612f82588ba7088405a80ad0e724c4438387c50e864cac18f42df859a088405a82370466174c39c8d8f1b1a361c3e582df265e362a2e9c233046e0b3405a92af1b524d3c9bb81dd05fe2b9418d87430e8a1f143da87070ba6088c2ee8dc0a55f08cc11b82cd035234f49578e410686389a69ecbc105fe3724604834315d62bdc2758aec981337fc3e58dcc9783193c6048ad6903b1abc10c8d3d1b5e207411b8e311c2e0d0c9db481d844234f46c882191b5e1abc08a93b526fa1c849d78e31103a2f0494b8e52978308846c89309022a193c21d927f265a4dcc10f870b0f2a1b2c3b180a3276202ec7258d2b09664a4c5e093ab8b5638029b9c64f0aae392489f8e4b0966264a93fc0c501461b0c3ea871d0539207605480ad03960d0c99680c5252e394c21d919904be0964700881d04c234ac93f8dce9a7b045410c93b526fa1abc110928d1b0a34f49d580b51b5a0ce46d480c526e636a421d92d30d1a369a69ec0a9046e36b49568da88e43086408a82210e4234f46c8928d1b094ed60d481b51b5d34f6390832f0d5e086408a80a9276a08dc9db928d1a794ede05482a71c2d4ed610c8721065e4eac6d793b382a238c29d8c0b5015a193c89f83eb1c920d5421b83a88f7b1f743de85fca75f4c2407691b8a7571abc10c8115251a0c9c162939b81da46d690091b4a6fb393c9468dba8e430cbc3578219022a088430a860906220b3417a87210e72467c957897e966f02b417f815d1c16097412c929303ae097c69a821d017600c40418b370e1525fe4bf831512e94abe0548237054e389a8cfc2cd233d49160ee82ff2397097c127519f835203b4054811d0db61ed438491b5046e34f61538da88e7336740d48d848e432bc4166937d065e34f439c83150e411ce627481150442197c32786090cba184c250913f1b3210cc1e88b09233e028c91586c7000e1f14383821d04461ce42a28423222e10828cfc221016a02a4063846b1b3534f61888115044213a40db937d18120c540ae81c911b13026572872189d62b62357c219022a088432786150c12184c6c48da5251a06a417a8de91bea1abc3908b178c9e4df4189831716f11abe05a86af23952bae3278aeb178a0c645a146af843236940d48df5022a4a346f486090442362432786130cfe1abc6ef82ff16f21c8625991a51be11abe10c8da5035237d408a928d1bd219fc95782211b1202d4056864f04ba096401581e504be0fac6e18df109662f146f383431bc603149cd4219962e1c8410c86af18120b149858de698132c5c3908219036a37d495782211b12030c96046af8e422c5c10c81b9022a02d46f192450bc6467a1e7c367072508660da80c3044202d4056864f079e302469e86f70df21f143da86930d5e1b6436493ab00ce08dc10c8d8d1c4e03b4051800d08660d5497c53ab8002046269ecc09036a030c0e381c102f234f436a86db0faa1ed4355871d0d924eac033802f006200dc14e8e2709fe02a40568d251c364e9c71253ab836a030c11b8e2709fe028c712923925de38b269ec65b079e0b141938661037230241a9822123ae0464073814b1a79475e076811898130f3c16281b5018608849858d8f1c8203b46048dcd1a5347f46a14c098442363c06180b5015a1f9c0e091d70df2028c3da842d086610dc35e92cf1c710f3e1109367181236346c78339079d30269b380c301da13bc95b86d50db605e40be87d50f6a0f3c35586c90e12350c60483391a51350e119803500cd34a66948a511b991c8658b80c304421c846a193672756364470b80ed09de4adc36a817902fa1f549668d2b0d5601a452880351b9d4eae6a18721018634fc1199367022a185430482f5162e088405a864f0c224eac0b98d8d1b0e1f2c6c585e31b4225642d5913f250a160459853ab8c9e03b427792b70db21f143a1831b02ba2c626a1c72104422c5c0618d891bd203b427793ab256e1b6468f817902f61f146a18743231e4ebc6ef928f85fe0c6a390c221162e030c9478d891bd203b49d58d1f0e4205e40bd8d43231e) (ReplayFast.packedGroup 6 0x1c0f081df04be098c13283d902c244141f68179013a32ca903cab10c9e19140a1d3b51b5e36446638e531c02393c0d281431ade028c07686c50fae1b8c3888769240e16ac25983dd06c6058c1ed8c7d0016059c1b284e10cf2094418082652209481e0a180a30d8e1f143af92b5240d48b60318ab11c0202d4056864f006a076c006825106aa16ac98b4bc18cb619840dc8063016a178c350834f156208843278bc1245a2f745e18b4917aa092c7088d8b1c0219fc0af815d0632382c0d992b71acd48b65588331052a48b47004bc180c62ac405a85e30d42196c33081b9069e088432f865d24660cc45e08d9100fa05f40ce828d115148ce9118bdd16922f542e8931d1ca52f0605a83311ca62f04217843508724c0a5e0c331044236440319253014608f43638dcf17821f149c38d6f0db20b142775221a4ca39ac2188e74a373393c0d98d6ea36b46a47254cb786620bfc4fc4bc19b9e38c4170938680c702d42f1806292eb362c2e9c1dd05bd08663278433086e48ca0bfc2ff16e1050e3278433086e392c89f8e4880c7174c0a181a50362086405680631bf637047298e81231a028c36187d50d5605fc708825d03ca350c6ee417f844236848c680a30d8a1f5c38886e3016a02a4056864f05fe0774127825f232205840b28009000212cc73a913f07ce0fac73583ed06d249cc72f8d39076a46a48f28e7a80c7174c0a181b10432088432780631bea393c6ce817f1c160bfc4ba843508721cde39b8e6e92eb05fc70581dd016a02b432780a30d8a1b1c3eb87c50e221d7c12a85ab1cde44fc1f58e6506aa0da42ab8743a716396a0bfc0b5016202b4327825d0056075c0f283eb1bb239bc119843505be15142ab83af1cc9018e2e98143034a06c4330864f0cb610ec3a1834f00c625d405186c70f8a1d7c0bf8bc11b4a37a46f88de30cfe32da8cfc33117892f068cf8bc1046e08cc6e4519f8cb619840d881a5069e02b432781d703b24c2412e8dc90cfe369c7038cb7866212cc5e24bc18876028c36387c50e0e1b0c3ea871d0cb619840d881a5069e0874162919f0cfe2f0465b8db709662c5a8cfc0ad1c02385c12c8d3d84be0a625e0c67f196e0cc45e08b16996f10ec3278bc524fe2f062598e2092eb050c0d881a5087608844ba4063828606c40d287430876088403189759b1236446c28d8d046e0cc493f47438876174c11080b5015a193c3a181731b1225d46c58959014616ac89f83eb0d8e4a146cb835506d21f146c9875f271525d611080b5016202b412e87cb0056075c6c3823305be15142ab83af1b2d1d0e21d85d3028606940d880a30d8e1b243e287b50ebe1e4c031817f0e8636bc3908db68e8710ec2e980a30d8e1f143af806302fe1b243da87930d861f5435b8143036202b43a1867f09ea12cc70382592526097c9108d308e8702b470082592526097c9108d2a8e4319fc25984f48e17193c7008e070cfe12cc63b417f816a02b432783c707d600ac1aa836904ba380c6ef872125a1018e21d85d301461b243da87450d8e1f14383875f0d8a1f5c3b487110dc61b0c3ea86b7028606940d880b5015a193c308860902fe44fc1f383eb0b020fb41aa870b06d2114c8d48743103a018c697817d259d20766f58d1f006e05f404240638aae49341d18063076a49cc69647439b4a36d46d887218aae4e2a385c0ad016a193c0a181b1034a10ec05186c50fae1b8c38887690d921ed43a2817f07d60d5489f86c70f8a1d7c3858da51b7236d41dc92408e17050c0d280ad0c9e02d40d8843b01461b143eb86e30e221da436487b50e8a05fc1f383ed227e1b0c3ea87710d6e1c2c33f82ff063a2e545c281bd09fe4b3c2ab8df28e17393472484ff0772116a0bfc43b0c9e191410a870b1bd24c246638e4b096616ac5ba825118fa0f6c1ee83010cf205fa385c64f0c8a19fc17f8b7906422e6c25984b1094e16a42d08df119960b3e16782c72209085632782151b5d1afe2d58b748ba7050c0d281b10432088432780c3018a02ec0638d851b5e36ec6e08da91a3636e494991a91b4e08566db82ff0b5612cc5ba4143843208540568d651afa174c9b481431ace097401581e51ac608cc94b8d830d7e0b7c06280bb26d635a235fc0b5016215142ab83af1aed0b7e8d0821e8287085405a9337042a359410c8d7d26d2174c1108d5f196e193c32281431af212cc2d58c7d16ea19e433f83011ade4a346b080c301461b143eb86e30e221da412883db07ba05fe2e0800906c60d94882817f02c5050e2e982211abe02d4056864f227e0fac6bb835506d2155c6b98037076a0e8c3ae875f0fae1f1434786c7001a028c07480c31a7635840a18d6c8433085411086150c1206d40d982f51ade357c6b28219046e08cc6b48d630f96359c17f92971b060b7c10d8ae50b9a2b7a16fc2150366359410c82371ad24a5c1108d5f036a35bc1198d630f96359c17f85d30352358406182df0d5f360c32786110c1209545c787110b021f5c89f86c51af210d405142df836608546b28219046e35a494b82211abe06d46b782331ac61f2c6b382ff1722193c30886091b0616042d5913f1af1086610a81b31aca06d46b781a91ac2185430482f5016a08645788b17266e174c06180b505be1c2c3ca86cb0d66028c1e9842f08724b5c6bc42df843a0c4c18b898e8433))) (q (ReplayFast.packedGroup 6 0x369c0bd8d4486371d0c0bc81f900c62ac491980a30d921ed43a286c50fae1c443718143015202b49ad82ff0636059c9888009000e34b4127825f012e4ddc1dc8d32a6b705e40fc8063156248cc05186c30faa1aac0a18e091b4e0ee40be8d2114a2371499bc03500d10b262d085a905911d0e0318ab12466028c36287d70e2205740a186c70f8a1b243da874506364c440ad81790db21d0c0d9933726b604646b0535b82f6046469d533780c62ac408c93179ace345c6b1918f2397076c8e5531182fa369c6d181db04ce093a3a1d297044207e40ae8311036e1d0c0bd81331aaa35746ab84ff0cfe2e12696c063156248cc0a180a9016201540268d2126e634b23a1c06315624a5c1889233028602d405480b1015a193c6e08da71b764dcc10a8db106d20faa18dc063015202c40f1831a83f3018c5589233252e028c36487b50f261b1c3e286d90d861f54379874326d24d6c7088e07262e369c99781f926564c420fcc35d0d8a1f5c3b4868f0d861f543ab86ab2466050c0318ab1015202b40bc817b14a235146e2804d006a4cdc04c8e0307da0ed41eb838900d6056c0fc800ca6b74a5c3a193692466028c36287d70e220bfc9ad824f04be4df29add2970e864da417f80632466028c36487b50e8a050c05480b103ae0c6e11382c526b60c6a9bec14326f702a4152537780c648cc05186c90f6a1d1436387c50ebe050c05480b1074615149bac22d05420b14197831aa6e7028c36487b50e8a1b1c3e2875f0d8a1f5c38883b506ae0e8c2a28229045a075c162824f26de0c6a9b5c32f05414da60318ab104424d3e0b9933992b236821eec5ab07b94cde05480ad274d4cae110806315624cac6c5532f80c62ac46d382211b16198432f8d21033a05f49938e0b265706cc6b384ef26e20c4c0e053278c9e19fc2598928a62f06a4988c7211c151d0e05a80ad0c9e0f1c1f383eb080246a41f6802b2466088403180b101461d0c9678d931a5a00c49819273034a36c2981c4e925f30e7496bc6090c261282967c6c70f8a1d7c1aa802b076a4e241d1474380c648cc05186c70f8a1d7c05892cf03524e243a152cfa466028c36187d50d564b3c96b8db0a59f48cc11092cf0366367472d92f91a694b3e9198221259e35cc68b8d5f25f300dc93952cf8442018c91980a30d8e1f1436c86c30faa1aac05892cf1b264b5e01b83b500d14b3e27792af858a089a919d297073a018c5588221087210dc21592211b4238442c68e811cf646a472981a9036634e417f8dc11b0605f49b8520787d6381a656c4ff195946368f68e409c5747b46b64b51a5421dd20a1c063044202d40a18d8d16a2385c0d881b50d4235a471385e7264a4e8407685451c56387c1dd8437023244dc1d34b51828602d45a892390bc638b25a8c0631562050c6fe82211b1a0bfc66180b50c9e191405186c50fae1b8c388876916a2387c89f8e211a8e4e8471685ab17362dd412a825307b219ec25684b522f307840ef91698b8244126a3c2ff0012002c0b383d504a92d460a180a30d8e1f143af80b5015a193c6a38e2b07762d441d1835506ba4be25a8c0b50a8a151c5a84d478d921ed43a286c70f8a1b6411081431b1a018c5588dfd05fe02d405880ad0cc219749928e2d140636a48b48e27036635a4076811726e20b140bc817b02fa351c69293870512463a8b4cab11bfa0bfc327867f16f20c8425982c51c420fac5e0c02b044d280e1ce86090c261ce60d281a90941050e05a85e302850b4612183bb24b5050e5e0822100c62ac432786450d42050c168806315621a845e082210cc2196c8c6860101461ce43638d851b4e0d3c3e282ff169a2d1c3af85ab1405180621a86008e7306a45e0806315620b448c6822101461b0c36487d50f6a1c743a291690cfe1ce470582ff06360b149c391791bb145a603180a30d921ed43a282d1063e0b1418e86c30faa1aac8b49391234b00d411e8066a2d3088403182ff02e6092c9c3916923314636110806315623704708931d03523a048c680a30d861b243ea87b50e3a1d1418d918722f308f4130829685a3018c55886a11782088405a80ad0c9e481c1688da11b824c740d281a91b063a04076918d01461b1436387d70f8a1b8c3af8167096639d489f83eb1cd60d541b483a1076a397a168c22100c62f043508ab1240e02d4056864f246645e42d085ab0b52180405186c70f8a1d7c50182d11b3244fc1f58d970d0b0d541b486850741280e30080b5015a193c33f85cd0e8606a46db913f07d636d41aa836907460ed46d84743816a02b43278e6f227e0fac732835506d21d0a300c64f166e10ec95742d185fe193c5bc8bc100c61824322861301461b1436386c90fae1f143da86e30ebe1d1419082c50c02280c0d281a905a203b40b084d5059212c48d28e6e94072ac4330865d270e368c144826114050b46031938d1af10b2616882c92209180605a80ad0c02193c308865d0c42332c5c6938707ce0fac1c68540a2f3193c30486131b4e362c8bc81a50352028c70586c90f6a1e4c3909326a4670a6c57882c52466369c8bc81a524cb4b046b35233815202b432782ff173619ec33f923324ca1c443eb86c501462cdc957c43903521cda93fd13f1cdd49961298295131548ce3278b750c8a10d425684b501461b143eb86e30e221da412a82530016) (q (ReplayFast.packedGroup 6 0xbfc6a84dc5a52e018c0ac86cd036a06cc5588d731b8945e68f68dfe8d9b4a5c031814302b2462c16482211562028c36691ed0362163405186c50fae1da4164864f22f2464489f935b001203b41ee8d78a323056471b517980c62ac46ff46cd8d921ed43c986c50fae1da438886e3016a02a432781b70d9a05940b1800922f20bfc7248e53227e0f7472551798d921ed43c986c50fae1da470092d11b4e382c70883d70cfe0fb427984ff08ca3822366c0a9015a193c0bc86cd131245e47248daf227e05ec0be8e4b1a9a34ac2d5804d07b60fb404c51798c9e0bfc6a88b7916ea44fc696c67f273926266e08e5323220bfc12f8167000e093a366c64f1c02369c6968e0b1c2219fc27981bd26762f121e4c6cd01450b260ac8063156202d405880ad0c9e0f240d281a703520c6c0fc918b05fe028c36286c90fae1ed437187110ed21d1494b8989227e2f0469d82c901da0582164c2ff0c8a13547348e6f199612c433f8b9b05920c82734c4d505fe19142d584b3096a351c5cd825304aa0f64667867b22f134ee6be84b31af12f0674084b31a89262655881f905fe193c7358e65096619fc730832107d60b145e043c982b2018c05a864f131206d40d983c91a7639a4300913f274246be98082ff26e2463e6c184351af118060d981b502b2018c5588d770c0203b49c94e69956238149d08d729a770f244c481b3036a05640318ab1016a193c05186c50fae1b8c3888601227e4e843868d3b02c2001c0768255243e360a69dc98907921c3436387c50db206d4274815f05fe4df2386c6c70f8a1b6436187d50de606d40318ab11c024cac6d346019aee381472480ed0e190f264c481b31a764a5c1e486011b810f260318ab102b235cc0ad815d02f2050c05a80a902f605f41e4842f086a4a7c6bc8d531a6229448c78dd504be4ca21e4c17d02b605746a291911a7210a41e983c904be09f473d8b5d04a6377490487131c571f143494d73a5a210d47084d3b931206d40d98d7302ba05e40ac8143015202b432780a30d8a1b1c3eb87c50dc61c443b486d91b8a354489f8d3b1b824ed46db8d470b560f6412983ed0102097c04e8d1a9a77056c0ae81790366050c0318ab102f605f408c8d3b1a2e294498b4d5182f236d40bd817d1aa234bc528918f2396374a6e2c0631562028c36387c50db21b0c3ea86f302b2050c0588e011c0a4b446d38d671c224cbc52884ef1b8a0b1490b8241045a15ac7074d7382f205640a18063016a179c9d08db502fa34bc5288e69242e374a4c4c1590442018c8c58d73036e028c36186c70faa1f1437986d9131238ac6be91af1b7538ae03181591ae6462c32784b31c5644fc8e48d789c5705648e48d76931308840318ab102b2462c0fc8d73036e48cc2c680a30d8a1f5c388864f02f205744c48e2b1cc926260ae817900c62ac40a18159231607e46b9923301461b1c3e286d90ebe1b143eb87110c9e12cc9b5913f1b6e05ec0be8d531a6229444c4918ea6d7056c08c8d76a467050c0318221036e47b40ac80b5274238da6b9c06302b2462c55881f90c9e06c418d82ff014635cc36287d70dc61c4494b8161000e093c12a825f24663994740913f273948ce05186c90f6a1d140ac8143015212cc6a2867f26d60c728c5c0b50c9e178c9c28e65274649fa6b9c17900c62ac40ac81f903620c6c17f864f01461b143eb8711252e35cc7328e811c5736ec89f817b02fa39bc6ab8d350b56463c12f82529ae7193c2598d451ae636d489f82149ae705ec09f81331a953516327918a8637193c7248e4f227e12cc72541f9a5a212cc7054159a466056418d80a282b307e494b80631562193c6a281591ae62dd471581b51c02394c9bb92358b56392a715d23525f135ce6a28159246a07e47158d73036a4dc46b74d73a46635cc051522d81da359a6b9ce2b1a8a35ca715cd4502b648b26a2d2351a8905660ac9233270e028c91a81f90286018c36287d70dc6058c0768e2b1add4e1e0ac923302be028c0fc86c70f8a1b646b984e9036a4df608c91b89ae71b1c3e286d90d861f5437992350286018c11081b723da36b46b991af838246bc2774d73a46a48cc03180b5016202b43278d7d096635e41f592cf06d235ca91ac1f924664a5c0318ab1022a06c48dc8e011ca6028c36287d70ed24ddc91a8e4aa6ef018c91981f9014602d405880ad0c9e1ce61f592cf06d2391a0acc39d0c12184c0ac8739245b48b40d8814300c647b4919935b81461b1c3e286d9023235b2916c17903f248cc94b81431ca636bc0bd817d0146353469586c514a2463c3eb8dcf04be1a3c388922ca62319fc27a498984be093c12981db1bba16ac4c441f9a466028c18d8a0303f135160d492f8863748cc94b8063044202d405880ad0c9e4da41f592cf06d2364a0fcc1f900c62ac4919929701461b243da87930d8e1f1436c86c30faa1bcc18d93111c2238246d38d452656382c33f84ff09e54c4618d923301461b143eb87110dc6050c05482ff02c2001c1278d4f84be0a926a2c31b03f2018c558923301461b1c3e286d90d861f543b886f3016a02b43278e091b4e0ee49958e0b096613fc703845b0e870fb41f3431b8442018c558923301461b143eb87110dc6050c05480b1015a05e43a1831b236234b417f937302ce001c074824f1a9e097c02880969a5b) (ReplayFast.packedGroup 6 0x381c05186c50d8e1b243eb87c50f6a1c4436c87070e8a0b3c9958e4b065a0b14919535189fe2e12167c0631be20b3c725832d06520b148c142cf9be20774665864505fe19fc1278255064216ec2d482cea67701e4906825d1be2007401581d703ca375411982df0a8a0ebc945532f896639b4063870d270a018c228839d262e381c05186c70f8a1c1c997831b065a0ca416291831be20b7471c5183a30608dc71c83391c414cbe259932b9cea0bfc994c67f173d4c5e057870d09664e14906825d1be207946ea91bd814608cc01a91bd0d851c368c792ef0e194b96062843105a11c3638685e2a46b10a41ae921f87720e8a386c70d1cee113473283b90e1a39bc1ae8429246a487a966c3391c8148d67378429018e498a919c2e909de34ea916c0a30d8e1f143af921f8746462e2a285de8443483412e8df503ca08846ec5187818a02ec6924deb8ebe1c1c1d183b51bd6386c0ee8237043d05660ac80a29ce71dc422e470d8bc61c3425986090c261134224918b094136c619e8e208e1b4bbc386479180f2097400e91868e1b463c3868e73096636c469d8e6d01da031c21680a30d861b1436387d50fae1f143b886e30e221d7c38381610f22179c2a292091cc24e846f882cd1b8b077411147919cda10b406380af016602ac2268e61077246443c8824e8e1b12cc3278dc50e1a01ec224801f07d539ce9778e72a3cb388470383110cc2196c32e80df01aa36dc1a78d31051a32de1318cb6a30f198432e807904b2097405b81e5230d39ce02d8db10e1a463c2598e6d018e10b405186c70f8a1d7c38391e50bce15149048e612742158c6f88e7304764932904c42d240f0ee41d351e5896639b4063842d01461b1c3e2875f0d8a1f5c38886e30d861f543b8805b015e02ac2268e6107724644127879102c246be00483a0a323075c00581dd07464e246f8479182f2197c32e825f0f22025c04e805108351e46736842d0cbe19742108d3101022d8c275845a8e1b12cc6e2916925a21e443864dc59cda381c2168079241a097427a81d703ca37126d8c15d02be46446d88d7d00c646bc727832d06520b1419792b71b7646ec72051b5803e02da6d8d18f1b6212cc8c8815f02ba018c69d8e4b065a0ca4162832f256e36dc8dd8e389b6312cc32782ff1b62007400c801f01660974903519182be46448d78e4f25c239028d7c2ff1c1601e4906916904ba37d473781d703ca37641198035235e4bbc73b51af818e10a416f80a30a8a1b142f387d7089a1a3c9728e64a323016c6d884b32316463e22485e2a317392c9708e389b6312cc17f8db103f201e4906825d03ae07948b48e611b8a10fc2f1518781aa0a428b4c07904ba00ac327844907d537167308e6d1be2375422680c7085a08cc2f3854505bd36c617f870d25de1e426a8c07b016d1e4621b84b300c6197c327865d09ea01ec22483e707d60da4212872181a202da27ace071cda01e490680c709e91c3697784370966197c327865d0e1a01ec22483e707d600ac1aa8369084a01f4390825d04291c8606383b923c91c366db8e071cda030c03c920d09eb09741dc8df103ca3754110c0a3046600d40acc6c702874a840354063816a08840a180bb018e018c68c8d9b2352178c9b440638286031c05d80b50c9e05640d381a90e1a4a7c6a885e300c613d47278e6f1d020bfc35f44f580c635440a180bb018e02d4386929f02b2069c32784f516ea2de4390867f24691c866a88159034a069c03180b50bc60f2c37287c50db2475c6c144f582b2069c05a8143018e018c17f87211c99018e05a80630286178c5588e1102b2069c70081a91c1619fc0d28d6701da354405084f523861e426a8c70d016a050c05d80c7253e35443908e6c9aa305642598143018e06a473b8a03816a1c86054846a8e1b280c0ac46e79a6a46a473b46cd9a7246a473d4601a60639ba164ce4f1c9a34ac25991b4842b382c6908e09096646a470341598286031406180631b5205648f68dac82b3050c06180bb1a36031c6dc91a91b6e018c5588da7252e37042d5864f1b5e056417f835916ea36c41e6841316b905660a180c30176346c0638db9235236dc0318ab11b4e4a5c6e085ab018a36a46d7821505fe36ec0d98d6101da05646d181e304fa1b9a0acc03503b64d4412a414380c6088405a864f02b2050c6cb913f27424da20a1c15900c62ac405a82c9028606940d381a92316028c36286c90fae1ed437187110ed21e4c30093a10d9a058c386922c8d9b193c300913f0c8a1b341e5919101da059c17f8301198e393c72585ab07ba0f6c63e800b06c60d94270867922d209421e5cd830796394a366ce0125a2382c3908e108c0335dc7028e49079703b417f816682870b2432786cd036a06cc94b81430c0244fc1e5870d0dc61f5c36291af01451c360b1816501da0bfc6b743cb80c605645588d730e1a028a0a1d2970d9a06cc0da82c902b2018c05a864f02f237140a18d51227e463c98080ed05fe2de45ba81670ba21b946e08d450f8a05f421483cb0d261b6469c84ef1cf62d5c90491869aa339ac6da9221085e05f494f414382f2371494b81590d9a06d40d982c9028602a432780a30d861b143ea87d70d561b8c38887691312354489f919101da059c17f8daf1c964b341ee91cb800a01a28c8cd6f1af2351c1ee4d519c92))))) (q (q (q (ReplayFast.packedGroup 6 0x2247408e6f04da030c06280bb1b76389c69a833d1c9e4a4c70587c18b560bfc5cb468d8a8e2e3a2aacdf51d0218443048e650a9f1604164c557171d09b638680891d0239bc21a826d1c9e0b241e6cdf5231a1a82164c0890592382c18e868d1c4d0c7603192cd06510b260318079241a37d412e832d03ae07941628dd90466468410e426d8e1a0224740843501461b143eb86e30e221da41368ab11c1616ac17f8e6904aa001c0b0426d8e1a0224740843501461b143eb87111bea09b470585ab05fe077412a426d811237d43868e81086a028c25684b50592389c11b826c859f028c36387c50ebe4922163c557075109b603c80a30d8e1f143838ccf0c8a494c12f825b03ae079416f821d1bb215542a782c704da4412164c0790d8a1f5c34786c30faa1adc044929304b2097469a825f03ae00c40e2d1eb01060f340adc15b001902263868063059e02243e0831d038a030c05d80c705922e5435041c581121c3416787c1063a01ec9c2864f01461b0c36387d50f8a1adc3b8875f038a1a8470b831b0d9a39346f582c8903b098c40e41c58e1a4e1404482cf0f820c7405186c70f8a1d7c36187d50ee2018c91981c523ca193c89f932b0d9a4d420e2c063246605740e291e59c9a47b471e41c581461b0c3ea86f30c9e44fc03181c50f5b028c36187d50ee21b1c3e2875f0d9b01ec32783b908ba0fb41d0835507d10c7617f831d018e018c03d805d017202dc21e80c31b72054471e431d84920c74994938501461b1c3e2875f0d861f543b886b70c9e44fc7358e2d0d9a1eb45cf46cd80f6193c3668e7b1bd7098c21e881d8e8647aa18ed38501461b243da8745103a19fc190831d058a0cbc02e86610cba0a9c069917d051e0a8a40ec06324664e1405186c90f6a1d1436387c50ebe1b0c3ea877100ba193c89f8e6b1cf61eb419082c5103a1514116481d81461b1c3e2875f24111f06167806323ca207406180c50176031c16487c1172b48cc19e8db8903b022438691e51c06193c167913f00f64e1403180a30d861b1c3ea87c50d6e1c1c5ca92cf25c249ac8d4910b087a0f9c1f583ed003e0d5405b8deb01be155c40e8da4a5c34e1470180a30d8e1f143af92e10aae4822970cde915732ae46f352cf9c9237bc3468e1e972b1c349c2808923ca380c05186c70f8a1c1c3af86c30faa1dc4304864f059e44fc308858100c648cc970932b259e2e549b493519c920cf49a88db4a6d30ee42ab93831bd20cf46d252cf814605749678e52a657193c89f80630f5a4c5e7248329067238da970d26b1cc54b3e36187d50de6018c96781c59c92071419e84ff1b69394e0318de91ca60ca2967c6c70f8a1d7c2ab9206a46701ec3279232a4d7018c6f98e4d03ba155c19682c5044507167248329067a0cbc0e28db4a3cb1c34167808905fe4ca48f2526186d2034c21251e5a3ca02ec06386cca3cb37ec0ee86090c9e44fc308858100f64e1405186c30d8a1b1c36487d50fae1f143da86ab0ee21c443af8745049e4794716854d04c60da469c840b07d14796327913f1cd601ec9c2806323ca1eb473d9233887a03848dad1b507d51eb61dc87aca3cb2e54190821b131d1eb603d864f09d60e8422d835507da0fa2044c64f059e44fc03186090c2602243d68ab11c0236c619682e909411eb66d8870d0112380c16788470f59394e19c8de68f5b193c03d825d00560fa41f683eb087a079412c825f0c1244fc3088581270a028c36187d50d6e1dc48f591e5081602543d684eb24d6117c6f985571cc5380e2c68e529b630224167870d270a3804423926113b31b64031832d058a27646b392e11bfd1f068c391a91c491eb632f865d084a0254919894c8a9b37ec7358e2d1cbe08dc01b83b500d50226167807b0e1a4e1432788470112017455881f901461534885843d1c064b3c1f5454d896212cc5588e110cfe2e7c5588e0907724e1405186c70f8a1d7c36187d50ee2384433f8cc10c8a0bf4903854d0aa617f43e087b90f5a32ac22e85b90b65211e03d80630172031405d80c7042a097400e80b7087a38949498d3281131c3432782cf227e01ec9c280a30d861f5435b88470cfe36c412c825d005607941f583e9087a0224919c15d173d47ae018808681130fb412f80a30d861f5435b808923ca02544a651e59a66347c6978d1d0772155c119925a9b6319fc386938501461b1c3e2875f0d861f5435b86090c9e0b3c89f86110b0201ec0fc8ddf0aae2e540ae92071c12085421e80310e860212423c07b0c9e384412c825d04be00ac0f283e91bba0fb48f58035010e34e2253c0a30d961e543db85d8859f4cac38684b31cea129c258938500c64c5c7039369108e392c19682c51092028c36286c70d921f5c3e287b50e221b64383874524660b3a424c0c3018a36c46db48479c0e0bfc33f8849108e02dc07091e4a6d31c34259938501564da405180c3018a36dc71082a7068638e29b4c70d09664c5c703932b00c61b1c3e286d90e0e1804725832d06520b148c192331be1180636487b50e8a10fc7308e7505fe19fc18e8601065e4cec71083311b6e4d6e09b8e38a67702ac153532f9cea1844304932ea62f1c342598e75270a4d6c98b933aa6b7031405d8e21252634c2346c2370d194cbe2c0928b17294cae2598e6d018e1c3473a84a709624e14031932f2676) (q (ReplayFast.packedGroup 6 0xce471e415b996602242278e03088e109c27486450772056c0af82530d42392c66384ad0b5632ac05186c30d8e1f543e287710ebe117491a83f30aa61aa2129c089089e11040af8cb31c06056c1dc84470896109c30886090b0247a47108df1251608dc34e415f996602242238db502be392c8f68e3882bf057c6da8cb30112113c701815b0772109c05580b306ba16ac129822903ae09548f1871284a7151491a875d054a1f5c12f871104a5057e6da8089088e32cc031815d02be4974725832d06520cf416282e9065e49e66db92b71af1497621391e9814645e636387c50ebe39fe1dc8e5386ba0e826daccb30112113c701815b088e109c03180a30d8e1f143af87071ca607742ab9235044649e4725415b8112113c659815b1b6a2ac43508e009b6b0224227844102b60ee46598e03088e112c21380af16c6096412f8d1d9a3a38846f8823724a52d8e0308dfd1bbe08dc2ab925c82b732cc0ad8ab122f238020adccb30112113c70184470896110421386110c1216046da937d16b6056c94982cf1bbd2d6e32f865d00fa0fd42108b5d16c617345ad4db59966109c031815d1cfe36d40ad92931c020ca419c8dfe82b732cc044844f1c06111c213815b1a4139fe6598089089e380c223842702b6381a6dac03106ba0fd404286bb0f8a1d7c9674cb38112018c32786150c120c4465980b90186031405d80c7271a4e2c17f939100ea47a49cd9393253e39fc8878db71b6a369424f85e305ea35846e093a3859a4e762d58ade9cff4e6c18884e90c2a182473692831cfe37cc17a82cd0bc62b7c2d58e7aa73711042258e62a3d30224031864f23d213ea9c9c05d016d47a6044844723d14e463278d33221e346a2a7ce6d1cf616ac2a7538d8c9e36a48878e24a717193c9c4910f1b4e4a4c68d53899a664a4c70453879c224a4c69c51e99966031c05d80c50142022422093711cda3894699835d2526382417f85ab03be1f5c3ae83a100ca262a0efc6e30e221da40ef454f873a1844304854f1be532ce04480630c9e47a46595377877e116a935c26d092a35da659c089199632ca8c8c331168d332e3278063084e13ea659d26b0112028c36287d70dc61c443b48cb31996077c2488e60999732cc66580889cff4a0c6bd4ccb997a178c65fc4911cd532f6225844f1cd532ce04480630c9e13ec93580a30d8a1f5c37187110ed24ddc0ef8ccb197e017436387c50ebe1b0c3ea877105fe022427484411cda0ee48c882551cfe0e8c22e835f096d078605582a483bf0bfc32284b5095a351c2d583d904aa210c1298b9b07da170400381db03c2077c12f867b02c205e40409105196632f4027809e997f4ddc2e5839d24d6028c36287d70ed21c4437182ff0c2218242c08cbf26fb4a2c5c84cbf8b9618241ce86110b020bfc32284b5095a351c2d583d904aa2e3c12985c103ba07840ef8553197e44129bbc08926ee4bac73a5377a4d6028c36387c50ebe1b143eb87110dc602246a392cf00c6193c27d93718882113c73d526b811249ac2239368a4d70224373926b09224882935c08901461b1c3e2875f24d62ac4703932926d71244702532995620d74994936980c64d4632784faa653110470492cf87720e82935d26b011237ac0ad92cf01124ca4995c4911bdd4ca6051849100f21b0c3ea871d0d56387c11b829904be096c0f28d431ba54b8611b8298a59f028c36387c50e0e1d7c1ce8d1d1be24a2c7108237043e4b3600583a89a3b028c1678de3058f01e436187d50d5609740f291a51b85071605186c70f8a1d7c163415b80f2028c04487cb2526096412e825f03ae056c2488e610d8a1f5c34786c30faa1adc6e98d2f006a07120adc0a30d8a1f5c34786c30faa1adc68e8035249237c468f835d02b549262ab823305bd347636287d70d1e1b0c3ea86b71baa34741ae803102b7056c0414deb81461b1c3e2875f1c0e377c9248e05093e37aa935c0890dce0c4432786150c12384473a8079241a37ec935922108520f4c24f8e7b05ea360c8878af101da0b346e08adf02ba4ada935ce1100f248346fd80a30d8e1f143af918d1cd6127c904c26d1b054636031864f06ba0e841dc910d1cf539a636187d50d56384403c920d1bf6350c3d84d3f859a34fa72dce5b1cc210a49778e629cb710c421592ef1cd937ae1368d668e1b37bc7028e1f00f2097411b81d7043d1b9e327806325cd13d697784f484db03b4110c2cd24550226327870d011209b489f8e6504421b9c1908e4f079b3a041e6843903ba0c742ab8e6905bd0c8637382ff06411b9e05d80c70dcd0c867408deb0c9e44fc732843901461b1c3e2875f231a0c847138e5b1cff2e7c2e68b969cb7028c36387c50ebe1b143eb871124b60e8c168823d00160d5c73f8dd9049e396c0f1853900ae097c10843218c9e44fc6f58e811cca10e405186c30faa1b1c3e2875f231a017436487b50e8a1b143eb87110ee2018c9198e772412487c2a28229045a075c16282550b9a0c82904c07b0c9e0d548f2c3e907da11728c6ce811cca10e46fa88478aae0e9a110c70d01123a04327826d227e399421c807b1c1648346fa85570442211c136422180f648346fa8deb0c9e44fc732822124b639a611b8e269bd7193c89f8e65076a0ee472d910b1ced0886327913f1cca01ec031822124660ee473b426d8e1a) (ReplayFast.packedGroup 6 0x71a1e5c3cb0306163403183290672379c0318183065a0b141948339065e0cf42ab80a310d21b0c11987d51b5a373437987e703810f2e031818306520ce422183cb1c7921a68fb80a28797060c226806306520ce471b818300c60ca419c8de70306018c19682c501461b1c3e2875f0e0e462c90f800b0445060e1e581831c9a038404480630c9e21a42f18e0309ea392402f913f2757392c69680b6a4ff13848824d2d8c9e01e49d5886289eb380c6f4864f0c2218241ce84f490d30f2c0c18e4d1bd2022432786110c1210fc2218e490b02154470141838112060c665864f144e4e147408439086a49fc9e5418383060f2c9b480890c9e184430484410896113c9b8939b1be613d62c0855083070f2c04480630c9e13d42f181831bea37cc6fd867f01c221a44c4c86b016d060e1e584f50bc6028c36487b50f2602243278183073a44fc4c493b705fe2dd46968b78a76f017c031924f276339dc70580e12395493e04493109ba705f4993498981461b143eb87690e221b8c044864f1cf639a46a280e105fe07746a383d71082059412783ed010205e412f809d1a71060e1e580890c9e184430485812796060c2a8c55718e9060e36287d70e221b8c044864f0c8a3a046698e7b1cd2038417f81dd16ea2de40b28167049e2dcc33e898901d203cc078825f0b7615448828d5d0306065469c44f58796022432784f501461b0c3ea86ab249e374c21f8e771be639ec33f8b7905fe38243e58d431bad493e05186c90f6a1e4c04486110c120e742c093bb01461b1c3e28707015e022432793b10aae2dcc63b82ff063219fc705924f04454ec605186c50fae1da438886e30112193c3228e8119a639ec734843d0c020bfc6a38b7527232de40b2816707ae16942d6867d1cff138407980f1220913d61e58449088611347368e6306ba028c36387c50ebe462c1d443cb9cfe13d46f483cb00c6193c27d80890896113c2238e491c06392c2ab835d246a4f0c935c75d248b1f5c3b444f589ea39fe213842b085e10a42f18d4489eb0f2c27a84911cfd472e03c80b69cff178c05186c70f8a1d7c6be926b1bdd395e03d83e69afb0ee49c844f58796112c22380a30d8e1f143af84f51bde39fc6f844f581461b143eb87690e221b0c3ea86b7088e112c057808909ea0ee465e8e611cae0f6c1eb85ab000a491227ac0a30d8a1f5c3b487110dc61b0c3ea86ab089e112c223808909ea398472b93b107ad13d605186c70f8a1d7c36287d70dc6022427a82ff235e059a27ac0a30d8e1f143af8e691bd6155c3e5925b246a08cc6ea43cb8112193c27a93b718120f2c724913f1c96178c70180a30d8a1b1c3eb87c50ed21b649e18009093204646b74c098c9e10b4214873687974edc27a808900c6193c2f180a30d921ed43c993cb00be0f2c6fa8dfb0cfe21ac27984ff1b4a037405b43cb8c9e44fc05186c50fae1da404491cb181235f417f8b792782022436287d70dc612641e54d7d8d921ed43c986c50fae1da404493bf1cd1302602f80a30d921ed43c986c50fae1b8c04483550012002c1d781670a8a0bfc16f826d1cd208cc9888c09027e35f28e5c6c50fae1b8c36187d50d5602248e593bd05fe059c0008068a7830f749e053bd8c9e44fc36287d70ed2022473493c92779472e36187d50d56472a9e5c64f1cca39ac9e4c67f19014f1605186c30faa1aac035800305bd4ede27a80890c9e19140578427276e393c6638e49227e11347258e0301461b0c36287d50fae1adc37187110ed24f0c002800900160d8c1b28167278a380418085ab18fa09441ed86790b824f1e1f89104a78b4a4c12c8d2b04be0fd404353c387ba0f5c70083f5252634aa9e0c67f1cdd4efe229865f0c9e19749de867f09e6115c1eb8c2125a24a4c21053bd9cde382c1eb929307ea34d29dbc4f501124edc21380a32772374c36487b50f264ef4213826d262212646be53b98d8a1f5c38886e31a8a39a46a393b8a77b109c9ddcdf5262237ea9dcc6c50fae1da43718427015602bc0448d451cd20f5c17f83ed07de0fd40b28e5f1a7205e402880989ba702243278e651bde39ac33f8b7905fe38143e58dd3046626fa9dbc427015e11242268e611bde028c36186c50faa1f5c35b86e30e221da472b83d7000a351c922ce0525260964697825f010d395e05580af07da0fbc1fa8e571a5e4a4c0288e05248a026a9d8c0051a8e01ac70282330f96374a9d7cddf2526347a0bfc0890c9e3a046e08e6909fe05fa9c8c39d07420e9c1aa835d0e264a2c73a4db5a4c6462c91a4cb39a564a4c70044f58856028c36387c50ebe1b0c3ea86ab077210ac92e415b811200241ae816705fe13d2044c063011232cc0ad80b90186031405d80c71b6a4e349c8833d065201d46dc83390882057a9d3c5e31c05154e30886091bde154c70f53178c2a1824194832d06721254178415b8112193c031815b09f54b3e05186c30d8e1f543e286ab0ebe497603491e3800a0e825c8c557172136d63278e4d221e36ba389c64f0d3b01ec1f5415fa39a02da0adccb301121844304844b089e380c0ad8e4902be387c3508def0aa7160411b825393a6275c2e689dc82bf018c659808908964c5c0adccb30112113c701844b08821844304815b1c9a057c71286a11be616042ab823713a5057e0318cb3011211040ad8e4d0652))) (q (ReplayFast.packedGroup 6 0x31e42e68c74863b05fc18e80630146200436387c50e0e2d8c19691ad058a4b2c55c4b6382fe0c74400824901460e7430486110b020ee40448cc7199a2d8c6fa8de91bf6111c17f917926f933361ce86090c2216043278de3158e38b42ab8b72998f09240bf808910c22d8c6f486791bf52d8e05186c50fae1b8c36187d50d5602240ab8237278a01ac2ab80011c064c740b348619c2e19e4716480182fe02bc22983b9063a200412c825d04be00ac1ce80a30d861b1c3ea87c50ee21d7c43084511a3a463473a48618772193c8f24801873a2d8c708475b815e097412c81d704be44ea18ec31d00c6056c19682c50652112405186c70f8a1c1c8f491831be10c760ad817f06391afe35587d50eb60e8218ec0af0772018c194832f063a096412f844901461b1c3e2875f0e0e1afc2ef91990a8a08dc91a8df08d7f018c19682c5015e378c6e4823324790c766fe8ddf046e462c9e2418385fe26120bfc08900c6193c0c1805d156205fc213831d0d7e178c9c288011c060d9407080b710d617444314801a70a022466583628d7f0c74213839d086e0d9491985e324410d9632784fb1ced0c76213864f085613ec604417f82fe060c558805d0112055c03186610cbe193c18e8365067a0ca4196832f058a0ba443085e30b1a331c05186c70f8a1b6435f80e1246602dc03a8863033a16ac4008db702fa34c2663c0631c12369c6b380e101da02dc95b807502fa3482430c0a30d8e1f1436c86bf087e218235fc4ef1af50d9618e817f03062ac402e808900c60f2c2f18cc70d7e0d944c44cc79c9a380c070923327550d9632783649313193c7088e011c1219fc070898887974e6c1e583cd0c021ce433c83628e73393421f8e488cf3193c17f867f16f118061e58e7b087e39aa1e6ce09087e38121e5c443089a398a18ec1831562018c18e832d05d20f2c2f1930326a20f321e5c31d0306018c19682e902fe2ac404483cb0b1a4c0c1e68441088e38243008e6c89e713cc051460181460fc4279d2450d890f2e1ce86090c260f2a18ec17f03062ac40448063063a178c05186c50fae1da42798739030605fc18e85e30146017404480630c9e39a41b2c2ff16f2210433f80b701c239ea18ec17f063a028c1b28e4d0882393a1b2c6c50fae1da40bf836503062ac40448e7f06421104223937107e239b21b2c44f088639da18ec17f03062ac40448063063a028c36287d70ed20d94279ce011c9a380c91983f11c950d9605186c50fae1da438886e309d202ac0bf818300ba022432786451cd20bfc5ba8b7926e6059c0b2867f0cfa397c004800701e603c46698e7b2216093c30085bb0b5a49fc1eb431d8c9e191422484431cda39346668e0906ba0bfc0518b7516f21b142d285ad0cfa1f5c371876902ce0c740b2417f82fe060c031867882ff0d940c184f302fe178c35f93a91c9d1afe558808900c6193c27d83638c9e39947058e81227e0bfc35f8e6e82ff060c27980a30d8a1f5c3b48ab10112193c3228e3702fe331c7008e031c9244fc1b18e4a89e70d94031864f09e6178c051873909f6393a39cc6c50fae1da40c18ab100c6193c27d832181123a04705832107e239ba279c36503062ac402e80890c9e38dc05186c50fae1da40bf8e011c060fc4725807b0e7105fe1b2818315620174044815700c6193c0bf80dd016e2104435867f263905fe36487b50f2613a40c18ab10112193c0bf867f16f213cc17f84ff1b4d38de1b285e29adb0fd442a43658306018c1b28679865a47b416282e90cf121862778d768cf3028c36387c50db213bc6b643f3889a38da1f8c35d07b90f361e68e0a8797113c250436590c2060c55883cb0112193c32280a30d8a1f5c3b491cd198e38047248e03227e112c7258e4f06c716ac9e18b7518fa0f6c1b18365060219e41f883f3220947360c18ab10796028c36487b50f262184044864f27724c448e682ff16ed4736705844b1c0921861e580890146218436287d70ed247347278e03088e392c1ae93c2a39b060c05186c90f6a1d1436387c50ebe1b143eb87110dc62184055805d011239fc17f81670012001c90f824f0a8a097c9ba4e7f9562382c22386c70f8a1d7c55893291c0d21861dc83cb0306028c36387c50ebe39fc98188611c6139fe05183b90112193c73482ff169d39a636487b50f2602249888e6890c30174170822d0a8a0e9a1e5c183156202243278645089e1124226815b1c9233247028e651cc20bfc5ba8b79014616942d6867d0d8a1f5c37187110ed205940b38d47063b39fc1eb415b8892028c8c586c70f8a1d7c36287d70dc648d490f815b1c95060e03186150c12060c194832d06720bc418e84270796178c2c69385087210d494192332442127c73743cb88564c5c604431d8306018c1948339239a022432783cb063a21846f980e12466178c05b8df10b1a01e443185ab1bbd21860c1808907960c742f1858d00c60ca419c91cd0c9e218471b8e3d227e038471c80b700f2218c2d58dfe90c30c741e5818300c60ca419c91cd0112193c3088609073a178c2c685810aae38f443080e1016d0c760c18063262e0c721e5d1f70306018c1948339079638dc21f8e3ca3ef0f2c0c1806306520ce418e84911c6d0c766d6806306520cbc8fb831c9b5b018c1948339067a36b28fbc0a30d861f5437987e789fe) (q (ReplayFast.packedGroup 6 0xb46031832d058a0ca41978e0900f248348d5825d1be6097c0eb82372275060e18080f10112193c05186c50fae1b8c388876905a2060c1e583211c9a380c724913f1c9634b42d583dd07b6002400583ed02c609440bc825f04c634ac06a809c8797060c16880f10602028c36287d70ed21b0c3ea86b70112193c1e58e4d1c060fc4725807b235210f440e8d2a8797397c0c1432185fe331a0c1c2d103062ac405186c90f6a1e4c7008dff06423844044936b26220d8a190c183156203c47048e0105a238440bf80a30d921ed43c986c50fae1da404486610c9e196c1e58b1715d60d3c887832087972ac416282e124c90c86988832085a303c4180818301461b143eb87110dc60f2c2a68e4d0886179c9d085450aca39241688e508a9b03c4044864f05fe21040b38165000e03a40bc824f04be098c13092ef1aaa34cc6eb85e300a602ac04b43cb9562382422185e7274215142b28e0505a2383a0c1c0f106020224327818301461b0c36286c70faa1f5c3e286ab0dc61c443b487070a9a154c1e58e4d1c9237a4701913f046e392c92683dd0a8a0d6488b8e468797022407882490796193c17f8b7502ce001c1278263253e1b9c39cd2b31bf51b9e04482ff02ce000411b80668aa71534078817f00c6154c72687390f2238022a9c54d0306028c36487b50f2602242a98dfb26561b9a2a9c54d01e2060c05186c30faa1c7418080890c9e08dc2a988010aa228944df864f0b9a2dd418a829c944b38dc73548018a9a060c18080f102fe022403186610c9e196c70892d11c0a0f2c1e3805f1bd60d8c33f886b016e037c1a7919f1b4d154e7048e7b0aa21514400455180f2028c36187d50e3a21a416f82c503ae2c5c12d825f052d1536078818301461b1c3e287070d8a1f5c38886e30d861f54355830101120e742a885530a9a0bfc6f48e03046e155c926454d8c1218442c0817f0112193c5ba8b791082059c0b28b73000e03a40bc85cd049e35742a6825f04c6015469c80d5012d154e0c183010aa637a47008e03046e01e42ab8e64937b075c12d825f24a5154e05183010aa60b1c6ef46e7a62237d22a9c08902fe03c40c185510c1218441ce858101461b1c3e287070602018c11b85530f220e743278e112592155c5b9831918ed154e04480f1030615443048611073a160405186c50fae1da418080af088210f42a98e110642155c38545518c1218441ce85810c9e37cc2a88e7a83071b9c0c183010112193c05186c50fae1b8c38889bd1bd20bfc420816702ca001c0bc824f04be098c1308d1f2502370a4dec6c70f8a1c1c2218237260d060e18080f10112193c6f981831c991b9e97786e690c30fb423346e7860203c46f98e091c9a01e42a9c25d04b2075c12f8d7c860303c40bf808900c6193c7128cc30aa61b9c71686a11bc61c3470f815b087e1e446fe85ab16ea31f44dd8301047608cc5538c7b057a18ac94c470d8d42378c71686610c9e1844304865d073a155c2c08c7316e626e41198dc9049216ac1258e21144a46a414646e78aa60c44078817f1c4a172c22193a68aa705fc2a980a30d921ed43c986e71c3e385c716808909224c4471346e782fe385c2a980a30d8a1f5c3b480f11c4a0224031864f0dce2ac46fe8861221a0c82373ce251b6211049b4455382fe03c49778e2481e303c4215842f085230243738d4487e70bfc1668ad6830708dc0c1415b8c9e48da078c17f0112193c07883f30d42056c4de831d846e2ae20adc15b02fe03c41f986a1235a154c6f180a300c61b1c3e28707063a37f403c825d065a37240eb82c50466087218ec64f227e3884044831c87e703c40ad80890c9e0fcc5588b630e1a33245bb836305fe4daa386c0f107e62ac4044815b16c6055c66643f381e20fcc0ad80890e1a380c6f48b63100208dc03c85451ccb494c16f825f25f51c3605186c30faa1c741f9815b0112193c3868cc919022ddc18a829d046e4cac6fa470d81e202240ad870d1bf638de24c920896c7193c7018e491c0244fc5b14d7d81461b1c3e28707011208dc8cc821d058a2c5a666d31d1999332632793c88e1b184430487431cd50fce0bf80f102b6385c70f8e2d0922389c05186c90f6a1e4c92740f182b6018c078832d0e1a178c16e83f28e1b05fc6be85e300c60cb4162844d1bde08dc96980a3258a3812078c15b0112193c322870d1562178c2278449089a33247308e651c92381405182ff0d8a2dd45bc87d70b4a16b433e86e30e221da46a3816707ae03cc07893c68e1b056c71b85e302fe11346f7823701461b1c3e28707231637bc926870c9c6f05fc6bece1f19a711342f1415b82fe02243088609073a334c0ad86a1235a1d0e2c0880082b7334c6be8ab10112056c1dc864f01461b0c36287d50fae1dc43b48e371c0638041f8886708ba1d0c7254e3799a635f4558808902b6018c71b8e5f85fe333271bc64f1c22320433f84fb1c1535f6669815b01461b1c3e2875f1af936c61ce86090c2216043278e171bc638b47138d1d8cfe155c63b4cd382b6178a5b1ce4b063b16ac63c415b811205fc18e8ab102b61a841dc864f01461b1c3e2875f16c6333417f8e03190231e42e683a6999b0224663c64f16ed2d8e3278e011c22320463c867f0b9a382c91a84471c0d056e227831d073a018c30486131b62056a400c64f1902) (ReplayFast.packedGroup 6 0x21ec05b46018aa605fc03183cd018e0e7491080891b4236246cc855701e10f36330865f0c9e1d0a0c1c089269d05fe0bf81830166154c55883212336193c057806302ee009c07291d102f2109c30a8609044e0b1417783cd24661cdc9158d7a879b02ac044817322420a9c19783cd0c0216ac93c46019b064adc6e043cd9ace4adc6d34321811205cc0318d9b1b4248cc4ac4183811205fc19080af0aa605cc031864f03061804386919b02ee009c072825d079a16ac3d6913f2466398a3d6c85f0e6e10fc730470d9b3610fc6cb4321815e02240b980630c9e11049b884471b3639b40bb85ab004e097470441838c120e740bf808900c6184c0c192331001060e0448553015e05cc031864f0c2a18240c1919b02ee0bd401380e504ba217c06180bb064220fc2d58db723f234c2190c6090c220e742c08e0b103a1eb20c1c427015e02240b98da11b1225643e5929304ba361c68c81d7017649220bfc427016602bc2a980630c9e031c0bf818313261c348cd8177004e039407b8229064244fc6bb86cb8146114611386c7058a48a2190c545156202240638453084e05cc228856b1372028c36186cb0faa1e5435587b7137616ac190867f0bb126ee0638d5d1d0a00cc1e18068937338447058e0f0cfe0f0c606499382fe154c4c94183815e02240b98cbd0922111c0c185ab1cc1264e0638427015e018c327870d233605dc01380e504ba217c89f8def044235da42fc427011205cc42f80a30d8e1f1436c89890b5637c434c8d789313360c34c8dfa90bf109c6ef8d67059a028c91392be8e1b031c21380af011205cc3278d971b4244fc4ac8d990f964a4c12c8d871a32097c051803507ea49bc043417f816602bc2a980630c9e1c340bb802701ee05fc114854510be111c1dc80c7084e03c46a980332329217e2a988490e1905fe057864f00c605dc013825d01ca466c30a860905ea2124223817e8e7316ac6b3417f818e109c044817302fe207405186c70f8a1b6439c85571b061a66166811682ff0e7430486110b02031c21380af01e239d46f8817f1af2077434c4849a3364be241fcdc123f234e234cc2cd0d322cca40ece110aae377a3d6ce111bbe359c33f82cd16651c360638427011205cc6d0870d15621eb44ac470d811236846c48557018e109c373c0a30d8e1f143af92068aa7022403186610cbe193c97787370e1a3644726807723a205dc00d80f70dce02246c892f5084e11242268e4b1c920d742a9470d8e1a178a3adc65f0c9e197403b807500f634642108d6d1b311c3697780890c12184c227844d0e1a1d6c400c7911b351c36044844d084e02cc05792ef0e6e018c3278d97233605dc0518d7701ca1b1c3e286d9022e1c341668dee8eb70224227844d08921824309875b1b321e468cd84a08eb7109c97787371b691d0e03b91d102ee006c07b86e78dce02da39bc08900c6030c05d80c71b7234cc8fc8d9a8e1b0224031864f1b2e466c0bb8d77004e039495781168dcf034c06e81a08aa70ee4168c6bf00d10b1e8f386aa82bf0224031864f1b22380403b815e83070224031864f1b2e057c702417f8112018c3278d991c0e057e91f817681e3498c91a408980c6193c04480f10172030c06280c702fe060c8c38da91c4a01d48d4884902be16343868e1f087e1e446fe85ab0aa626ea0afc4432376057a0c1c17f01e2030c6d6417f85a2018c04480f1018a02ec063817f058e193c0c18d2b1c0646a472585ab13760b440bf8e0300c6022407880c50176031c1638d2b2352392c2d5864f0aa701945fb43dd9bd2380c32786110c121604724855718e5060e327808903060b421b2c13705e90b4604480f1018a031c0bf80c30c9e0b449c68e171c5a0f7471342d180c6022407880c50176031c0bf82c701864e2c65982d100ba2ac46d38e0b131210fc9a242d181e202ec9d780c3018e4e2c0bf938700c6022432782d106ca4f2c02f93b107bb19fc4df80f10112193c0328bfa86cb193c3088609073a155c2c0885f18ee19fc9d842d180c6022407880c50176031c0bf82c70c22182421f8742858f193c7128e4d1cf64e2417f867916ea39dc2d58e6d088e0d920bfd2ef02fd060e17f898501e202243278065169d05fe07880c70176031405c808900c6193c7128e4d1a664e2417f8075107e02dc227844d01e2031c06193451b7103c6044806302fe060c21383dd058e1634350830101e210e495887911ae608dc16843dd830605fc04486610c9e196c1ee82c7270a0c04078855305fe2dd45bc85d11d02443c1a78dc10d230cc45a1455383060b1c9c28ccb1c9d153613189fc87e32c5c57543dd830605fc04482c7270a0c04078831d087210d4665832087970cc457543218c9e1cda18ec6610c9e196c7018e111d0201e4906910f1bf60d3c6e082370662264a078c183270a03c46658e76860348e471642c7944e060e0bf80890602060c190858d0d420b1c18e82d180c2193c3088609130a26fc4dd85cd049616ac34889b8858f05fc0c183210d42163418080f10112018c32782d1058e1e446ef8237137e26ec2e6927b01450b1e051806303060cb41628329065e0c040bf83210d421b1c3e289d9058e08dc3ad4321830603c4031832d06424bbc1628df305d24b046bd432186020c840318183065a0b1411b92c686430c04078818325de)))) (q (q (ReplayFast.packedGroup 6 0xc740b986d3093204ba2aac17d1a7113d63428e80825f0fac09a86090c2216041f586610cbe15547258de91c92380c27a85570b562e3c0ae812f1279155630486110b020bfc2aa8df11cc22e4473a455580b6125417f86010b562e6c33f85548c031824308858101b239ac74084b3095e1802342c6851cf51b4e99c829a8d9b032c8ed81de8d0b193c17f867916e213fc6e046018c9e0bfc33c8b731bf6152c74244af8b3245dc03943eb80c6193c308860919ce33dc6808d0d05fe16ac5ba9119093e16041648cfe82e7178c0b9806307d604d466e43eb889e05cc031935b07d604d468343eb884e05cc18e84af0fae1b143ae878f014604d4259844d084e4bbc0318d0519fe0d741f584f0895f109c09a87690e221b8c25980630c9e19146738cf71962077417f8d47272209520b9c1730bc50fae22c83a0879b39340658dae86ab018c66f80cb1a090c8670886110c1238142c0881d0e150c76031813d19d105ce0b9933a830738e40bfc4b31c8105ce32d8661027e0d320afc4b302b713fc27840898f6a1b4a031c15b02e6057c0448063231e1a82031c17302be02241e6806302e6056c0af86010111057e0ad80630186031c18e8b9506a902260b9807b00c6193c044817700520fac21384ae811305cc0af864f227e056c0448d891b2e363411b817f0b1a10e42ab92d312e905ce0ad817300c60cb417482dd06522ac4330865b03064744190845183a20d4a190c18300c6056c1968061067a4aea0c1c1830bc61824309844f06410f36327807700c605dc072802723a205e40ad832d05d2017419e83cd0156109c8ea80a308a23582300c32d05ba02246c7417382b618543048173063a466c1aa85cf85764bf419c82f0863b0314061815b011222046c2417380c6193c18e807702ee009c12e860102be056c044817300c21a142c68553087210d495885cf0ba24b4411b898f049644f2342ca270c030c74257c64f00ee018c0bb80e523a205e48cd815b06520cb4946832f058a028c36186c70faa1f1437986d90382045c6b0431d82be056c18880891b1a36646c4831d084e10d49d3431d846e02240ad806301464b4c3638d8b0f8a1c1c943832c82bf056c04480630c2a1824194832d06724c6c178415b8112018c327815f02b6364403b919b02ee0d5401480e5063a392c89f83eb07d23924213843d07da1a14051431d8112056c98f8d910c9e01dc031817701ca006c013815f06aa05cc18e8de9156238042d58e030d960f9e21384312742392218ec15f02b6385c044931f1b22193c03b806302ee03dc6a6835523a61aac3ea86d501ca04620adc15f02b6463c327913f00f6022403186090c260c741f38d96863b193c89f807b00c618243098601063a12ba342c6c30d8e1f543e287710db21a1408c8d7a8d0b0ee422e44af811212ba300c089233612be6c68da1018a10e405186c30d8e1f543e287710ebe12bc3428712895f02246d084391b1a031421e86cd1b350f9e8cd831d82ee00a41f58447094105fe327913f0112018c22491690e2600a41b4916d1b2636346cb8d891b1600dc1da80c5046e01ac35587d50e064c1a0adc17f02b62ac40c1864f00ee018c0bb80e502be0d548cd84af063a39846bc91c501464e142488e6e863b05fc0ad8ab10306193c03b806302ee03940af835523360c740519221086610d42488e80863b02240b98ab10e71056e0af817f095e18041aa919b063a0f9c0ad431d82fe057c2578601011205cc38682490e860c04219843507a610a418e8e7a8e874bfc12f864f00ee018c0bb80e523a205e41aa919b01461b0c36387d50f8a1adc35586d90e861e449cc80831a3e019c13d92de8f23028c36187d50e3a097c97047439ad21a646f1470d8e8632fc3864601811236840c18d8d1b32365c6c48435046e031403c808901461b1c3e287070932357c16689bd043912be0bf815f095e2ac40c183550306193c03b806302ee03948cd839d244202240b9860101461ce636387c50db2046439bc7391b0518068e38d788aa738846fe85ab1c5912be0af817f095e193c03b806302ee0394013919b06aa154c27d817f02be2124257455384ba217a257c39d244202246d08d991b1202246c680c5059d129625784a522090f9e6f88d79046e34fa1aac0630186031491d918682ff178c227817f233618243098321889a12820bfc08908861cdc22684271b32366c8f48d9682bf02240b980630c9e154c0bf8d911c0601dc0bb92f50052057c2d58e4b227e0fac7248427087a1cdc9a38e4c82bf057c0bfc55300c6197c327865d02fe0d5455883cd0642060c229807b07ce0fac930939286ab05fc04480630c9e0d54300807b227e0fac6cb802902ed18061aa855302fe018c1e686008e87193c03b806302ee03948cd808902e610d42d58ddf1ace0b3408b86db0f6a1b2405180c30176369c8fc8d208e1b193c03b806302ee03948cd8e8113124e1436d87b50d921d0c05146018112365c6d08d8903061f2c2488d871b3a08cc33f89dc86ab05fc327806309f6154c0bf808900c6193c30083c700f60fac014835506d245b46c98da1250a0ed421c83a30ebe1f1436380a301761cdc8d48d188c0318242a9839d02fe184c30087910e191d0e06180bb107d1c363048611073a160404480631b3636846c48d9d0306038433f855700f2) (q (ReplayFast.packedGroup 6 0x6cc37292690aaa0054022825d06c5155605480b100e50d8e327870305fe1e3c1b1867911c215546e0478f89662f046dd8d350b5605f4473475b8c9e2b7c56b85ab17811c0e7088d211b4e374c70546e580c6198432f8d0d2232341c66f867919d24a4c0ce86d59ba6335a27ac4b30cf213d2357d29700fd12be330865f0cba10840ce86af05fe0c7436a82cd1be636942578d1e8dab35846bd84af1a2d1abe7048da71bbe34846b383f502fa0b34463468d9a6a36ec73b84af82fa0fd446e43dd80c6193c88c8d071a0a337c27f8b70863b193c56f8ad707a22b4a164c07f016a178c91082c91c9637a47018e4926120d742ab84af1ade03b41ee85ab1c0232cc3e58dcf00760c721eec6091bd202d42f18e031c92155c0318cf70c221604330865f07ba2e3c259815d1c9e24f471881a90c03051c0cd44af9bd202d42f18e031c92155c30486110b02198432f864f022a06948dc8daf09660f742d58e0119664a4c0be819d12450b26304807f016a178c30885810c2a0b246f88e7525161b5405a85e31cea4a2c30486110b02198432f864f034a06cc737867f265e31dc17f815d1c0e250c949819c859301fc05a85e30c1218442c09221015202c405686610cbe185437282f50e0606a43ad82c904921f2c949825904ba067412f81d70c0212bc6f78d651b4a4ebc6e1835d01da05f401d80bd001a1abc04144af80c60b3466d8d771ac2358c68b84af0aae02f46c0823505bd1806031868d0c0237bc6738547095e37e2300c68d0c0212bc952468d8c9e2b7458a815d11a118060318cff19ae337c2ab817d11a10b2630486110b020c8430084af059237bc6ef8df905fe16ac346475b8c1218442c080630cc2197c3278d0d1bf6360c73584af059a3a142a58add162a4c740ae9293033a2342381d2d70dcb182403f80b50bc6198430a865b034a06cc372813b05da0d340bf83f08dab0bd46bc82cd16610b2616682c905fe359a300c6010cf70bfc9ce432180c633a417f86d482e70c84705407f80c601fc03c825d002a00740b9912519b905ce03f807904ba007400a806302e6449467b431d801a1a3c3eb875d248505ce0b9807f00f2097400e825904be4a4c3e5867b0e721c0c18e4743803a0054039431d80c60c74680473981c210fc05b470380fe01e4366c25d0d0b007400a9124863b018c6868435063919ee0b9807f00f2097400e92930c2a1824910868505ea19ec38686cd1be235e47368d31018209b2366c65d0cbe4a4c21080790f96096412f825d003a1c0c30486110b0248840eb82490d9a1ce43a193af1be6370c1fa80c10076379c939814d1b491d0e32e865f08420b346bd8d171aee0fd45ad8557063230ca39cd29304921ce43ad93af0e8637ca39cc64f0e722c523adc5571cc634bc3a1c3f5160a17345844739965e0f4458146cd9b0639ec9c387b11cd603b4366467b8c12184c34284a085fb0bf433d91048e0748840318d01063a1c34372468582e6488403f807904ba007412c825f25261f2c381870d027a1a1238ac8d911860c54462470d81c21c2e22080b68e0705cc09e86e58c1218442c080630c9e339c6868cff2232347468341738bc611340b946db827a12820b9d2ef00fe01e412c825f25261f2c72d8685027a05ca366c35d00760fd40608087001a1abe71586ba8d0b018c680831d80c634146718cd700760fd4060812fa23a021a03fc063025e0c7436986850d5e01fc67b8e4b1c0603642d58e31029a124418dc06319ee0e7402f864f063601cc023804524ce46c4492407f8c2a182417a82ff00fe37c46bc8e7503ba03b41668ae515be1734900822280ff0bfc30a860905ea193c36a80d900fe1b345ba87370b560b346fd46cd85fe1b5406c807f092204721eac11d06c60fc433c83431c8904762598d3b059a37d203fc2ff0c9e20b456b8adf07a61cdc2d583d501da37ec0ee826d023a1b6c36c87b50f8a1a5c38a86e5001a093c0b0802f00fe097c0bc80971a711abe03186af19ee054c71846af8c120c7430885810d0a1b4c30a812f05ea0bfc3578df11af239d494582cd15b91abe342831d0da61854304812f05ea4b5c9a8844105fe1b5432786af0d9a1c0c56b46cd8c1218442c082c91bf616ac5788de706862d1a164c2cd1aee360c39b82c88d5f0bfc32786cd16ea2b5c2d586af1bf51b3617f86d524421c0c3578dfb1be61b346d246af83ba0b346bb8d611af6360c39b855701961aba381c0ab0166197c32e8adf07a22b4c8ff84208dab018c6738cdb27463432342c31d0da61854304812f05ea38047038ddf1ace38441668601073a12440fcc64f1c1607e433ec67f163518067088cc10c9e184430486451c0a160440e8add162a2ccc59784a585fa12d4256867b0b4e167c882431d8c2a182409782f500c6197c32e92ef0c020a6c6c88d9919ba36246af8d9b00b203641668173089a02dc03a831d0eb50bee33e82fb09491806097860102e6017c1ce844d09224bbc30a860905ea197c327865d07e6036405b807508421a14725831b1c9a35b469546858c9e0bfc4168841108620f469d83d1059a37c21f9c6150c120bd4031864f19ce336c67b911907e5180697786150c120bd4031865f0c9e19746748e011c0e377c6b3805901b20b340b9844d016e01d441c8835063b10841e8883082e7182430992ec825f) (ReplayFast.packedGroup 6 0xfce0be88f311b6240425288fa842b193c7408d39096605f447941df80c6343466f86d51a0d059e32d8661069e018c6768de31b520c04716813b1c4e059c02280cf00c6448c67641679a4a02f405186c70f8a1d7c1368d69093e492a0b2c0790cc219748f8825882771854304875a8103196c330807f069e04743088609027605940fc8059010201d406780b7084e1104225858107e60bfc10a867d0d8a1f5c37187110a9e001c0ee816703be37ea2a7c2550b5637041988b4887e738446d3833117a102060b2864f221a020210ac54f1cc507e60318d0d19d2337c2d582ff2321059603f811d0cb619841a783f3042a1a14257816509ea37d209dc64f0c2a18242a98de31bfa2b1c1808e2d17362dd45a3867f062e077c5788e270fae0bd4382849f2596387a08ec063023a4a5c09d81418f22340209dc65d0cc201fc0a0807904b209740f28291023a034400e8a27016e110c227813b03f205340bf868c83f301e412e81e500c6339c88c921b2572462c2a8413b80c633b43578e26823b050403c825d03ca096412f807f023a37c47108dd51b6e08c419880c9144e466208ec07f02824a5c32e866100f2096412e81e50522075c00e825f00c6289c08e844f016e033c4008cec823b196c330834f0c9e1ec440080cf016e110c08e8df31b4a07e46fa411d8cf21b1c3e287070cb619841a786150c1204ec17a83f1096604746ec8231043904ee33c86c70f8a1c1c8c5821f046204ec6e6480180c6339c66f929d25720cc48cc47b180c6193c6768da91c4e033c25980b70886389427f8bbf16e20c546374141a52e0502366c07f0f621b3440e43f38cb6198403f834f042a0d8a0a0c07f00c6050468083f30f23053471c43f39c0e0bfc71086610c9e196c1a78db706624b9c3278b43169a39bc2758b44828301fc0a087911002053c327910f00fe018c1f99119026e1a32366c2ff00fe1984327865d051a15343668263017e27f44ff84b307a637d4416c0a303ba4cf22a6c0630c9e44642a68cd6903b018c0a78cec9003193c88787b19c1612cc34687ad80c64a523c8c1410886193c27d82148d23127c17a42158cb6198403f834f095e1a1410a82ff0f1e1a442598dbb066203245a383d301461b243da8745251e047409d8e408d23196c330834f0c2a1824348478f8c2a1824713875b89661a46346869107e1085603e865b0cc20d3c22986150c1237f46d3821507961a34348c13b05e91a16330865f0cba0a340ce868505fe1a443ad84b31b7632dc69a475b8c9e2d0c4fe833104c6346a348c64f1b523494713817d09662382342c64f1bfa34846d38e0b02fa0cc425988f2895f018c3278ce919da337c88c82ff0d21050603f8141095e1a140a68de68e071abc6fa4685895e377c17f807f1bc61984327865b069e36941988b4309664b9c6fa44af80fe050432784af25ce058233ec429255106561e889fa82c319f434282ff03ba1abc73b842901ae389c06680a30d8a1f5c3718711049e097c936819502f2355c07481608d0b1abc705467d8cc2197c327865d051a108433e82ff0d9a1a147128e7704c612cc4fe46cd9a6a1abe259814d0d1b198430a86090cb60bb41a583f08d0b193c1fa89fb16ae098c2598e268cfb193c30a86091a42382c70484b307ea2d5c6108319029a0bb457f44af80fe0504330864f0cb60d3c04092e702cb033c1b182ff03ba19e436287d70dc61c44127825f24da12bc0bc816502c203b469d46798cf238946dc8e7701924d8233cc429014603340658da8895f033c93e43638c9e37f46d38e0b1c1207e619884b309fe2efa040c65b0cc201fc1a7865f0c2a182432e8421033a020424a82f5095d0206330865d051a193c0fc82ff0d1a12cc4708b5716e22d0c4fe8081037a346a0fccdfd1a42369c7058e0907ea0cc427f8baa8283018c6738d0519d233b4066842905fe077405186c50d921f5c3da86e30e221d14127825f04c6098466b8ce300ea013c0a0819501a2336404b80e902f205820a0c2ff00c6337c1ee8331251e0b3424a8cda80ff018c03f80ad0282366466e92970da636843e5929304b2097421a8d871a32097c00a803b03f204bc05e82c9829e36120fcc06319ba0fd48888d9a828301fc0568063028233dc0fc86cd1c0107e60a086af2602380c03f8de92612392c0318cf7059202a405885ab03f20d8c9da91ff00c633dc69580bd01461b143eb871100e6094402482671b9d0d8e0318cf7036e0c860a68e3083f302a40d281b30635050603f80ad00c6185430481411a0237c40fc82f51af20b3419086cd1c0d0c8617f8ae083f305040318d01027638e20a0c6af00fe02b4330865f0c2a18241b182f503f206a40a087cb252609740ce868500c6193c6738cdb1a1a337c6718cd7059a10d401d817d017a234c93983d11195050603f81f903521854304836305ea1abc05480b1064247fc0a045558b564cfa0a0c6150c120bd419086610cbe06742aa82ff0cf216ac57888e7168e05048d846799bf6370469c8d83059a05f446145558c9e19147088cc11bbe34846b38da7059a05f446588c311a6129446c41f98c2a18241b182f50d5e0b241ce807f015a06dc0fc825d0d0a0f56031864f19ce336c68691191a0e0b3433e41f983f20bfc1ea875a83f338446ef8d67059a07e21b1c6af05920e7403f80ad034a))) (q (ReplayFast.packedGroup 6 0x33dc330865f0c9e2e5c63c815d1c6218044a2415fa5de0f9c6d78e170192028c36487b50f2639342f1844f02be393a0b3c65b0cc202041a7807f156205cc7108db71c0e0cc40b3417380fe020432d8661069e07e40b981df06c607e417f82fd01b608621eac1e304250f2e0f1821086c7036c32d8661069e2ac402e8dfd1c22369c19891ff1b4e3304330865f0c9e19140ce83f31a410c6e21484351cf5077e03f80810cb619841a781f9156205cc18d82ff05fa077c10c864f015202ac27d431b8c9e19146fe8e111982369c1988bdd17aa2f0c2528b4883bf0d8c27a82ff1c4e36ec19881de85fb197c327865d008e0114933804b2362108c47088e707a223720b9c07f0102196c330834f03f22ac42f180ab089e05cc342421980ba01ca0fccab100c633b425792eb03f10206040806305fa33da040c08100c60bf4680408180fe020410c82fd81b2198432d82a702a60d3210cc0631a1a018c55882fc81034bac040415b80c60d546828cff1a1610a41ae83b724b1020603f8ab100c6020467b8e4b1c02393c06c84b302b6380c2d5831b1c9204f497c415b9c9e10cc6d792ef1c9a0f3427f811d81461b243da879309e1020603f80630102340473780d902b639d433f82a700fe2ac47038db700c63404330865f0cb619741a68219023a34c40ce828f1baa05f413388aa82b7018c68086090c26058436d408180fe02040ad86e484b310cc21a8e80843303640b9c05d23fd020603f8ab125de02040adc0d902b60a9a0b0c44d2741056e330865b069a047406c8ab100ba197415291ff051d047602e82f722f902060318ce905fe0f7203fc07f01024d2203fc0811b3201fc6c686610cb60d3c6c2811d1b220a6c30a860902b610c41e98d970d220f2a0adc0c90662488c12f815b2356362a0adc29b04962d2208ec07f010236446c48d8d1b0a03246ce821901461b0c3ea871d0de60cc408e938f00c6337406d82312432361a08ecd9d1b0a03243f38d9a810302049d9811c8283018c0a68cf6823b020403f8e4b023a4c0470b8daf019237a4701865b0cc20d3c0a0807904b2097412f81e5266a494a0a0c0c901461b143eb87111c0207742d582510e52275a08ed2eb25de36bc70b80c91c9e10cc05186c90f6a1e4c259815b1c9902060318081023a050209dc6610cb605341a5411d823a01fc327808102c2443c27481b90c2a18243228173027620741ea82ed0d1a12b424f8af1198a38f42cf83d1019a19f432c86c30fb61f543ee87710f32140c894449f96922f7418c8af287ab020403192ab00fe0474040864f02c2443c09d843507aa207424f814d00c61854304813705ea336c1668ae1062a2cf218ec31d062a2c221eac07f023a02040b081730276185430483d505da37fc1f5c2ff0aa904ee09d8e4482e7196c327910f0cc20cbc1a5813b086a0fac0b9849f829a01e40318ce72436028c6e886c304be1f5412d871d03ca4ae414e43eb8cb619841a583d5827605341b2c06305fb1f04674416181020584031814082c30584040807f00c60bf4683814d1c810bf630a860909661a341b283f082c3020403f80630cc2196c1a58161029a34020b0c65b00fe19841a58081023a018c0b092ab027605cc17e814d00c64464683867f0c9e26fc6df92b885fb10d40b9814d00c6446468392bd01461b243da8793262105ce031814d19d9058632d807f0cc20d2c040806302e605843818ce682e7196c03f86610696020408e86150c1206940b94161823a020430a860902c205ce17a814d07a9058604082fd01a201d408e807f00b602dc0b0814f07d505860318ce902e610fc0b042fd8d9a020209dc0632345020608e807f0cc21854304865b069e0204056813b1be2388473a8db7066203242a78e6f03660bd46bc9313059a2b4457b82ff0ba2381c2ee922282770204056865b0cc201fc1a7811d0c2a182409d84e903660bd424f825902ca09ec25a8da5197636a46e08d611b460b34118897f05f912d612f86150c120bd41f884b50662032498983d3244512d630a860905ea0fc425a8de3198638b499682fd15e212dc57083f102ba0c5438a809516110bf61f884ad096a191417e9312893f185430482f50cb619841a7849f0aa236946d38dc11ac20b3433d455187e20cc4064931307a61cdc05186c90f6a1d142a885ab04da377a2a8cdfb1c220b34947449f8aa62b1c99f413b8cb6198403f834f00c604ec3c78cec83bf193c5a18b47096616ac74040818cb6198403f834f023a193c0408df11c4239d46db83310192077c2a78e6f02ca13ec213849e8a9f36dc73a864f270a19fc0518bc5169a1b0c0ae87d50de607020efce211b6e0cc432d8661069e381c0b3c2ff1691020632d866100fe0d3c08e864f0102059c09d816503be36946e084fb166e01e422082591b72097c13d80cd1b4608c492942fd8b4e167c56882fd15ed077e327833103be13ec6fd86110c12112c2c08bd083bf0324198864f03be10d427d849f80f2110412c825f04f638548cc82311bad077e198864f09f601e49b8825904be09ec8c982311bb904ee32d866100fe0d3c08e813b03be0856067920283bf018c3278d0d19be446468383310cfe2f1209dc65b0cc20d3c32f819d03be04ec330865f033a077c6e08dbb09664c9c3468147236104ee32786450662085409d8ccf1a6a) (q (ReplayFast.packedGroup 6 0x19622aac7e30cb1154e3ed86588aa31f8432c454f8fbe19622a6c7c30bf9150e3dd85fc88ef1de423b400d8d3600322a0c697001914fe349800c8a7b1a3c006453b8d16003214bc0c3052d13d631293048997036c88943e380f60f8a04fc075013d026e03a809a8993189c29e422780ba089a1f2c07b07c90fa603d83e884570174115422980ba08a2116c05d0459097603c825c84af01e412b425b80f2096a262c64f0989131e32784c68987193c26444b78c9e130a1d7c05f075d026603a8098812f01d404b409d80ea027225ac6270a7512be3138542895b189c29f44a58c4e15020b8c07702e105be03b816e82eb01dc0ba449f8c9e132a039c3c700e50fce031929087e3036c90c43eb80c634321f3c0631a0d0f760318d0487a7018c68043d180c633fa1e6c06319f50d960318cec86c7018c674435180c6339a1a5c06319c50d260318cde8643018c66d431d80c6336217ec06319ad0bee0318cdc8593018c67b429b80c6342a14bc73b00cd086612f820c83f31a2433b41df8f721c6a0ccc0c523a5065e0cc8675032d06562e3828882ff0324198829682ef05dc8e081c082ef0b34277414181be119a09dd22501471e543a3408186a219a41a4407380fe185430480732336173a039c07f027646048c4832d014646ac056825d002a0cf40d881b50f964a4c12f807300c6020466d40a38276028c03f930b02e601148c4918100e5028e0bb829b00fe04ec19681b526160cf4330865f0c9e0674051817f028224920bfc07f065a06d40bf40a380c644640514177827601fc985832d016a37fc2d585e3235905060a491b082771854304916500fe0ce48a883288147018c66f829b0cc2197c327819d19ae05f4492408180c6337466f911919c6335c076803b02fa02f404181630d6e1f54370407f827638e403f80810282053c0514141827605cc03f814100b205dc054807282ef01fc0a0805900ee198432f864f23a205dc07b81a1019e01ca09dc08100fe018c09d814d1a02028e0d191d1031a05e48fc80630c9e33b495e8cd719b200e40ca80830d721f5c362867d01463414219910f1a0d0656031825f04c64bfc674413b80c6077c0318195010204ec558865b0cc20d3c03f81532336018c676929d19b6337c19881f919b2039c10c81af1a0e10cc8e3421980c6466c66d934b23a107e60318ce919da32c4330864f0c8a197497980f719ae0a348b68263262a281c0d78a1113f216942d682fb1a0d04ee031813b03bf054c67b413b80c604ec0cac1531a0104ee03f919b0c2a182417a865b0cc202041a7815307e2055c2ed83d3233601dc031864f19ce33b494e8cdb19be0b3419880a30d861b1c3ea87c50de61b6409a8cd901ee1d9c0ba413581ce045a040c08100ba01fc8cd80770c9e18543048135034605dc013822722420bba09ac08100fe04d47258e3102ae018c67b805d01b22ac470081830bb6089c2d580271c064a5c8b6413581022ac402e807f2336198430a86090cb6197409a834d05de2f648be9356826b01fc0ab813b0bb6054c0408ab100fe018c6808ce9026a16ac686413b827603640c1413b810201fc0318d01026a343409d80e103070bdc153415b80ee06bc386413b80c62ac467485ab086a34141aa80a30d8a1f5c388876902762f6412f82510016076c1ec8ce307ea22ec66b413b8d921ed43a286c50fae1a3c03182c500ee193c197831f0cfe341c0d7849102ee4ccc67f80e501ee338c1ae8cd903b600fc006413580ba01dc327816125de057c0ad85450bce08a405a802702ed020603f80770c9e02040d18177004e097403f80812336185430482f500c604ec3278077034605dc009801b01ba47e40ab85db233604d4039817380c633d209ac343029a0fc4031865f0cba339c6808cdb19d20b341e885ab026a34349778420810301fc0408e4b00c633dc03b86610cbe193c0b9929304ba009c0ba81a1028e38c20b9c157263e466c30a860905ea176c70085ab1c064bbc72683cd0852028c36387c50db238c40318cf7028e4d92040c07f2336185430482f50102016406c80730283011c03b86610cbe193c9a04135863a2b9a040c1570bb6466c03b80630c9e339c6808cdf19b60b340408d0d086a16ac67492ff0f964a4c12e825f19c6335c01380bd007604bc8b683d1035e2c6c33f8d068103018c9778d0506aa10a405186c70f8a1c1c8c5822303ae077412e8ce880ff02046cc807f15621b4c0b08d9706ba10c40318cdd25de057c6cd8d9f076e0b24065922c810304d471881350282020209dc32119ed04d60fc80810c2a18240ca813b029a04d4177817303be39120b9c6150c120bbc1f892eb030504ee040819502e604ea0cac1f905fe05cc040807f1562018c330864f0cba33b417e8195069626145a1829513fa33d414481e304310d2e03192eb2231065603f86610cb60d2c10c801503290bf60318d0106ca34320cacab1032a034403a806319da0174330864f0cba08640f18ce30512098404b89fd039644ac88c421982c201743048613044e0b84976419580c633b468086610cbe193c32e828d19ae1534131910f13fe27f4210819483f3020403f8ab10f5a37fa0efc3eb1c7105ce040817302cf03740b382a682e7053c040416780c60d0c67a415f8aca177a040c1671c9601fc5588e010102057c70185ab00c6) (ReplayFast.packedGroup 6 0x4dc03a8077171d09963268b5a83ab21dc2db887c826320245e88845015a0c940ea87f9105e133430f864d00ea01dc13285530e9a0cd40dc886702622dd480942658cea19c403a807918de206c146828f052607d4199874d22ba13d441041d59012133433a86710c3e2f44422864d022a01d403c82b30c5e07543fd82d70e661abc98685530e9e43cc199829304ca0a343fa41d5815a0c945e880a500ea0754433813116ea01dc809486780ea01dc5c88b9490132f444228115196e219c3fc8c7306322022433c845026604fc433813918ed32de15982ad1041219e5ee886698e718bc6394b9197223e4c0c08f44996745243f64b95972a4002658c6a705ad2f063428bc098f70d745684c7782ba01d403b8fff1e7206147c34c7385ae4534353c6a70fa531be2dd8838984311ac2104c09855a453a5fdc0210022044a5fbc4eb09712f7603d807717b311e42614bd180ea01dc0998139032d1ae635c87ec91a311c4468854e978b26242424bc18fa618f25cacf89030a3cea5c8c17b02fa3c7a5c7d0131ebe06047d54b759ebe05f481c4b7383d608a24d2d3952366045a04dc0510135267e4d789a50706267a5b1c62522ba154c13782c296b716ec12587d9254e0c0a5abc6630cb62d3e0f881f30c392d360f182288a77076429d4b4781ba0d0c1504b4387ca1a74271885e9673090c84b4b37835a05ba598c6310d052cbe0d380b6963703740d480b6962f16242c28c00962b4b8c3e34b09a20218f2582c3f507de3c82581c61f269a43da57fc0df01a23c9a163c2c7074d2bde01883f501092bc625983d695d716ac1ec4ae796a21172572c67b0aa92b7e0638429238d2b768858f2495af039c0768f1095a703fc8b54ad18a7a1ab2563c53904252ae602b802c954f145c31c861c94730a7c18585c7011e0a3204fc4a50b86171404f4a278872151c1d14a2581561d0c114439b888a0e6a508d2310235281e0d6832493fb135c28087990f361df4991848b090e0ecc2f6863c93f3074c3a749d9863243dc87e9156937f139c04a81a0937b2b2c4b78591157526ee285852e8fdf19ec3f7439b86de0eba1c8c391002e0e6a4dcc0510816264e1b48392931319e42aa498589d6133c28145f78efa1e8429685f7090925fe09389758c7612824acc63b05dd24f6155831705ad249631d812705dd248e27484c491a7145401648d18efe121a465c62b2299231e3e4914c91771e643cd877d11574c8c24385ed2299220628a8513005921ee2438485020a0dec0d084250372114c283485f88f213123f1c4d10fc5212641b83349083169c2f4914c907f1f6415692a7061120f61568308903b079412d4801a69a45323f4c1bd03111f9e991914c8fcb14342d947e388e212ea3f0c43524a11c8603a87208fbf004c106408d89ce023418680b700ea06723eec4e309851bd60e086f501051f6e02880988faf014c10947d586ba0eec1d182c7858e01aa36ac6d5226e045a3e6c039017a1f043e2c1350f87482c35b47c1830a020a3dfc62704251eee05f83f9007a04ba3dcc037076a0e8c1638068808b011404c44f789ee11e425b40fd835603f40b747b78b8e108a3dac0830dea070a3d8c0d90f5b012c89147a7818200f41fd80868f4715b42b9861c86e70dcc1b8861c8f3f0ce43c9479d868e0d0433b4797887e0eba3cac1d91a8645c410e479381c20a9a3c8c42d24a10cfe19f86768f1f00c41df83fb00d21e0632080848ef3482c8ec471583ba497c96187148eef06d4895476f86ae0e823b4c1c3010a1bd694486f48ecf0db41cb475f89ba169a3adc44f0bc91a3e34786ba8df3099c37c4759855a0c0a3aad1fd00cd1d4e1fd80848e93046489a85408e8f10fc232474581a211aa39fc5390b390a1614282830ced1cee95387d88e7315142cd4737a4a20f24355876523c601aa39ad25123b11cbe9288e728e5305e4089471b82324d4c0b14719803a083238ac21d058a0c92388c44d22291c1e1ab83a28517113405b4287851619cc1434703a26a046235ec0ed0d761af491785db022e070416286ff865e0c9237ec367072d1be601d81db01062ce412846f1a3861aea377c5a70d1a0cd21b6c36d06d61872375c04f050a106404d42f380ce46cc27742eb85d6183c17946cb80ba1b2a354c6470d511b9605e92728dc7017c89840f1886203c2370c36f22651b6e06393768db310b49c146d58866490a369c64721fd1b4602f87388d9b10ac90f46c98c9a4bc2363c06322311b163238a388d87191c8ac45b38c9216ca2d8c6490b6116be32485ae8a63188429842c18c4a0b0215fc625057d0b0e31282c28917188c24544898c461222243c623090d0af631282bc8d03191c34043038c9a0c0a25dc64b097512e632584b88613193418443078c9a0c1a182c64d0609190e30f8642890b188c24246838c8e1a0a343c6470d0d14b6310852c8a5f188429746b98f9a1efa357c7cd0e69154e3ee85528d371f743b746978fba1c62349c7dd0dd514fe3e2853e8d231f1437f468f8f8a1b4229dc7d50a751a363aa87528d171d5439f46858eaa1cba33ec7550de119ee3cf879c8cf31e7c3c046598f3e1bba322c7b90f4d18063dc87a28a871fa42a145fd8e921e5a2f3c7490eed17763ca87b688ef1ed423b45db8f6a1be229ec7d70a79173e3eb87588b5b1f5c37e45a78fca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac40338cc30306006c00e82b8998f14e4299805f00b6331c8de8fd4998f189c02f92111a8641e47cd8493091a066430e9067198e0b649854cc799da41ca444c2c505712216315868090cb071402c805f08aa11640a58e9f00b2017c02d8c771d5d216e2e380950849071622a8459076e0ee41d888850c861f243e3877d21f6219442d84d7090a17b423a8473198e017402d80591d4e22240e2868099b3498c1d44cc782321b7c3b287398e720ea2432c885076e190c3e4877d0772016477983b108aa115c42d84d7090a331c2388864998f0edc1dc805902963a8c66c8cc719f6054466b4cfb8946039c41d81191d761b5c25f924507ae3c1267bc31522c10f5e1ae83d699eb02c400d916a99db0b345084ce9816602c402c864f09f60f9a673c7c919c7457415e4cdf840613d23f9c7f30c85337666e8e8b03023ad266ec18502f63a22347c0850d1e043266dc05f00b23bb41db8ef299b3017c02d80591d660edc7574cd780be016476783b71d91333e01b80690712173c3564ccd80be33341dc83bf1f69333602f80591d3e0ec474e4ccb899e1aa2664c3b9077e42fa663c05f00b2331c87683c31dfd331e1dc83b71e1933162e286768f730d5c3dc4cc380be017402c8edd20b608f48434cc180ba016476f905d047a422265fc855057932f61978bfa99771a343f849bf861e26fa65bd15d057d31de07391c698df139c1c94bfb814e0a9a5e8c4e50ced2e563c19318846b017402c8b95046a417411d8ed4846b017402c823504823b7a5cac05d00b23c24852823320fd2e4611b823320c92e3e288857e96eb003c00e821296c702cc053846a901319bc4044b5b802a089a5a3c6b10ec20ee492e4ae589ca0682468c1d9043d050e22d81430ee9220e89783ae90fb11341d748778ad62d32437c36907c521ae05f925e90cf459c113484d88f60ddc30e484589c60f7c27b483b81da05ec38d48398c76187241ac50d0a5920ce093863b106120a62f685ef105120c623c84b707361282413c30f0b8e02541464823862e0cd240fc62516b5206676c908d076a423a40ad083212216ac84c4805910e20542ca884c8fff153c0e982bc8ff3187c26d88008fef42a47b48263215d006600c884484cb135c31182b30632099200cc019110d153628586212209131e57285028033006443741378a9a023633c84848033207c09b812d098e0064046426f89ce1082046c12d098e18bc30f864d00ea01e43ff84d70fee45343e4915d0aa613d413782691ead0066159861f0c9a02bc056801900ea01dc18681d1033a065c04684cd09ca041441182bf0d0a169c2e08826898f187c3268c6f0ff20c3441984d70aaa19e433d84d700ea01dc26381b9033a065c2728818898f135c03d80750a0e140c27484c709ce1394418883508e2201424244c789ae01ec03a8077033e131c40cc105107104de09b8833103e04dc31784db0c3e193440085bb10b104de40f812d09b6206433c81790c9a01d40108011026e042408984870bda453478e8b630f9104de26d861f0c9a20ec87b87c9026e154a40cc61f0c9a1f442aa90f718dd20161fd83ef1ec91fce3e4915d263104c69a181c6825b04b444387f3108a04c440f43098fae0afa098c1310046089c185807500f220ec31783090b8a0a3c0fa882b09ea1f5e34287d322990c2619c834306120c2c03a8079004621dc3eb886b051d0c2603a8077032e2014184886705fe2062435c8150c5e16d443e886b040620aa435c50d102a16448814131861601d403c828d050e171409848558c021caa412c2ab057d1fce4228887025a20945c788550fe6054446848558046097c008820d10d6008c113825f00f201dc80490571106215482f488380ee01e48048023044e0ce45a3888290d7008c113825f014a01e40fe886b17222dd476b823d054a42025bac07500f208cc5ba8ea91d1a0ce45a38ee31d820b340be87f8972305340a383090fed21ae12f80a500ea01e403b886b1e6d215611b8ed1029a2152369c61f06321b4a40cc07500ee20644334b8f849621f25bac23304623b825add12d09e923465fd830890ab21544024883910621543fc48ab8f92457427a486b84d60a9480748578a1a14ba184c0790612215c0be81811f21215e184807500f23c640bd8f4290ab01d403c8f4d02fa408a429c4d70c3e15542a786791155209e2dd8856904b0c3405780ad003201d403b81d1032e06740468105099a139441193190e5a1a1433c882510a620bc42a48258c9a187c43548238c9a187c4118825104e17044684883a0c23f4c166905690d717042d34839890e11c441a482f88e2121a414c48710430afc3c1c6850f05206e00880230419206640c82cd1efa3f240c28f2e825b04b4443481980ea01dc7fd8f83030a3cd2404c7bf051d0c2603a807900ee3cdc7fe81851f0904b6404884517a204b440284cd015e178c40c881b00ea01dc41083091e8204cc09c8f8f030a401a410c07b00ea01dc79f813302723e2c0c290048613187c326859f0b56169c3458cb70611206e41c8319110520664228bd1025a201403d807702ba206423c8495093d2066435831910691fee14680a5054d1f5621887d48feb144430e41318022008c109412d97a22014056880902620cb4096474f8c9a154a09bc8190b7620a2096c1370cea199c096413790ce) (ReplayFast.packedGroup 6 0x71440683c3077e05dc66382cb01861af414b833903861bdc9178135058a0be214bc2cb101a331c15083bf078605dc1af86bd01ce32f414b435f80be01641e8805d003e003c6f6909b06be428a35ec05f00b20f4402d801f001e35d47f58ff306bf31bc1cf42978066017c95b8297059a08cc86b90dd16ea41ca150ccc716c62034165805f00ba016c862909f1fe2039c5fd832f06720d7c95b4177998e2d8c40682cb0186041402f805d00b601640aa8d771aca427c7f8902105420cbc19c817721b50a8602d805f1fe200cc6b9805b00be3fc402e909f018602c40538d4320ee0a8413e87cb04be3dc4855808326b21af486d4d77803602c40b74d7381ce47f2663cb63059602c402f801b02f205ec663816f2041331e00d817901620b2c40683bf02de331a6b7d1fd033135b600f800f09c60e4a663c17b02f2030c02f805907a2029c02e800f1b2a331c80690152036026420b840b0832407c1a28429202235a690881989acf0c546984d65838a200a6b1c2cb020a016c02c81549a6719040cc4cc39a66017c661823320cd1c6600787189ac3029c19f82a09abf02c402f801b02f235760b78cc6901b016402f805b1d5e0b2c77681511d92039c08c922f0dee2d8c77e80cb038a070c0bc880c838b13fc0e2480d8196016402f805b1d5e039c08c922f0dee02c400d91c708aa20340e14ccd830a33326abc1dd0a7934be01c8ccd817a0212406c17b1a5d1da60c287688d1f00e405e868e859702cc053846b101a0b2c02f8059199a3bb477583b11de1355602f80591d8e3b341d88ec89aa7017c02c8d531dee3bf41de8f009aa733cc77d83b11e11333640682cb029633326a6c3b11dbd351e74a83b11d25347e77383b11dd1345e02d80591d5a0ec47584cf3876e345a666c059199a3a82406cb6319e60efc406805f218a052c7dc4d19859a4d9a682c26b010d33ce40682cb00be42fc0a58fb490e71f3c321480d87720b2c05980a700be20342358864901b0b2c1da83b902962d8c7db42d389e217f436f42cb803e003c1c982cb02960b4a1cfc81706890b4e6798059063a20344398437059634ac02e805b1a320eec6828b631efe3e941698f27082e10641a28d391f510b4e02c831d1a562d8c1f6839f1f52205c169834597f60cfe1a2833e85a70fb4058801b09ce138c0a881711f2e0b4c7c6439f817600c402e8fa5001e007411b839f025e3e7412f85390421341605980a71a09346602c8d1899e720344398437059601641dc8d1f09fe33ca68fc05907da1a7c0658cf382a23a5a34fc69f08bd21ce406805f16c621cc7dc805f00b23a7c1e18fbb085a031c02e8fa324be4a842ce85391a863e6a677c33917f521ce0a582ca90e3092c87946a58d4a190a169c0c305a50b2e5b18059101a017468f843705963ec47789093077643445ba814520de40f406191bc8597203468f805907720edc74d81451d8a032c27f843700b2016c7558cf319de017476c8871059633b436288729a3f203402f8faf218a051481d84ff00b2017c7768d1f2075351635284849a7718f48af82be9a73031411b8d35a4a2471c355800100cd1e5611987949a670a4c11b8cc29a632c545334d2f82de3ada696c26b24a50e7e0ec826b025e021c1cf86bb2586087a690c0591a420d925e0cbc1104934ae00f800f0c4e0e5a692c0a705493486059805d00b2007c389807380e60f4a417c4d1105d347e00780c300be017400d83b9078643248478b7520da350c35885db0e52070a3ebc7d72631347600f800f072e170c1c94d1ba07a0ee481d4cfba0860ee4822480d901a21b21b0c7c922ba20921afc2cd21b50b4e0be8cfa8597155c92f9257075200241b0835f24560b4c1658d078c7a150c3e3480d80b207144068d071a332d8c7504d1787663be2686c50d0b6e14ba683c80d0166029c2358d069a1714442644d0780b207140a58ef093fb16742cd85110949205e053859d0b8a0a92406c8170296071405980a7101a27f41dd8d0588d63f02674d15d058527f60e280b3014e017c4fe480d838a02cc053805f101a27f62358fb8901b07141da8b631f6e01747d28b751f3a08cc4064817838a02cc053881708d63ec240bc145102d222644483c1076a4322444d0bf0776430a432d0c5076a430240bc1c519d2017402d801f0036003c00e8865076a0eec5b18e3b219e424c7f3903d21824344249848d01860e5c5ba853320de222430e480d902e27f440648658166029c02f845988d643120e2cce900be017402d8059003e006c007801d08b207144328e351dda423c7f290c70786332486483970926123429985390c3a41b4444cd430d56482c444811a9a03350c8368b758a722dd267fc53904fa084267dc03124e11a3e0c2868e998f331c80181811e8d331e0c2817b1e79219643283bf038a115422b845900be017402d801f001e00740a58cc7072e33347f5909b01ce046436b913525121ac46a1819920ea42c467d8210998f331c1df805f00ba016c007801d199a3fac84d80e702321b5c89a92890d62350c0cc90752162083467dc25f04fa47ac7b54cc78786017c02e805b001e007466390a31fe63eec07381190dae44d494486b11a86066483d90b7041a097c13e91eb1ee5331e3138ce9014e017c02e805b0a6614e46638fdd21423e8c249848d0066039c30e8119226a)) (q (ReplayFast.packedGroup 6 0x1d941d4854b073e3c2211ac0591e0610c415040838132007c00783930132007c05987131a560a042038409068a026420583ed0106018c1408151012e0b2c02c82351d9a3b0c745842b19ae033401c8059025e09ac5ba8ebc846b026420583ed0106018c16580e7012e016411a8e951d1e10ac1be4235859608660738218810710040414219830a1bc469741998c0a17fc250409996c60262098c0b112ba01fa04cc09700c601640cc8d1f050205446aa80c90596039c10c8099038a04c204cc09902a2355406480e70162016400d82350d3248bc37b81c102f205ec0b78eb8846b01640a88d551dea039c9a182350381086602c80630332025c68f8d53050205446aa832f06620b6421582191de90b6602c80630332025c68f828105b20b2a1bfd2db049d0b660a88d550543032463b423580b2006c0bc817b166e3ae210cc05907ba340c0588439086e3c2c783875b065615842ad82d9091a18720ccc0630502054404b82cb00b22d8c6aa8d53102e34945fd89fd04be0cbc13e8d47007206140b8c0bd0de9026602e80591a9a3b6a041c0b3014e1192031cb63012e0eec1dc83b5059600cc031828102a2017429e809906fe030c0418171214a42746b98067073e2dd4660417181860ed41dc853d054205c40cc8d7300c6350c1f1419981860ee401980e7046a1d520b8c2a1076a0ee429e83bb00c6029c0b890e70dd642e413e8d6082e30ed41dc853d00c6039c5ba839f1ade42ca041c3b507720eec0b880831eda2dd47bb4083830a030c019800f003a4d8c36b92890432020a0b8c3bb0772039c02e85ad033242940b8907e8b5b030c1dc805d1eaa34a47a7419981860ed41dc853d0066018c07381990eaa0e7c6604199876a0ee429e806301ce05c46b9819907c70e7c834437f876a0ee429e83bb01ce017c02e8cfb205e41441bf8f4916ea05c4813437f86fe2dd4813437f80ba40bc019806303b20dfc20c840b068a413c81b835d15a206620b8c0bb1a510266165809705020eec1dc83b500660544073805f00ba007c007809919f640bc828834116ea0e4c7a49027080e02ec6a181d918f6413a04cc09707760ee416580e701320d0408c801f001e0e4c1f680c30066017436b913525121ac466680671eaa3ddc1198b751e9d0266266809707760ee41da82cb0162006c04c84e709c605c480e883b02f6201c3fe864308e2351204cc097076a0ee406184cd0596039c059801f013213941f190e50862471a04cc281012e0ed41dc83bb00ba427406182cb014e003c04c8f6d030a200c40386430fa219ec280843719da34e486c8cef216514f66958e5886fb03248e34281812e0b2c02d8059001e00741408eab01ce2d8c77883b10856336c77585ad1dca0df401c803f1d2233fc769437d8d9e0fb402c82810596016c75580e716c63bc404b842b07623bac2d68ee506fa1b5c9448d6319b6017476c8cf102e6029c68e8b751da6076429e835d1dde101c205879d1d2203049b680868d9f01641408b631de2025c1d8837f1dd516b602c805b1d56116606691c6882f0fb41c9437d85020164165805b26c63aaa140c4590186031405d809707720a048568f5b06fa40ca140c0b3014e11ac02f80970772219422c80bb1ece030c68d8e3b00b205cc1404341803e003c20b83928503029c00782a7054a07441a383410502026420b867688b3025c1dd83b900be017422c8b6310ca424c8688d430b591af6200846488b3025c1dd83b9059600cc05980a700be017402d801d0d5a4a2422c8889212e3fa486880e708ca0fb42008413219a3da41ae80871aae097c12d90a888b31ab422c8b630d7a0b2c04b83b9251200cc00f800f072602c400d83ed08163d9c0428179030205bc80b46bd8596025c1dc805b1fce039c02e90930d5600cc865835d0a7616b65ba906e88b3025c1da83b916c6430204bc0b3014e017c40680970b5a332422c45ad901a017c04b80b3014e16b486483c308b116b604b82cb00b6017c7f280e70232203404b805f16c64314063805d211e44d43588d0086ff007c007839286fb02cc3a2435f84d6020a04bc151012d0a5e14b83bf078243aa14bd0df078643820bbc3c11ca9025e40682cb00be01740bb903b205a025c81a835f1a4a0a5c13e90250466029c02f80b310161194407845720910a5e692828100be36cc02c83d1068a105420b829686bf017c02d8fcd01ce01748168033003e003c7a380bb1abe0d7c35d8083010a097c1f68719204a350c0ec86ad0a7a0df41c9904286bf017c7a380bb00b63f34073805d205a00cc950922f00ce350c34c823b204a41048258b750f3e0a5e82183bf2091025e165805f02ee2034058801b052e05e46ae82cb101a05dc02f829702f2017481681990d661c8c11b80c5014e003c69e8096852f017c02d8fcd01ce017481681990d561ab42d686cf25120314019810d052e41241af904307020dfc0428d571e8e40c46df853b20490d7e02f801f001e0e4c1f68413010a3d1a14bc05d00be40b411b801f001e007422983bf078633ec8258b75072e409428e81d9040e097c130825b206105de5b18cc702ee2034165805f00ba016c14b909f1fe242d4150c0e71add0a5e40682cb018600cc02f805d077e0f0c0e281c30dee4a840338cc3052e066484d8b7521450a5e02f90b116ea42da0bbcd630542) (q (ReplayFast.packedGroup 6 0x18e428c861c9b4f081410189629b4b369445b84d51549369626784db116931be30f8c6e9b470aac1844da18c3e20026cfc8f3099e23d231fc61f0c7d31be6b7854f0bde31ba619c62b0c5a30ca6cec1fd1381366e1558cfe9b330c5c87b8d430f8e13f487d86c29b2f06f44114d958b7216dc6094d758c4a154a48ac915099e135448b4915987e136c48a46a38d4618f2584c5b7161220d23d2c2931ae9023604687a492ab081410189549b23137c6c848538212214a290c5212209364e1c284849b23134426b89209b1f015c1cb4d8d8c5a35ba6c5c5cd0c621a026c4c4711789231e15587bd118d361e1c385f69b0b134426b8aa4983b134426e84d71839146e0de851a9b07137c4854d818bfe180c2bd4d7d83fa26ba410c8210915259610189649af7135c46648d3895e13241c788d29af3191c3158d6e8feb18ec3fa4bc58c462f126bbc20519cf339c87b4d7583720cda6b9c67f14ad26ee4dd8a809ae30814616c2ab057924362db890c945f16ec2dc89e4943328642df85bd1435286651785c1185924362dd85b91431242e0848a7889c32434270890b09b2245a270c4db09c23042486c4dd09ae137c4864d17837a1bba67dc293051129e64148d169377173453c451b862e33ea1bbc3770a35228610189ba891322842444d6f8c4a20024c4c989091535b61b7844507c935a62db855299cf0aac6734d658a2218dc30e4d63887a11aa6b0ccdb22992b0656086c49abf0aa467f4d5d8b1e2a126abc69d087a10926aac73d0fcf18ac3f34d538c3e188455e4d4d837a351e189884890a3003c428484f801e213a6a2c1bd1a870c5c4244d3993fa12ba699c02704b9347605a8d1c9a5f055c41e487b90f6190a695c293066d25ee4bd914c8fcb16dc3f24d298c660c5c34141c9839202da43dc4e70f921f443be867b10f5341e324850f0c5a341a692c64d181318946044d21862a299c8a587589a3f4c648af8a6683e7112468e41e583e607942644d1d84ba00ac34e4d1ba2a61a0a68bd14d114f1f248ae877d114d34162fd84869a03037c2354cff99ce190a67dd155104933d63e4864299e725140848c5c99df17346014ce98b9a322a66ec5cd18b12b062e68ac099b733a43e44cd788fa1872095c12b199b11f40814cc989d634c2663c0cd0e5d330e00b821299830a7c1484b15962a45321b0c36121ed212642490f6997b0e3c10584a498f7252c0848c6298ef1cf4637c1d3057d2fee30f862315412df60d180b696eb0e3c2124b638c8e154c3e48a66968f1f2431e4b37837a061a568c0f702252b260de8bda942b16dc49b49d99b7a39f427f8e78933b2df42e68b8492bb16dc62948a7890e22862fd82be907f193441f48978c8e18ac400488da69a190a445c62b0c5e18a417a8a56911343dc52b486d8c8e19245644345957616dc56240b381660d120a1c0c70285219631989d88f6b02f43da435f81920d7a041c0bd01052026335880890b7031c5a3429d819a0a72078c0c701e11a662298698908f00ec6824817877633ca407c439108d1d4e06087528f8300e43e0478f81821e3a36cc0cb0db12036064938e8d2b00c434a4341835e0d02405c0391999201e273885a90070c5c36147fd817647aa3b4c64f02ea00a48e780b50d3a06b403f40b3803602c48b6805b00b20c8417d80ed00be0f4400f864f01661a741e984311a42017403f928d253a4ad419642818abe0a023adc55727891d5615e85fb09091d1602492a282ff09840bf47198892178237ac05302251bc686690d50b5642a2375c6cf193a16f461a46cf8b7216dc617469987720a5a348c6390a2215ea2d6c0d9054d15861c383851339011606780448ab70794108453b818210bc097445989aa458a20cc61d06da105628c802c880f18ac50a8680873f158c43e4341888e12fc27d42d985b20d044508203114d0d060fe81ff11710b664458897040a2232165c6370af50a0630586030c22185c0e2d1670451025e2de852c80c7155c10f400f80b601640318281012e003c0e281511d49071605980a708d60ee402d81511f9d003e02d805900c60c841408097059601740e28033076a0ee41dd853b001e0fb41a082d916c63f7c7fb8f31073e33346998fe085b3138c67a8b6307da017402d82d91fbe3fdc7988fcb080e2dd466680e91fea11647eb4341801e10641a0841505b1106605980a708d60ed429d80c30772016c02c832100ba0b647ef841908160d147fa8fe1086235a2007c0b3014e007c007846507260b6229ec4e70341071602c806300b62d8c75881c510d90d7e0c2835e8a77016c6958d7088131aec348820685b3016c68b83b507723fb211ac46f090904c626884710909026634090fd2299020e01c876880c70b2c0738281012e017402c801f001e05440318099010608d4098807d0072030416c84091ada0e4c5ba8cf507da139c66e8d65010a3afc7658ebd08b31adc1ae853a88130b2c04b828100c6020c04c8235026201f4229801f001e0e4c68e842085b30edc02c8cd71e0a0fd410c4131812e0b2c14080630132020c11a842b0262054407382d90196471a1f1c6a30c850b6668e842b1a56039c02c8e8b06820d1422c8ec2846b054402c801f001e08d45b18ecd082e086211acb63026234ac0a880e700ba01647818edf1d9a3a54218835d068208d477481190dbe) (ReplayFast.packedGroup 6 0x32ee06583c88e9743cc189874a904732ec4114ecd8c46137c2a945858b0a3b344ed4963939a25c410289629d9f07f40ff8abc8b0b3b3c2c289ca93bf277c52781fd13e5277e10181ff13bd16162c289d29d9f162c2c88c9a9d9b327c2c38ca69d97164c64f4409807609ac20488469d93090c0374ec7846e1c220b1c0ed02c53b16186819c969f2d3c12d42fb8ed20bea761c03100d13b0615983049d7f06bc0b7429da32e0a7275ec049042608342e284b49d7707ac113400b80160b7a6d7c369183936b66d785eb1b5936be6d7863c918f18944634e419d6e391c7204eb989b6131a75bc517075615fa35cc6b922ad3ad619180809d67015c72f49d793ae16e44d44cb38c6632cc361470b81b601640da870a9ca710c472940e981d2058a3e2c7c510153aa6754874c9d63135c53c4eafa61a1d347164ead86263a92755c4d90aa514163e9868d0fa219ec0df8505019a0cda754d30d1d493a9e08488249d4b0ab418242d585660b52751c1570d913a861da90e69d3f4c341814e9d89be122a73fcb4f04b938ae2bb822886bf00e41af485b8856216a6c8c0951c5516be2db85ae922b364448a4cbd8b8e32f241ac5b71069211e05f88468f8302f43e04e6b8b8a39fa5cdc6471735354e3128d52883f193c735858d227e01fa20ec41f0ce21072117c3bf045d1c2638486b100ce000c10f42d190b60ee489a8119001200041684e978a021fbc8ab49898c46262274ac29f016d134e269854e9d27042498c4e9180aa0e4a747d1472631286650c8e2c9d1b06f426d85029d1732a42dc8c3899830974147408b81163302744c07500f6108a742c07700f6130a740ce471665395618a8e549bd3183430781029b1313446c4433d867a01fa5f2cde909ae13745f24e7f8a2a082426441e583ca097223dc63b08f520fe125883e9a370c5468d84f486770d9419d82fc9cf70ab473449f983fa27e273bc26106652e6e326864917352de6325864d16f139d62f7915699af18dc66b4e738cd206826ebc3151bad39be8b5819c9cbf01ec72f4e6d89ae26d2731c64f1cc539a618a83049ccb135c2834e639c8e20e623c8838974b19dc5d2819c867746ac19d826306c51d4e01e87529bf318640f38df89cc306b48b547df804e1f7a72fc36900592d8e30f8b629cb716ac1284e598056009c327916b237e02d4389c71300fd39568aa82bc89634c343de84b106092fee3128bfa85db0bb409f82f49ca3112c1d74e4f8c6624f2716c315066927e66eb89f909e905a60b484c4996318ac65888ca96ff18e4723861c8d0f1a1c5bf4b919c5a3b4c5c890589c9b07f41224e4b83fa13d2599c63b19ad200630f8b331001391e15a8e4a85d701741754d078c3e341a716ce471c59392e15b802c909718ac42540998c560262724c5ed090929ee26c8a7a96ff2d2c18c8af494f7115c28349bb937629ea4cec99d16fd391e11e82311db1391631d847d056e1872720c63b22c938f61568cfe9c7302541374e378c4a20fa718c315060538b68428b911dc91a1e18b831515c5073e18a8303261e1a1a07dc0f901f618720e4c1cf039138ae27387b69c4f0ab41558ad8984f22ac5334c0f984e135c60742eb80b602c419482ea9c4318dc2be4afb8b1e2bea59ec62b0c5e2cf270bc249078e16ca2d7c50d0b5d38562248dfe9c23163c2c889a29c1f18e42be4e0b8d82117a341ccbb0d05225e30f8db5112e2cb2374c0e90dd136b66d6852e9c1318dc30e84158a2e105225cc5fb09711cbe065872e962b18ac58a487390e614ba4d5c4d71355215e2db88569c0f186416548738c0221ca702c0cd24a5231e31788c690af18f488088569c030e1c1c28be88a7b024429e4dff80f646d2674cce9192d259610289649bfb135c54f4dfb82ae066a4b2c96513dd34162a78dd30efe3412637cc6f0b7616dc5184855840621526f7c4d71bdd310626b84cf18811dee3bd882e90ab30b442a8856997f32fc42b4a1993f20afa2acc21b0ab10a2e02f828a921b243450c4df9896a015c106484ba29a43f4341400f801e212a6fac61f112d11ee23d861c9be7115c5f94df186f604c26f7c4cf1885309e6138c4c9517136426b8a8a9bdb19941a94c2789ba309a60ec44707c9303e26c8c16895b14442564a9185ee2492517cc1d181d28861c08130942f45148a645c1942e17042dc8a20942f30542dd8a1693d328bc54889e89bd700540158392981f37ac26c84cf181d37ae60884d3187d1fd631387f49bd32f8426c8bee98fb192463e484190821a1415e85f50bde20025fbc47117ed37463128dd09bbf31742dd8a2296eb139c2e1809116e937760988aa89bb30aac31782d498db135c2688c6c9baf0a541994c2180ea01ec05280af184131162678c44966718ac317862d166537564b785951509223630f888c952317045484dd38c4a453a420c7d310813746321932319fe17d42a74d579aae108a6e7d153057d373665585bb148936c66d885b90b7628726e4c45717f1370e65485bb148537062dd89f69b7f07f415e4dbb82ae12ea6dcc109166d31f6323864b18f936de0fe8c2c9b6b18bc6b74d898c9636226d9c5530e9a0cda6d8cc350b8228f21f4c36907d131be64e85bf147917a663785e90bea0c226d7d1030f9217e46714dad8bde32fa66dccdb0c852cde26d8b3692b70814101895a8a33)))) (q (q (ReplayFast.packedGroup 6 0x3c3c78e89a505ba1e4c1798f271e263f3c06381a315ae48aa032c3a51e563a1c2a285650ad63cb4791843900ca3c3c0d881b3034a3c7c7948f130cfe030c2534065874a3cac2b28f2d0ad63c8c21c8e8700ca3a1c054822703c63c5411e8f1b054e26967438f1d047a3c6c1a1833905e63c4a032cf230a8a0b1408d86df0eca0e9c1d48065001248aa1d2ce87015209041218f151e3a3c6c8bf82e105ba3c3c080911f1e25048e11485651c563c8c11381231e1e3cac16282290a8a046c36f91350eca1ac47c68e87077601b400283a48e3f4c94795456fa6be3c6a1d1c2c50152089c0f18f1507463d243a18e8687470b1411381e31e2a005411680a922463a1c08092171e5610e42b58f2285e704047958e87018602d405482f3058a45fc1168f150ad615947918f2d0872497c950933707720dd62358f2685e704047958e870186345468893251e5a04ec791856b04521274794843b142104ee21c8a1082033a1c06180b1015a345468881011e5a04ec1208f151e3a078c8bf8b4d1fbe0b8c16d82c50a8a15bc791861d07760bcc79481af1e222b5c27789a50dbe44d479087650d622ae40348481000a1b341d18f2708622b7209dc1011e5a3a1c06180b51a2a344409d82c522fe3c5401a822d044e019c2a285750aee4a848b38f2324be1f5421b8f2506ea3ca209dce87018604ec78a8035270104ee0808f2d1d0e030c7ef8f2307760bcc0378f290d5606bc90584ef1e2104567438f1f0662030c8bf8f15275a097c1308f7e82033a1c0618f1f022a3c440d78f290cfe040478d824302762034162871f22fe4a847f0d1a51e29040674380c3022a3c440d78f29087602c40568d151a223f841208f151e3a078c8bf82f3169a0b8c16d8f230ae218740808ab91e4248449ca4fe19e5210ec7f082c522fe485c78a4fe19e3e3ca4061922501464d7a09dc0c30662090c09d831e9fbf15dc5a642f381860eec21b92ce84eb09d415241159d0e0454791854708720eec92d86cb0482078c78a4115837204540ab81b71a2a344424e80ed1d0e1b2c21784351e4e3c94179836f016220147438d151a2245fc16289a51e42015c88b8e5f1c8e15c459946cb81da1b2a179cf15006a09041798fdd858a089a7c2c23b087e11147938f250786031c7c24f49834e06d47898f491e513f5e2a29206830703640c18f1c958f078c5634fd5969a08b47df8f149fa70b3492f922b2586001c1114fcf9a2a3444215842d1e46127479446ff84c21bfc9d64cad885a32b27e6c007043d28962b58a25075d3f2e05291229f93016406c80b69f8305e40b74fbf84663c741708f1695730db455c4fbb9e3608f40668b730532098478c470182de1dac3808f1083df344468a81ef03da3db2385c4370e163ca27dbccb91f570d0c78e4fa9818e01aa230c0cd08c11ece0a78e868eb71d6c78b87b324ae3e8c2a28b4c9f4b0b8478e4fa3877210e41d34b5b96b6448a7cec06d0476090478b8f9ba2fe3c527cbc2dd1e393e4e24a8f0e829b053478e4f91846208dc78a8e870eb60fc4793475b8eb63e3e7438f8d82a63c723adc0cd046e0ee43ad470b886210ac7928f2700f61c2a7c5c43908763c8c7c4c4911e513e1e16f925303ae077412f825b1e313e1621493c49f0708f478a4f7f84ae3c627bec13f1e393dce2e289fc9edb125c247861c893b126c24e91669ed7030c0e04bbb977623fc0848a7e9ecf391c4ac416989ca05a27b2cf651f7e0fe47934f6587f60fbc7924f5f8d763d6e917936287ab189c1ea4701a4ea0f12044c0890e01013602681129eaf01540894beb8cfe2faa7aac203138d3d3e360845c9e9b2dcc5a6828e9e9310ec90b4f4785f2390a7a2d1c724c646ba56cc315062e2b627a1c0ff02dd265e5898b6f06262ef24b4c96912aa265a77dc3b907623bea7a0c1bd08b13cfe26e8d6e9dcb04247724f3da1ee452c8794db38c3e36ca411c82310053cee2e391069a2f136c68b4a19855a286214bc58307760a5a79cc6bb1e6f495c7294c218b86308279ac7651975234e2e188d29e630e6c3cb84209e5f170c25a4ee38a223b8a42ac5b710a93afe75f88e309ae237a75fc4db09be2d923eec02908fe1f7475f84b69e072ec426d88f09dbb247426b89329b3f195c5b8c5911db9246626d84d7123123866cf8b7109b623826cfc4d5099e238a5dfcd9f09b613545df4683862a1a0c7164d9d862a3aa47164ce3870e20d22fccd090bf239e2515c6410ff920261dc83bf1e06399a2fcc3b91ccd00660118079002201d440480188a631e8467185f90a61279e4b68aad03fe279a4adc95b1b3a28aa785c5f905793c1e0c282d89e0b189c2ce4467880a035421e8466968f16fc5a34f039cba015c7774bef97de04244814757a3ce1d5a77fd28901093be6063822e9deb012c37e4eef8c4e1bf214ec0cd05393bb62ce8e209dd318cc323831922dd18d61018c268ab318d42ac4ee7a12e3fa416690bc99f70c4c8798333049233ea772c4df1ba53b8e75d858086eb0dd425e869c9dc303ec0164b47840a36b22fbc5f7168d3b7e30e858122ce0b941134edd840636b2740c5c509911a9e740802c85ab0c64317858b05aa1a9c53342d584360b52157c2af057d3b6e275888494370fe41338a1a9daf1c4c1b4807e9dab0c6415983029da7170c257475b88721d6a768c0bb00d5) (q (ReplayFast.packedGroup 6 0x48478780e52456009c33e8545045100860908f0f00420b341368f1e80431b6479180211e5a155c0908f0f01ca1b2a136c26d1e36006c78882c51e3a0ce450343258bca3c7a010c49b004109b60908f0f01ca04048e340638aae3e44005402182423c3c07291c68017498c00583a8803709b40318f2d02423c3c36c8f2300360084032849b064a02dc0708f2708564722192c0631e5a1b6479184270892110c1e48f251e4e1d941ae83a3074109b60908f0f074a3c5c13682cd1e3e0b14032832c84db3c6c1d28f170db23c8c0908f0f00360084032826d1e3e0c94213842b0e1602dc57f8e8726ce3c4a192cf1b02021b7a136c101074a3c5c0908f0f04da1b6479181211e1e006c0108065084e10ac05b8f2701b62bfc7438d191e25018e36c8f23074a3c5c2ab81211e1e019436a8063020219f478d82cd1e3e0c9478e40638db23c8c21c83a51e2e155c99083c9234e1d943848f1b1f22018a384c1211e1e0e9478b87091e3a0b3478f86d500ca0c9238ed2351e491c2636c87091e451b5636c8f2308720e9478b855702423c3c07282c50d9748ac33ec6d91e46048478780e50036008403280b9016202dc7938441087a3ca436a8f24874b055c1d28121004e19f411543a5804e0e947cb8226874b04840ab8de9004e0e9405881011e4e3c6c1138f8d0f260adc1778e870686030c78943a5874a3cac2b286cb0db23c8c796870988721b7e09093971e1d0e960ab86d91e460484787801b004201942c186df09361c24213842b016e3c9c57f83a501c2036c78986ab1e36482c27782c502291c2609086d902ae160c36f849b1e1e4d7489a86cb09dd1b7e6f48e070af6185c08146d982423c3c36c871d1e2e3c741668f1f058a019436f8f1b064b0ce419246df82021c2436f85451f1a3a1c11b8f868e3b1b2c36c470f844e3c5a384c7091d0e109c00d802100ca02dc06d84911e4e10b479447098e121b7c36c82c5004e01941138f17047608dc7958f1b0ac60bcc796470981421b7c2a281211e1e039408c91350e123c5c373c5771f163cb236fc029075e048478780e5084e10fc79380b1238d1b660908f0f01ca1b64213843f1e4e02c491546d980261b6479386df22223a1a36fc6df1e3600a423e83af02423c3c07284911e52045c89a81010a8a04847878d151a223b1c78b83c50aee03fc796920f1e211b7e36c8f270042019436846d99f1202c40908f0f01ca10b491546cb804e3f7233ec2b71999018e96680628bcf030c09c8f128bcb1e7c78e456f80ca08e411d8f1b1f923a1a24fc25d1e31126e00d802100ca02e405880b708863c9a1e2c5710af218721d2cf2701c2036c78d8e8707763b221d1c3b91f1d0dc636a8f0e863f15247c242f3885e10e421a8f271e463c9403d86d085bb2d347f041b1836232d4140c0b11a2a344403483b907863c8c79582811ed906c60588005000200d408b8f150dbe48bc5a687650a8a1b3479185771e5a10bc92f414d8872490209dcfb71e25048e1dc80b108724d7492883c9226a1aac3b281230276155c78b8b4d045a3c54162803500d63f5478791af022d04ee21c80b10dcd048e05883c90eca3f5a032cf8f0246280c79380b102763c8c0328f17016a0efc1e18f211e564454248854509323ca478781291fa6472478f81ad1e21048e5018f27024610b4794813b024b1244791412394063c9c0a68f1302463c7c0d881ad036a3c3c56b8f2902321b7c2f386d88247280c79380b1024a04ec791812300ca3c5c5018f2701623f4a110c5630b3505365018f270162019478b81a50346069c7878ad704423c7a058c0c7019602c2092c54502763c8c5018f2700ca3c5c05a83af07360d9c1b88f25083a2c140928f0f19da3c7c0d681b51e22127c79484b317c504ee0328f1702763c3c5018f27034a3c4c06582dd1d0e0ee4215925f24ae02d40a642dd827604f4787418387621dba0a6c3a7101e15142f28f2c8277280c793813b1e2610ac06582d11f1d04ee5018f270856019478b814d0346069c7438f111e3e031c1364129886e3c8c21d84331e5a3c941b7839e82471264787410181920314058c7b31e2502b606291a480cb04040328e871f4a0e92032c0ad0202069478980c303563c440d88f1f00ca02a403386ab0d661c3c39180b1044e3aec0eb81e31e323c540bf83c51a9e3c6a058cfa5020102b608080b1015a34546888035006e3c5479081e30452089c31c82e702522ae2080c101024604ec7914123874a048c0f78229030618e42b88f1b1e3a3cb40a78f13058a019468a8d1105ba0b6c78f861d0662203438e8741063e19fc24d8f2882770e94162814f1e26048c7968f0f03063c6c064813a83d707bc0e6c56b045104067878e87020207aa091c06502463e340e681011e1d07ae78981a71e3e06a479481a31e2201940e6822702460b1479684ef08761b7436580a3018a15ba0e6cf13034e3c7c0d18f1100ca02d405880ad1a1e344c0f181eb1e2a3c6417f81c9039a261c447898109b6062c33e86590b4e1d4413489531a560a1a080ce8700ca030c1d18f2d0246078c78a803500ce1aac90582f302021c7a1d1ce87018601947c583a3273e1d0a4d2c7cb1e311d0e0329214874b089c054874280cb3e3403242f3823206b456b41b388723cb2032ce8700ca2d34114822d1e2a0b1411e8fbf1e36) (ReplayFast.packedGroup 6 0x94793801d000a3c5c7c68e87046e04047878f1d005e15140358f2d0252127421b8f2902a20082035c01d000a3c5c080806a805f00740028f17020200bc796806b8872018a017c0251e4e00740028f171f1a3a1c094854b25ca1c647924025800a3c5c2158f8d1d0e0ee400e823702021cda002c05d003a04047c68e8700ca001479388a51e4a0094791802f08620d7411e8f15169a151466c4025800a3c9c02e8065087e02dc01288051e5615ac3cb402f800a3c9c00e8f8d1d0e00bc1dd81291e5a0d74218810124be495c1d481011f1a3a1c3f086ab0a8a0b72017c431003a04047c68e8724b605642a2803505cd00160028f8d1d0e3cac1e1801d0486268a002c01d1f1a3a1c0328d151a2207ac791842b00d615142b285690abe3cb40368005047a3c5478e875b0e4e45fc2ec8f1f05b619fc30e8f2901e23c9422384bd1bfd00160808f8d1d0e01bc0178005006e00d43668f211e2a1d8c29c81e30e4634f4108406d9f1a3a1c35591e71f4501ae0f58f23003a0a4c7c68e87169a3c5401a823d00de1acc3918fba803b3c6c0358f2b003a01b40f58f1680db02847938f1b003a017c03280a700da10a408a406d814e028c78c8f1d01423c9c0588f1b003a017c036806524be4b0c6e282c5054e04b405b41159aa23c92053c0a31e3207740508f2701623c6c00e8427088a11347928f2d26421c5c1e440a39f1a3a1c05182330805028e0508f2701623c6c00e805f00da019405391cb0146109c78a91a111a1029e0508f2701623c6c00e805f00da01ac79580651e3249348d380a7016e109c99040a79e3201ec4088f250ac63cb42d58812814709d478d40a19e36444c00ec01d014211aa00ecf2300da3e347438f27003a03c4792401d9e4e0a9c050806500f64e4c78b8f2300da02dc00e805b1e1e127c21580b11e3a0ce478f82cd24be4b0c6e240a19e460284153842700da01ac7c68e87014e3c5c7d58f130186048c79380a31e5a498c08a41239f1a3a1c7d58f130186109c094843d1e5a0b3c79241159f1a3a1c09484490e3a3c9a053c2a50cea19c4035806d084e3cac7a685651e5a028c79380a7027502ce75d917f051d029e7c68e8701861ee4790841108c5028e7c681231d0d028615284271f1a3a1c00d806504be028433982a704f209fc78c8f1503b63c7489083391e26068478f80c30e0102861538d151a220cfc78e406f87723ea2036c06b0a8a0e8a035cf8d1d0e2014036854506e201bc78b81ef169a126c78a803501663c8c2a383bb1e5a01ac22486ab014e3c92037c06d100a01942a4854b1e5a0a2c791406d9e3a01b49568f8d1d0e017478b823b00b602847878d3f1e3d01b64028f8d1d0e006c0328d151a2201bc036823b04823c5c78a8f1d272645fc0f182e305c21c9c21382db01422ae479083c101461ee479140a39e423c7c796844b088a10fc794841d1eca2faa036c06f1e5a2014032806d063e3c5a036c4bf00de3cb440285831f1a3a1c0329393084e0eb47918e0707760b1c793843d08823c94794835d01461d9435a811522fe3c5401a806c822b3e34743835d01461d849bc83bb058a496c06180a11e260ba408a8cb8858f3e3474383bb100a006c68a8d1101620b1c78a917f03c618e455c8f21074a00dc3b286b51f5112fe4028f8d1d0e12fc78b81ef169a3c5424d82c701663c8a163cf8d1d0e0eec01a8427058d12fe0378f2d100a019418fc0b71f1a3a1c213849b093a0c7c791449d87764f1224dcf8d1d0e179c050406f900a3e34743806500463c9c05b80b1089a11247918f25246a1d8c8d3806f06e21f5401a8f15169a3c5c92689a486e33e34743823b04823c5c173cb4d1e2901be032880500463c9c7c68e8708923c942268f23246a1d9435a844f1e520f0c058806f1e2e15d40348f8d1d0e006c68a8d11000200dc01a8f211e2a45fc0f18ab9058a0b9c1b8406f9f1a3a1c11d806e88073c6c13a8f1487930a9412f8e5a874b10ac1d8870683df01940f79392843f3dac7e08f1083df08b40708f2703633c7416282e105b606c478741d98ac61782094c32501b63a1c0f78f1b1e56110c1a092051e2e08dc08083a30a8a158c791859d02524f141da8f210a723c540ec821f23f61aac8d2412982523ca40108f928747166c795434181be0c96221846a84db0d9c1cf41ef88860486070846a822b3c7c197937e81433c3c40281011e3602c479380650da23c8c1dd80a1024204541d3805d0a963c5a090c3bb0ec21d9489a86b50236046416280011f39045603280b901623c9c40281011e364ba479686d1016e3c8c21e80a306ba3c92059c1ef0451029e8f38e5281470eec513402381c24ba2010cf131d0e008c0108f1b064a017c79184311e4a028402e8f171e3a029c2138d11059a1e5478a82a504fe02cc20184688047008c032870d0145008e00d80230022009403d88051e4a3cac2188f230ac6220a010c06500ba008478b40a39e263a1c78d81211e2e09b478f8115058a3c4c198842700ca345468884fb068218ec23c8f110236459c36e80a3251e127a1a0cd151a220d02136cf131d0e04841368f1686830d0479284311e4615dc24e822884db01947cb832c82430194010d3671a320b141968f1e803700a436c8f2300363c440108427086e10c47948f25097e1a72010c02700423c5c7ee80211e2e))) (q (ReplayFast.packedGroup 6 0x321c5e7833f165515860ab89228987183c30384c286073b0418191d7236e49322a8c60f0987185430d8e7e835f06bc261417581fe05d218fc5bd063d152e26b8d928a930edc77d454787c21f72296c5910c69022e186808a8a33136c3f44517846e2ce21ebc43107ad060e2158182814f18dc05344ef81b22d6a19dd1f5067512fe05d8ec2897b00c476844b98c6e3ada074c17b01d112c60d5919c894f182430885df19a615fa24fc64d096104de3118136893b0c2c660449b8b6e32fa22ec6251081112e2178e04888f193c41c444189a22fda208c2b50a31050621f814085a70b4c9b14407888a0e6c24783c50dc63882201c05322b50fa613193a4879302fc69643a98cfe129a1d1c4d9070e17da1bace2d106e232a1b8c7c9261a3b0219fc1bd10450ce628892eb0af50cc60828dfa863f13746c343058c4e3312179c1091d39061e08484df030d0b9e640815d12990b8e65385cd19510b7e27185c307c20e3421142dd977a0424480416989f205a2168c6210c462fc2167c055072d0b3615682c0838b071417840e38a16038a163c62f0c7d0a061018280853b193415987bc8533138c419428b88561172140c6250aa2169c300868504ff3c2c2974275862a37d44658b150fa613f413a4279862a095c58a42758d1a38b2117ccb30fd61fc48ae930d0d1a08bc98c425789d213f442f81571b39095631983170556189432385530b4e1aa46e987330e9a1a2c275893d045f38b441d8e68844722ac465421f89ae35ba10ec5a11d3d08467cf90291ea23f6483e907f07ea1f120f7ce0117e60e0c60b41ed88560b420f5c627197a398a0d9d1610fd64c343c384b9060906be0b78175035e12da001c435000506c6013802b1bd6234c1cb417f933e05fc1c089a082ff15844cf409d81a202720acce49229904ee21284e30d3a1072096c43315e104a611b9212824b153c2f8852c824716042bf85cb0b06101a08bc687167d04566e48c1e820319346d040f1855a4a6a071c387012d02c6187819a814f145c1d5857a81470b6c11287271dae2ccc55c40a18ad60e6a005c00b1eba3d441308f5880db189441f405d84c6494a017c05d005d01ae26f8109172a122a033c5c5094901961258ed480c7043c4df405b9dba137c26d8c4e804331b46228c4e803b171c71c401b88160fa2005c00b214e099c835400b84d6098c83140078cce39ca002c0cb0f21000e1ac8aea8003000c00280211e46001c000806315fd001e0358f1b1f1a3a1c11b80071e2d00060028f8d00d6000c071800b1e4a3c4c0108f231efa3c3c00e8f1700021aac90591fb073615147e6811880173df47878f8d086a10cc00540019e26007478b8f7d1e1e3e34743806b0006038c78d800500423c8c05c80670036000479091170a8a1c0c763401d80b63e6c7c68e8700d63c6c02d8003017201948d286b30e46007478c817f0dfe3c7a00ec6b30e4601ac78d800301720072003c06b1e3600147c68e87000e3e0a035c005000603840358f2680b70014162805b1e2e01ac7be8f0f00063e347438f2715fe038478993671e35016e1628f7d1e1e000c05c8f8d1d0e016c78a806b1e4e038478d8cb5234901ae0108f2300c710b47c4405b80423c8c0f186e7045100867be8f0f00063e342158439086e3c9c57f800b9e5a0084794400783c63e347438229000e3c6c1218f2b10ee15940d98f22800f000c03280e105e63c9c796842b0aee3c8a002c005000e3c5c0058f971efa3c3c00180b91f1a3a1c116917f1e2a08f41208f1b1e5603842b58f2705a23c8a003c00700173df4787800301723e3469a8e86800f3df47878003017202ac0528f8d1d0e08dc2b782331e363cac78a80e11e4e494435580070002471a003c00301723e34743822f00d23c841dc853900ae1bf479140059efa3c3c00180b901563e347438f1f000e3c6c0708f2700163c5c16680048017001c78d800b1f1a3a1c8bf8f15006a000c0708f270172089c0f6925f25420a02003c00b1f1a3a1c003823d046e016c78a81e31e2d001e00180b91efa3c3c78f925f258648bc0358f17059a018c003811680d7002c7c68e8700d600d47cd406b9f1a3a1c00180b92425006e7c68e87006e006a031c2cd0439016e7c68e87046e1c3a00dc00301723e340338e8680173c7c005801b1e2d007614c825f04ad006e16280030172494492f86f3245e00747be8f0f00063e34743801b00ca3c9c57f80e11e263c6c2778331043d00be0f18ab8803b3e340d88e8680170b147be8f0f1e3e000c05c80ab1f1a3a1c69f82371e3603847938005a4a2497c91586ab25860004003822f00d2088c79083b90a8a44547914003803a001478b81011f1a3a1c017800b1e4608dc929825f00063c6468a8d11091e125c5a7400380063c9c017800b1e4600740028f171f1a3a1c11b810100ca07742e9932124be151438b85dd2542016c7908367073621f47928f2d0b560a7412a85d7065e0c5438a8f1e80b700dc1df8fa88007000c00e80051e2e04047c68e87005e002c79182370a8a445c79080372425000e017801d000a3c5c7c68e87046e040416f8003242500be213802f1e5210b41ba402f80160492012c43d0d79002e017805b001610c40358f2480170094793801d000a3c5c7c68e87046e040400580630a9604a4796406b804a3c9c03288a4805f) (q (ReplayFast.packedGroup 6 0x146c532433f864e0dc419f82f921aa434c7738d72867f0c9c1cb82f9067d0dc66ae8aca867f42f485d8d5d150e0e1455042eb86160c3c5cd82eb02ae005c19f81af00b63afc2eb891f09b6314219fcc631b6a37d458942eb8c4a11e4187867502ae0c2c00b82851d7e1b2c68242858c4a0ab4772828505ba3a9434585a700b6135c2eb893485bb0c5418988d8850b23fc16e88c4849b135c45b41f7837a38b20e2c619038907ae0de8eb8839f137c0848c08835f3c0c26f84d711e9048e63284d7192d02864a48d8318c1007e565894b0bce2f6c6578b9d18c6042450c40178a0602842488675061e13a419f863b0ba6195c23c8e85061619bc33082eb002e007c0d781cf0fea144416d81eb024621420e7c1cf049a0a144a488ed113e247c46089351212250c156859514f243e46838cff007e041c3e8850508e607dc33d853f0a02115492f4285962a026418a88e70b9a2392126c90111f619fc47c41cf839e080404c89bb12162ed42e68bb684032ef46c18a80839f073c1008e8d0f364c8c8a6862d180a43e44ea4201956e360c62841cf962a026446583150fa219ec746899c835f1984337867506160c3c2e9833f0142005c00f84e90cae194432a84791d0a213c0f585090a2206bc5628a6b117e29fc5678ab506e22b0a0d7c1af126623fc47589471282241c44e894f123a0ab431885cd062a073c33e86830d723a5c1268201037e11d4239845523c106be0d7828526322eec0848c5b189e317c63383718c6217340de8682850b2e0c5a58ba117322e4c74687ef1b1506be392872d21f619ec0d78e8d17a62f5c6c58bde835f32346488d8b1931007e00f891118322a540848574803f1b0c1b886bd14b9005e19f8479061e19d4337802b003e00a400b8513035e397c142844686e313a41b88511186645343e387d121f619ec67b8c2b1d1a244a1b8c4791c8a30740d742eb814219d4187856f09f213a419f863b0ba611e4742830b0cde198433982eb06e218647a182b5056e2f64142837b06d23d5c7598e5f03d61324025858302aa06e436a866916c224440358c188cd31acc33486bd96aa360c46e46b38d7a2ea2334c3751226360c60d42858c320284274830f067e174c23c86751d0a0c2c33786610cd219cc25281f5050a082c72384b505be160c35986d594de297454b8d6715291ace1548d5f187a30a45b08911175e06f472a43718fea0712050c50306e211e433a84b7067e0c3c42f80fd12ea0dbc02f863b1d0a1acc05082f50c3207ac6b646c3975229bc35ecd8311dd1ace23c8675096e0c3c42f80fd12ea0dbc02f8e850cc219cc35987f51a16082c72346b388f219d425b830f10be03f41cd89748baf355473d4503861e140a2b0c66f0cc20f1417a451b957a2ab445c8a77157e06f41ba4503868a195c2eb85b70c0232a21b8c67510be0c2c15d433f8cae0c3c185851b0ac20cfc1b88313062a23644cb810914f2045a1b8c5030ac20c2c187851b06e21abc3598b0b0ba2313a359c30f0ac2140c1b886af0616146c0de88c90ba22472357cc51037a247a1b8c503067e1584185830f0a36195c25186af06e204240de8a7919310dc6156894f11b229e463990f710760dc2357c503067e1584185830f0a3611e425186750d7a06f40df86af1d4a055c26284e9045e2c5446b46af84be0c2c187851b067e0ab42b0873d26461abc46588d68d5f4c343a6873d0d5e074c6168e4f22860afc199936304621aca35ec2ad0cae128c35e822f09d2217c0ab8ead0e7a1a2c0e986af0fe20afc7278d2908760b4a35ec8cd021229e4591450386160c3c28d833f055a158432b8479094619d419a874d0ea24574986867b057e3a940ab84c509d2140c35e8109126a08bc46646bd98a208bc585433f8ac20c2c187851b067e295c4568a4d037a0dd452a433f8ac20c2c187851b06260cfc42485d1118206f455b433f959e1584185830f0a360acc33a8ab5117e06f419f84e910be055c7578e688ac30c2c2b08a7f061615845248a81061e146c2e8c633063219d458a914d09d21f2442f930d1d45061e74781868ac30c2c187851b055a15845ef8af517761a1c2e884e90d791746185830f17762bd4156867510be055c63b8ec08ac30c2c187851b0cea11e416e88c51b062ba216ec62f229a1f5c3e487c705ba4c3487d83190d921584361451b8cae146c5a08a5911b6042453c8b4a8a37146c53688af14c6291c18b81bd109229aa28dc6570daa146c08485d08a3729e45c1851b17411b5636a8ad48ba3237c46185d12661146e36e82ab0c66146c18488ea8dbb2b5453c8ae28db323b45b78d8317411b565b78b6d11be35145b245d18556042447688e311d60c5c639884b1a864d8c2e881bf24611b463658b6a8d9b4cc456246cb91d20424534422f86260acc11788028d7b373c36146b5995616dc65046b3a4aa1b722baca9512222d845d78c290aea30f233fc5cd0131179e64a8ac91295174e2dc8c5d0bce195c18785d3173a242c47445d38bce0c3c33f8c0b0ba6252a33fc5e70b720c3c300467d929e25043188d1a8c6b05ec716460198ba360c4a245f78f060b022f8c3151629179e2dc8ac48bcb298c53a8cf7156d176647b81091765175e49b8abb18a6242c64f45d3870201aa2bac1bd143115be24a80fd10bd15a667b8c571b0624ea2b2c9391946) (ReplayFast.packedGroup 6 0x18f20dfc31503d5041e62e85b9182d028608b82ad002e0c3c11782550212041c05083750be213b42eb8257037e477a050c909125211c4142893b0142165444f40a188e2190c67f87c903ea1df4098837b00ce14440508d0712850a162c786a50a9509e6288806684eb09d4187890484eb0c3c2ca889a84af13ac2f8425584aa0c3c48d4255822e08bc0de837518c908be08b8017061e08bc12a8c3f02ba245a12ac30f17de005c48a8117055a1934084892108e20954321888d0f921df40988cff06f607d4295892b00ce24bc2888d07125909562ca8894845f0c3c08b85d7045e042449a422f822e175c628421f9d520cd2100ca9b09d62a620f5c335106e299a0ddc5b9152506ce5cb85b916bd06261858a7c830f0574084818682db057426a81b2822f0c3c36840fd81764b5202fc55d2229016e53c8b40802f017c31d86370c520c2c187801702da03f45fd86750312045c0dd805b11fe23ac12a88d68377191c0dd84d7100106ee46f88f104f235e208bc6470cea136c2a987d90e9a4a9c0dd86a909d2217c0ab8801022d06ee32388010d0d06263238bfb0312095c68b85030d0d06262818a7e82db0c2c187801700be18a431b863b01fa191c5fd825f02da2ad453a88b715362abc5318a4d15b2137c16a86a91dd21bbc884843b0376494a0b6c05f0c760c3c00b86290c6e03f43238e2702da238c7728b6482db017c31d8e27061e005c314863701fa191c0b68ee5126624b446682d5112905b602f863b061e005c314863701fa313c6248b0b05aa26b207ec0fd156e24d45c28c511c4e193477240fd82da03f4326820081fb03f4460821f123d03f626d880080bf0c2c187801708f219d402f84c509d206240b68bfb0ce603f455b88c1150229b426d81bd050903f60f58935170a03f462841eb8db219340f584db0aa61e644298e8d177907ae4768901123e193426b821f0aa6207c4468d8d0bda1fac0fa858312862f1468582b88313062400fc30b061e007a0c4c64706160c3c00b86730c3e06240d7854f03a61dfc5b181eb0b062ee453e88fd0212122c166837b03ea14a42578bcc83d70c2c5a4418983122acc0c4867508f2017c26284e9061e005c13a861f0c8e07ac45741898cea0c3c0c482bb0cea11e402f84c509d217c45c04189802e35e202fc189045e017c27480170c8e055c16e82eb8c56368216ec30b061e19d416e84db09be0c9c1758bb0864f0c2c2f287e70fd90bae1758ebe85bb0b7445b88e311ea0bae67b930f1cf50b760d784d711660aee13c8ebe83130c3c0c482bb126a135c48f42bb89b6137c6284189861e0624100c6d914d90626117830f0616062410089008313005c117861f061e19342a9879900be13a40c48ab71d1a23020c4c22f061e017c27c8f4309d2055c00b84790c9a3634446881f03ea38dc124861f0fb24a9c75282ad0a9e1dfc2a987eb0f920c3c330818905ba247c4a181590fea0ae629485688313187c2aa8659061e3b9435781891b6601f41498286845f0c3c02f84e90616005c117894f19322b3c5ef8ba1037a136c31282858c9a131a117c30f00be13a40ab830b002e191c5fd805b0aa6153c3ec85550fd6074c9538659045e2e0c5a588eb14d636e45b6422f845e0c5473a8e68845f2eec98c8a7e82db253c5678ba118ce03f632681ce80bf19d418780fd106205b423c84a10616017c15d856080bf11e418780fd094219d425b8d6d02da19bc330883108220dbc02f8e851e8603fc72385510152024c1178479094219d425b844508d5095e45f8503118108be18586750ce610941538eb3050d05b623c8675096e0c3c07e84a102da35b20d1c4ff05a505b6187847917360bac0b681a3015219d425b80fd09420dbc2228157002e19bc33082570b061b8c15c81e908aa08bc6a98285064e2adc52685d114c50c9e1878017078a005c187830b0a050a1652a88bf159e2ad453586c909b61cea117c30b061e2e6c00b8625045e0a146518327190d1156187830b1ee60be43d68f5702a90c9e5958b8b0aca2f3c12a84fd1b39095e33a830f01fa20c4185847917360bac0b684b709420dbc02f8157002e3a1433984731aa60c9c117828516562e2c6518c870aca2f3c12b8254850b0a1423a8896850b2dec5e385d7191108be5cd8675045e0a1422a8b8517962c94756914b21ed11566fa8ebf0bae1744576428588f22e0c1428c4e845f128c33a845509b611d447588d711fe253c12b822e88eb136c23a862f229a1f24986850511da3ab4480450589b61b246cc88da88eb230c46c85d7118911563ec85a70a9e4a9c3469323022e37d43218db515f5045e22a8ae3022e3a9222ac4550d923ab45ef445597422d2c6cb88ea864f19cc23c86751d0a12dc18780fd0942017c1b782eb02da20c42398b9b158a19d418780fd106211e425b83c702ae0c2c22a83270b9616bc3d587af26461a2c23a8889159d11d64658a5514d61a1c760432786160c3c19380fd02ae005c23c866f0cc20be44338e210c3211d428288cb0a061f245268a6314ea4c3428dc3131d81141652a8a8712e2164c77345039bea136c4578275116111d65678ab71182222c3fc447391a614447358eb309690f16460833f89b62232175c4790cea12dc18780fd09420dbc185866f0cc23d0c0b7861d00260bac41886e10a221e8c1e2833f08ab))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc1ba411786160d34332849c80b3053c09e830b04be0b1402c8e9509220c8c26581b7071206c41a6822b045e001c08b84a302ea04d43d38f4b03463cca09ac6bb0d6e48bc3c6813509e213fc7e8413b829e052409d421185aa390a09dc227027608540a9812f04ae012426582e90aee1a8417282c50ae2087c10890af1ed23ecc7f4903f04d61f32108cddb080e084210fc4ad05a904ee0a7804904ae04bc2bb85790ae2054c1138225058a085425683ad024e25641e28607043e1244265855105aa0a1c005838905b204ec6b6825485b319c433985c903420fb417982d9074b3da40c2903e843f011c7e5821e844f054c2bc857709de0e941e28227029e123c43386630cde0d4a113c22704ae012409784ad02a60e9416a8f470aee13bc1e282151d760a1c2bc801522ce448c23c80db227e107412a43c58d421c4a1d2c0ab16b50e2600081b11f8e3e047cc843b017a2842179d0291f3e3f643e28f5085ab0b54177ce11180216544e542d598163b2c4ed422b9ede411c3e68fee83633fe482a8f7b0f9a3f12097c1530932012c1b382570092016409782d5075e02bc0d8822a85ab012c12b804906ce0aee1cb83930b86342a097c04b22460d9c31d804b1dde016405280ab1c8e0ebc17782250ae21022024c0590092078c1ea9123044e02940558b4d0c7204bc12b857105aa0d9c723802d023e028c183917b1ecd0ae617981090bed04be0249123230a04ba0bacf771fee1f34828412f82920e2410a812f02a63d8a097c3a507120f24024912303c6089c16280b902ea04bc7ca904d01ce10bc915412f874a0e241e48049042a078c1139123169a0aec56382c501720f147de8fb5085e0fec01e82b9025d0f1607387c5245610bc1e243a587120f24024912303c6089c16280db02ea08547b8904902923ee415c87cc8713054c0248b4d03c6089c15d8ac707920e240a4817503c6012411382c52246036c05c8215074a10e415c83f6874b48ac0738fb087130f245a681e3044e151410a838907960e943b0913502920b1409a800087970e2410a81531ec10e260f18049044e448c05c8b4d0a8a0f2416283890292054c215922b01ce3eb21c4c3a507121d7428e92890796097c3d342e787620b9a1c4c3fb007a0ec41ab83a50eae0e221e4c0492246054c1e480db1fce0ff40248b4d03c6089c15d82130a72054c1e485830c7207d420882ef055211541d88fe288ab302c67f8a84882301640249123169a02940f182270576054c2af83d505ca10268bd830687fb0f240a98fe487ef414c7bc81490f9a3f0a1e4c1e3024e089a1e2d0e307f63dd21bad019218640fc7b4803d02fa05c219bc29514850c9e21483f508b61b0404342e786ae0b9a183c47b0d4d0b9e21c925885bb120423f802c85ab012410985111d790b364a285b9121d0aee0f1869104250ae612f8744855f1bd47ab84a4850b013c1094283995e2b346c18c6484a30774128427599d2323a12bca250ad600ac1144255a19a3da485490c320e21bc450d422f885a10ec878421f80b2011c770420192ca25cc0ff820313dd06b62178cc6832f065c0d084e51cc106261718cae82db0f5c9358e52803f055c10f4017802e007a050c783105d016e1248306802f005c0c4816d00b602843f985950616266a0c5c62f1a75005e0b6805b055a19340508017061e4c643928785254e062c0d682011a3e34ec2f68c6b09aa05746e9883d097616946494201861e005c050816d00b606240c581ad0b2a27120d6d3190d0a1f4c396865911960b9c59b418b82da028402d93190d0a1f4c0c48017061e245487c8a7911250626050816d0312062c00b830f122a29e402d93190e5a196448d8f411885062e1858ba683130c2c5d1805b002e062c0c4830f1205062e0b680a100b64c6439292a71cf62ffa0c4c15d18d5016e5c08017014205b418788e100b60c3c53c818911bd016e00b830f11c205b4050830b00b506260de8189066e25ec3a685ef196d06260c4818b1ac218ac5cf418b8bd206f4293823f035a45342f782bf0e5a196433d818b1d1a141c21683c8835b1f243e8869322ba19ec0c582af0a0e0ff42044189837a17a412f864319b61f243e886930cf6062c7468507007602fc21683fd025d05b60508017061e0c2c6d281ad02da298c52c8a6114be06f445d898514d905b6559801715520c2c05081ad002e05b40de818882db1164376877f105e05b453841ad861e22f20bac0d72431045e0ba91cf035a2492050c0a1002e0c3c08b830b04aa08041178a9a84ab29cc55288b5037a0dd4555420181420c3c1858117040222c445b8257118108060508017061e369408b864d0cea19cc0ae8201150625b42ca888d0c861f243be878702621f8c1bd83f7070a0f1c5468aad08460a0c69c4201822e05740508017061e3694185864d0cea19cc6ea888d0c861f24349877d0f0e04c43f1844106f60fdc1e38a81152e146403e842282db2a8c18a820102d908be54c8a7104ae2a8a050c30b01422ee41858017061e028408488f308e208bc5df8117055a1934339825503ea09d42c186430f921df4098837b00ce144447d8d0711f109d62578d0b09920dec47c85090c5a04da12ac109022e13d434287d304ea190a117c0a1022e0c3c185822f021217644488591040638f2117c30b01422ee20f5c62d0b16) (q (ReplayFast.packedGroup 6 0x339c59a89f703a201b426b8b2080db16ec6c48b1909ca2624082819b15c2055c036433986f60e047978b0719ce2a4a032c2ef0b0600bc68585c30b6a12b41bd8b9b167a025c8a684dd0f922c1c61d8a1d186a4c340328b5e865300bc59e859512fa375444d81091b450c862f98484863b27c467389e2861311e423a42e989be35ea15cc2ad05710b6e1258f3c85b30aac317864921ee360c67383090fa624dc0fa81050d1a0b6461786cf1e7d0b061c08c2e84fb452c032427b8c9a19244ff424d871a3cba117c9b30b1631620e4c1bb1589058602780530341056612688b309b62a6a017c02f013104be3168a3a8207271426b89b2814f43d44b040a3994a16ec51b40998132268c2c58c02813316542c489d280d732ac2dc8c3a805f049c09782d50b061444740820b0b8a12d4735825f0c72189c162880500d6054c0a58151005e184c190831d069202643e6897f05fa0eac13e827b045e209c081402f8b061444740820b0b8a12d47358627100a3914017802d05b612e2035c127025e0b542c185111d02082c2e284b5014618e4402847300d6184c30a864f0cbe256404c897f227e0584350827d07561084117409989220ce2035c58305aa14440978e810c72201410584730092049c2e284b506f607d473586271c8a00bc016861b05520e341b380a712fe172c274844f02b205540e4809900d61654606415982b2375408282c10e4a1cb487d8679110a122c632415988862f92097c2d5025e05640fa85c30ce216d42c18dd505d20eb4348844909ee0ca2174c2d50a22160c17485e31c41110e2ca833b867626ca174c159025e0b54288822505aa083402485c31baa189c09381f50b6a0ba42238329945e1172174cdd505aa170c2da861f100a0aa416d8b9b05d213843ff415985aa04bc2e18583095a05641bd86710b6a18e41d68691067211244bf84f708de28bc63e8bc51bea31920acc58305aa12b431c815906d60d9c19c897e82b30b542c184ad0576178c16a8583095a012c2888627025e1974093837b0c721a442be8f6d05aa170c2da861f100a0b6c5cd82e909c2153c991877f1bea0564632412f85aa160c6858511096a04bc8ba822f80ae0e4a097c2d50b06342c3ef880505aa189c2c18511096a342c02b838d07ee18e4016812f045e2e3c2538f6c81470b5428885830976171425a91730b061444740820b0b8a12d473584430c4e20145018463024211ac209838d01be0fdc0168639098e0ca405144c7823e28e417b816501f6055225dc4bb05a9110e21f84430d2112ee2c184630b86342c2888f2f00ae0834977822e80d725cc4da889f00d6263a24fc64d16dd0bd630c82f488fb186423e42f58c160bd223ecdf909910bd617a82f082070fdc016830708fa1da408142f5825e08a2017c5110c72189c40285831c8a3db40178b8e8147049c31c892501460bd21a6c5bd1d550956326825482d311e40b441cb83960d321b8c30d15c90cee26b84dd134d0cd6039833a86070a24142828c85d30724088815485a318ac26784eb142d093626f824c84af136426b8c1284ab19245c342459232137c4954217842e09120cec09509ce06720dbc4eb199504de6058bf316a630346008af904aa2d4c09b8c0d15f20acc3158905150a05d60848d3a826f2fcc5a98c0d180206dc09b817504ab0dc458b859106320acc315914d19621f243e3930d0e620c0c6ec417589ca303416883190c56299c69887c90f8e13a498687310d923b540ab84c508de0a74285850d158a14b46bb92771bb104de5a98c0d036e0acc600862b05a209540ba8bf908e2134409b41b798022d4c6068a4b0a5a25da0bacaf90c5e18f40ba8b53036e0c6460641b797e60acc31782d1181a21945fc863d0f921df409884d1093e148c5b141758f921e1c3be825517e22fd42688471105e04c44468175020a0dec19a84e705d105d699187c905a2095412b855302ea2fb40db8be0866b0cd4600437386e61b8a257c4db0c7d0dd616a8c0116a6302c32187c922ba2a1466f89a284af095c1ba8be6890307d416c447f985a20940fa847b820a0b664df87a50361004e18782d8801f003c00942dd801e0b72183c00f060d100e00784028147003c0514415801e105223ac00f1c1111ce0078e4088b3003c4524455801e3aca011c00f004510760078b2e8833003c5bf4411801e2202204c00f1d29072600781c8880f003c72f43fd801e398a1fbc00f1c8d0f2e00788d28793003c20c43c5801e2c6a1d1c00f0e410e26007877682b7003c0ad40b7801e02da016c00f00590dd62de8be8866b16fc509417589a213745f1413782ea147c2928136863f0b545f98c0117fa135c12a863f0b6e301a179c33304920a4c4134097978a17b46d0408d89ba0e1c0d185eb0bda023404b42e9861e02546c8819f078e36ea16cc5c7012a0a3a143c31f19e9095e2de8c0084ab19345a9422f844a383a115c1f519cd089e21583a0843f0c4c73b90f2836f192c269418b8556062a0d8c30f012a171c14841a38b7a0e8a0bac521178905be1898334827704ec7848ea121d504ee34c85491e0104d65a9845716bd04be28a81e30991045e1fa87fc80b3256c4f3401380ee2df2008c1530aee01240978257095a08541138225027603642d682a522460cbc12f830b0022004c02382d5029e016405a8117032e) (ReplayFast.packedGroup 6 0x2b1205fc0bf0b8a003401f862f00ca18f43e487d30d1a4c341878ac51b3607d467d8b96817f003401f80bf01e62b142da862f00ca18f43e9868d0f924c341878d9b03ea33ec5ae40f3801a02fc0798c14817f003431780650c7a1f243d09323021a320c62585bd070e137405f410d807e00340868ac50b7a16d431780650c7a1f4c34687c9261a0c3c6cd81f519f62e1a086c4d9001a18bc032810d034609546b78ac4821b2b146da864d16d103ce5628c2509ae36d43268b5c807f2f54006c03f001a18bc324806508e605bc2dd810d13d500fe00681af02ea05e431780650c7a1f1c39887c9007e16ec0798a0082eb18bc032863d0f924c34253416f88e618fa01fc62f00ca18f43e4930d0c92129c2838b8110e228b2006c065035e00fc00685c7002e05bc0ba8ab3117a353453441758c5e18f43e9868d0f924c348ae8d9b104a07d467d86ca82df18bc31e87d30d1a12e448d816f16d500360d7803f001a0ce4032862f0c7a1f4c34687c922ba11fc54f85c7156605d4554400d801a07ec31780650c7a1f248ae81bd142a3a9c1a241bd8c5e18f43e486491d9a18fc269862f0c7a1f1c3248483055622f2006c1fb035e0194324895d001a0b1a0b7c1bd02dd03ce189930d0c5e0acc28d829d05ae03cc238871a897318bc31e87d30d1a1f249868a9b16ca12e46cd42d980f201d41474099842a3b62006c159001a026212bc6d30b423b520d7c1af00ca093c324862f0c7a1f248ae82570a0e29d427c8a0884af18bc31e87c922ba093c3248a0509f229c20d7c065035e18bc31e87c922ba15020d7c03f035e019416c82570673139c00b864f05b71a2418242d98c5e18f43e4915d14e20aac69d8c2d020a07d425542578b8e2f240ba8bc2835f01940d781fb8c5e019431e87c90f5200fc28a82d8835f06bc324862f0c7a18fc3e485b722ba14fa0bac471024903b628785cd0ab1010e1558174807f147c01f86490c5e0194270854701da18fc6c182db0b76228a01fc51f02f207ec87b87c9261a4574324806504ae147401f8043055620942a590f70f924c342dd85c113f60c4c28d8d47053a31cc238883a807f19242dc82db058e0ce426c803f16c9095e032890d0a92095a28fc6490c5e019428f8339037618fa28fc06503f6147c2e2801721ee1f4c34687c9261a366c0fa8cfb0aa20b6c5af455180ca1924083854b981e0b1a28fc01703f643dc3e9868d0f924c34032825705b615242db8a8f1b3607d428f85b519f5152616d86490c5e0b1c2838339001a308a16dc64905b5095e3248d95058e0ce4006825683f7192431780650c7a1f242a481fb0c3e154c28384dd175515263248bb1175216e426c863e8a8f01942e0863e8a3f16dc2dc8b58897307d467d429d8c5e187c14e4361897231042688c68853b3cf42d1829c85b716e426e82c6840f16ec4f5410d8c9235bc2dd8361115103b603289e9058d022610a87b1052100fe6cd862f0c7a1f248ae8825007e0aac3e38731261a0b6c189851b1e7a147c16b80ed03b6081c044810c8a87297c26b8a628a8323f453e8ea7177114fe53b88f71d4e2eca294c37b0a49149e324861f1ad114962e189fd1da513e63178db709f1049618781248a4706e47324125812a0492290c62f0c9218fa276cc2d00ca148428f8db709d914864af821f1315147e3178c2d0d4608c46ec44f9932a141c4c844ab937e12a665c81b084af095c623400d8c5e18f43e487a11a1a20d43d485b7261a45743248d6f1ae203ac00644778c9222321adc95512d207fc4f0424f8b76283a0fdc5b9175903ae2db90f70f8e192431782ab090635ba021c4f913c90036021850d0c9220940fd88c706b603ac00685410e2e11dc25484ab0fca146c12745158b6e145228cc5b9160d145642b850d161207d41bd84f687d302ec1f441ed818607b21e5c24d0795144e2718546849b144c126412589ae21ea05fc6210249017605f805c82530314094450789ae18fa282c0ed0e0505fe1f6817e8a070f0c40444fd8c9a207a27cc87114b913de0098e171b2113b618989fe89b7430c86483b121a10db61b68e908907187c2868b090906150a26acb2109ae2c42269cc531d9a24da184c64f17ba0c22265cc5709ae3222263cb9b111912ee58684d7163912e66208c4685b332745e68c5305b22aea256c4d71381129e511887116d5121660f85b918f10d866ef85bb02120d844fb447388e6246c26d8c4c88e7135c26f893088df2c34527890b119d1176529844f9b062352221c1dd075316ac96e433995162a6c26e8a8c863b0c7458084dd16150ca658f84d7161d0c7626c84d715f90ba61748b0b09b62322177c43b0751091612289f30b6e27d2122c5bb0b7e2c9a04cc919048a311a032c06501310a5e26f81091041025e14b88171dee0ef477e406585de144403285831baa025c01785111d0207d419440978b063a040fa802f0b2a339c4be406580ca2fcc0328595136501960328dd505de00bc2c1809709ae323c5e48b21145a0b6c5c0409797360c743178b3513ee16ec04b845c863b45343e4877d22ba14446d085b5096a342c1bd81f50ea9025e0fa809706f612b2036c6491669019603281f5005e01b418e8339158a2a245258ab304ca296a19cc1f5005e0ca66738af880db2e6c017859500ca07d417785110b060ca419c896f061a))) (q (ReplayFast.packedGroup 6 0x5440a589be807f019401f427f904e47bc0d8408d8b3a390a01fc03f03a20232011d2970046463c00e408d807e023413f851d012a26fc12f832f02f216740a5903f1ed205240b880311de509fe28e8c6f17362cf419c8b470a910446088853c8467361454f408d8c861f248ae806b03ea02343d0823304fd023603581f5011a2b12168c02b19850b1e98c83311d490946107806a826f057422040eb8e2e094201fc03f0b1e147409b403f807e16dc32482c705a218bc16e84af10aa03ac4d642d1807e16dc32482d0858f00fc2db864902b20b1c456833f14990b76075891a807f2b1459a862f1b362f04101803e85a30ba4446427b84062262119cd9b0a2507960328540838b0424161852b091106ee0658cac826304c455d41af968e2582097c7a90b6101ae00382d500d5023628685b710e501ae097806b011a06bc5b889dc835f16f461d412f80d6001c650406b811a001c53387c90f421bac0dd81af00d604ba0ddc6eb190a01ac61741af970214b44e2411589ba0452098c9371b06314a097c9a90a5a080c6868b5c822b16f46ba408d800e26f454981151566023454f4115800e2aea086c34f070503b66ed8df70466342204bc09702a6136a033cac504062742005c30f035d001e003806500161a24033830f035e28bc32187c90efa31f42e2888d090a0dec69c409d81820c9a04dc77d0641002e03284e10136195c005409b911a19343248ac50d9a17a2033cc0f1b62131a021c6170c220712005c1070392026c08482cc800f001c033800b0b8a34e4021829f0f5a019404e82f703a203ca04ecb9b181e0414446809b820e04340e440679b62019460784c6801702742e2830b001614440338007053e1f6c08a828e810303ec157400b800e02742e2830b053e34e42cd87db03ca0a3a003c00b0a2204c418680070b8a04ba003c131061a001c69c866501da1142003c00b0262010c288862701da074418686391d6a02041a9865b0cce001c04d8051230a0e4c1b583671dbd001e8a08deb061a18e40038ec502220db4748807722d6101c16e82e506ce12dc97585808263002c288809d0b8a0c2c097c28900ce04566f5825c813b36c4032809c8217166c740409d973612e2005c043001603b42cd830d024e07446f6810a8017002c2e2830b0512166c735825c8017010c27080ed0b36002c093810a801736c403286650ce60d4c8d5809d1736002c5b1812f0c7d042e17a84c881e7049c0aa40ed85ee010a058c96d0a0e25aa035c4d916c5010e021806d063a0194035406d8a322cd2035c06d1119010e5cd80650c5e010c19d89d70c7d010e021800d04f606ec035832f02f231f4032862f0c7a1f2412f82ab0c3e02c41bd80670a12144407687bc81630194317863d0f921df405880f281db0194317863d0f9e1914076847118ca0b4460b40ed990231e40768c7481e7134c60f40b180ca18bc31e87c90efa02c42428a2f0d360b442458131021631ac5fc811501e605c41ff42d1989a310c6f982d0890b041c0988484816332040988c6480d706ec021827b09ca00340e88c0f00ca18bc31e87c9261a2e6c3178bc11b6a0414058815703661b24035427b8376019428f8db10c5e019413d85499446141c51645479bba2a7a0ddc065158a06ec324862f15262a7c26e863e8a430424086c829114e18f2021c10d09c201940218c5d020e1482021c62f00ca010c31e87c922ba0b3475381c8808701942a383390c5e010a2a3c62f00ca251449886490a0d150623b8ac486732b1454f8ab314a6192419c453f945603f228fc1fd1b350c8619085528a37370459a44c18f26130400e44a1945a135c5114337866e276a09fc13f09410cde19b8bda8a2b0e3429244f989f2272a289c5bd160d13e62de89a889db32a42db8c9e89a704c460b406f806a01ba25cc4e11119129e5c485bf1401120e26b8b7a89032e0426b8b6a88ff2d1426b8b4088df37bc63584d118990b066b1842283df07bc160427588da135c13a446d98ca337462e429d8c360a72227c64f17a110561b784a0868f199c1a38ec485830b046294383988e0e04611434f87060e14608413b8cbe193c32e807f1dae04ea19cc62f0a0d0c4e31b84150b010c162738413140639ba0cbc55d1ed9001e0038197069d0b5e16b8ed8848b091460342d7a11e0ee48494267a0b23d4c13390828277109472b4001806600c40004097812e04ea15ec3dd079a0ec41e841bd837a0af41e183bd1dd50af677983bf21850a7630c837884ab491c51b424599de30320fdc457187106f68688ef1078243020d7c64f09ca0c120d1c51307ed05d65538415083105be73f8012824b39ec31a931881e729ec23690f8801b00340798b34821b23545888d8314a503ce079800d09a903ce0068b210c920194079888d001a3702079c00d14a6019400680f3024a2bcc086844f1621043632187d30d1a1f248ae85c316220434529412581e6003432480650c3e190c3e487d322ba154c34685b50b6e09145778b1d149e11bc586810d824a29e42fd810509020af2079c00d063a019400686490a32223201fc899021226c2006c00d007e2b1431780650c7a1f248ae87d30d1a1f1c398930d09da28346db8998817f01e403a87fa807f00fc006862f00ca2b141558cf31a7500fe006862f00ca00fc31e87c90fa6457434680bf08fe) (q (ReplayFast.packedGroup 6 0x2441c78422807b0e3c1fe403b9b7e0b0c158868d147e1a3c26b8082803731ec56540038c22002c3b4864f0b8a000c1268e81096a07d41bd803b0036104c10a83dd05360c7c1db83d109221b1c6218b77124e0ae4554403b8cc200ec3d891f28077193c3088609053600ec1e3913f08021a741f983dd08920edc2bd824507d500ee03f83350e4e05ca001c0030076082412e403b80062ac400586610c9e185430886090c260fb42e2825f099e0e3404482fb069600f414882fd00e600ec20081f307ba14ec1f5403d95620d4403c864f07da097c00d808f082609dc03f83d307ba0d9421480cd0462112c1f5839f07120f441f3835d09e604b2001c611197a1984327800b0b8a097c001828f013e065400d84130f620cf403f807306c60f4c1a583550622057c0ed831b0752380a001c6610cbe171429c8e89000600f414687b7084a10f407080b6807b14e4327800b07da097c528803d009246a41f8910f00fe0f3417d836307a60f9c97786a106b204b42c683510eda16ac0754049807a023c0058a510b8a197c29c8e8904be106c03a8049042a0f1c17d836306ca0f741f9921b06a20fac21581dd0892107416482ff06fd01d6327865f0a72171420d913f011e002c52883ed243201d41b2403d80161714001808f04be00f4064865f0a72106c1e380930092085417d836305920f741aa83f306a20bfc215882c8093463c02483ea81272944327865f0a72106c89f80930b960d9470f8e251b52386c180804906ae0ec465d8de30eca0532064c64f0cbe14e420d913f14a203242c686a10222387c7128da91c36378c2ab80cb05cd0446049858c8193193c70a40938c9e197c29c841b227e0fb490c8075857a06b41ee403d94a246a41f8807f06c60d941a483d325de03241f586a10b5610d404983508007171432f85390016193c1f680b5007a00a46ab87130d3a29440da81a708360fc497783cd06c60d941a483e707a60fac00180c9270a13ca01ec5c50cbe14e474482090016097c105803d14a201d408886110c2646a41f8837900fe0f4c1b1836506920e740e681b525de0964064841f08860d42088c53900ea197c20d83c70a7202a490c83f3079a0f741a4842b1e6a060a03ac1a7035206943098609082a01fa01ec5390cc2197c00583ed0b8a0a343db842525de0f1c1f883eb05fa0fcc1e682fb087200f437281670691002e313830f012a018c03a89bf033a03dc0888f3b00160ffc7308e59016a04ec12e8136822301d44df830f033a03dc03b8063012a04440ad865b00ea26fc187819d01ee01dc04a862702ca082c1c682df1b22213468e8ad282cb01d44df830f033a03dc03181b104de06c41878075033a056c32d80630c4e130473f415b8cb601d44df830f033a03dc03b86270c1a183c3058cbd02ca0f2c23a859a803b139c00e815b096d09be8a8916a82cb059403a89bf061e067407b8077012a082c1c682df1b2234748b5416580ea26fc187819d01ee01dc03180950223004c413820b22a20b7c8b5407580c6139c2e28111100e01d41c684a9041634cc65c88268223139c0318095061e17143138793104e05940fc406380c6044429c8d91100e10f4680811100c614e4403847b09ce025418785c5137e067407b820b05be45ac05482c08223018c23d8627012a0c3c2e2801303a226fc0ce80f702221044252838d005a07c42cd830922d60c1468e826e8613139c184406380c611ee03d80a5015e11ac00e406383a2018a179c1f50d1a11ea00fc01f020a4c64392915d254e1d341798758803f139c04a830f137e067c0dc801e836f18cc18c81b689bf161486a44db8c4a1d3a269c0c30e69133e31384a50cba1872264cb3b098f00fc59444af895e258a106c161041912be2578ecf1b4e27b2257c9cd1d9e28ca1bac515000d0c7e18f806518150c7e6068c0b063e2a146058a670f9245741ba81f509ea2d4a1bac375174e2a1425789051816299c3e4915d000e2d4c68f810503a226fc5098e4b13450dd66058a670fa61a345fe837513460cbc34487c721f612bc4828c0b098e284c0058bf909d633dc5a944c79bae2d4a257c4af150912e626f8520895f302c6c18bf2863f3034315831e838b1df48ae8ecd09be071224fc1f500d50ade15b8bcc8417082c104802c8003000403444558c3a07a407f8454893b10c492f431d863a25a453b81fd1415122650f8d7d153901d603a807b08410fbe21483ef0db50a2e1d8828a890b46bc08c445181763bfc3824437a11e10dc84a4307805e1b1215bc9cb052a28c209bc793104d024e0ee92dc80c7093403180928257189c1c6838f0a660fdc01683070ed204aa049ce6b005a082c1e540158b8a00541058093093904ae15b812a821304243bd8136880f015c016424f849e2f521ffc4e70b862e921c1c38d071e0fda1b6c5850b2e41aa1b5c2a305aa1674835434d8c420d321adcc9506a7135c631434f869e26b426889b6869f133c4d5433f9bfa2aca19dcbc909ae2ee219cc29513d507fe0ff921d12c107fe0ff820512dd0b0616084628647326426b8c6683970c3419181ca86632ad426b8aa082230c340e88110864f191c24f429989d20a620fdcc9503f6302a190ce6d13910a761d5829c863b14741ad42f5842a448c025842485d3085490c80db08490b968ae930d058d0b7601f800c82a3) (ReplayFast.packedGroup 6 0x13fc81583a31ea601fc848805b015202ac011909309fe40ac1d18f5301ba421401480a90156008c84984ff20560e8c7a980d71db20374842842d00761ff435d92572542017402f8183074e42342a285390b3101fe011909309fe40ac06e9085015202ac1d18f5301ae3b6401d80291e72045a014c25f04d6098c0149058800b42540028f5300e640ac06b80dd009301fc024909080ff035c76c803101ba42140119093085a00ec05c807f08b6050c3b98b9125121ff412f8263005101fe01190930156016e1f683fb00b64232039c023212600ec0dd406f80764a8425f4005800a425202fced9172201bc82c400581a642140119093085a00ec23080d10009017628b84bc800b40ac0119093000a1dc2024ced9006242140119093085a00ec1fa809d0286097c1318029172100ee011909300e600ec84b83c31db2033c06b84911ea640ac84a84ff0046424c21680b90d3e04741f683f50946446c848403b80e602ac0ec80730046424c05c80ab1bca379c84c842f00fe425401d908d222a0d9c02f8545032e159c24c848f1fb6012476c805d210a034c06e8f53205613fc0418fa101f63d5c0bc84d2810706143bc936280bb425484c80b90152029402e8f5300a20fdc19682ef21150176011909321320a4c21780b9015637946f393210bba17542619083102a01745a18455172101260119093085e02e406780d71ea60124815403b80fe42540119093085e02e41df8ed9019e035c7a9902b07f600ec27f8e0a80ff1244039c023212602e416b908f019e035c21583b11ea640ac8468049a23a0122031c13d1fb5016e1b483e48093012c01d803d87da0fd44c990908077202c0a48fa0804702e407080d501b642147a98ed9006200ec056806901fa416428b80230e7e2062011c0232132038484280db1db203547a9803b01fa088428b403b8046426406d8ed901be40ac06a8f5301c2421405c80ab014a37946f386ad25424a2418f803d1f42012402d803b211a0f040ec90968077445c1b3826d00aa15cc2b682bb091e00ea02dc43710d5012676c80310922423c40c83bb00aa425c23183ed108e021c82c825f04c614e42ad9082807b1ab4944818506be1f041f4905904be00a640e90828047036c76c80d51ea600c405c8023005220640348029211e10e405c9210805300a424890948053038484280db1db203547a9803101be40ac05c843b0ed6494494486f3242600a47d081850f820a540e0402981be40ac06a8f5301b610ec05c80e1210a008c846886b254200f440c8029014a37946f3805309323f6c247849706fa07a4072802d06de42443dd825f22e900f625f8ed8807703ec20140299db200c45c892128047008c84784390b96036c76c80d51ea600c405c876b2512484c06d8ed901aa3d4c06f902b01c242140528517172214e402b803b00520c4c2cc403b872a0b3c1f6880b1f41008e070908501b63b6406a8f530062037c81580b9015602946f28de706ce44e42488499091e42547ed843b24260df45c880e503d2101a010cd5b1ab219da00ec03b003a1204010824b00461d2c14a81028077135401d802f06b500ee1ad803b0205008e011833a80770cfc60783ed00460074239817903fa00ec71e847e807707f432b8295007618f40f585ef1b7e1cac61b81df1c9a091c13882731b8a00c4228403b852a07f432b87c90fa61a5c8ae803b04e5008e607803d06b6016c017801d04be194c32b804900460c8431580b1168e309c2568488809301cc01ec05b00c61444266847308de189c5ee830d003a097c01e917500920f7c1fe8b751a020582024c01d04be11cc8ba85110b86189c2668bdd00920ff201ec46f00c614442e184cd0c4e016c5ee835b094a0dd401e405b86b6019400e807f158a0ca467381fd00b501fe00e835b0902048c26a827d14cd018e031810280e70d6c0398d9f067d018e240812306b600740318c8b0b16299c3e4915d1c960cfa031c12304ea00741ad865709ae08bc62c8a6700421f24125850f025d016e4e184d71361008e4c384d71305008662e84d7191d007600e802100b611cc60784a100c601fc1b0401d88e6020c02d8c0f094213345ee801d0cc60bdc04a85c7061a072c8f98845081100762668bdd08e6020c02d864f181e128404a85c700c60c3422780230c2e1864305816f03d2097441383470f3a00740b5816102ea0dda011cc0f108a1334239805b0942303c04182f717ba008c03181690812209c5588eed0b3a09d426f40838106016c2398c0f0942018c010803f06c1020e02d8473181e12840318083099600fc191408380b6020c01f835a8107016c2398c0f0942018c266808309760194315863d0f924c34044848316cd022632785c7061a0c6469884e91daa1b241248157104e067426286050f39016e02d8c0e80eb067c1248d2e80b701d41a9805a80eb016c03a84a080ff195c04840758112135c32b8a9f16e2040a02dc4a1011201fc02d8c9100ea0cc41568f550935016e02d833a812308cc5b8834e80b71284044865700b6150c5b8898680b71284239807f00b6023c55b405b861e299c0df83150f921f4c0dc930d0d1a0674199829302ae016c413408f855a190c3f98cff05e61f4a044c473001601ca041cc5509ae321a03fc06506b501d65b684d7170501ce62984d71909008e011827e8093)))) (q (q (ReplayFast.packedGroup 6 0x3d4c01b843d080a11a201bd0930012423400786ab1df200b60a78ed8801f002484691e72416060c012908e8003053c03e80271f42001476c80bb005a06048058001088a003a000ced9001242340138fa1211e206400086ab23ce482c3b78077086d00b676c80bb004e3e84004908d00820014014843d005a2064430803c805b00a40138fa100124234020814107da00b40424009937200247a94029a12603040138fa1007200dc76c804d21220fd457b803d0d7600a416b404d8012013201bc04d2126009c7d0813d1fb600dc060803900d10136849908d0f1e3b64039804d211d01ce049875280d30fd49b187c30109013606080271f4200e401286d725121d4c042908d07da012c1e7403780124242016c6bb005348bc012c0271f42126402d400986d2009c7d08009004a12647ed93630dae44d494486b1097e3b64025814f2056105c40540098012424c200806e801300240168ed880130304014908f0856009c7d0803900d21aac8f383a1001200dc7ed8495212a0134039902a809b009c7d0818509fe0132039d08f005203040138fa1007201a421586ab23ce0e84004803702723f6a01bc70310b500b64dc8f5300520da4847842b00960e4c1f680271f42053c09e902b1fb6202c01b86b680530da422980271f420b5c02589b9029e0e4c7a9902b027a0fb44058f5f1fb500962488005212a00943d6802c804b111400280292236128c0398025212501ce0138fa1000a10b424c8fdb05a613fc22b807320563d4c0c787da8053111400283ed0802102c7a980731fb61eb40144073804e3e8400293630dae003c944880b205500b676c80271f4200cc805807307da1004205909300523d4c0608fdb030200b4042407386d200143a383930722424c02b800703f5018e02f86bb245e018c039900a80c7475c0314077892a016a039c0271f4200149b18fdb03561162037c43d000a119202fc0271f420fb4202880b1ea5016e9b18fda80a30fb41fa839300a23d4a02acef916a20fba026c0bb097e1ac42ed81c2807b12fc05d8780806f479c9058484805b1f0c8eb4027804e42340a48ed9006e051481580c302663f6c00e8105007a01a435586ad2416173c08d8119001203bc016851d199e0e2c1f6848708c619e484987d121ee07ea01ec027211a001402688192226424a016c59d05aa425a013c027211e052476c802d028a04cc8158fdb03da118c849402d804e423c76c802d212600f40a2902a807b3b642098f530802424401e83bb212e10c41ae87391db202ec01883ed00aa1d74944808502f205f4568900a805b009c8478145205607b40998fda804f01546f28de70dfa0d9c1c983ed00b6402c0168f57004e03e407a8fdb00be144466b405f86ce0e6c1d78e510e224244213909523ae12cc36b924507b6097440a402d80aa0d9c1c986fd09ce308408780550dfa0d9c016841100aa1bf41b383930016016c8058de51bce05240998ed91fb6141402f81e71ed9017e358800520b202b4152908480b7015437e83670726170c0028de51bce01dc07b802d0822016c81584910292425476c811302f2139c0c881931ea63cc433b8031091e125c1d68b570806099c23587b509fe424a02dc0f7031a0aba026c3bf02923b62024c26b0a7d00f61ae84310d7e12fa01dc3ed072100a624c82d6804703047a78084800b00f484a800500e640aa002c005015602a41d180dd1ea64214011825f04c6420c0f8825a804700ec35d80a901560e8c7a980d71db200c40148023212602e43d38117010e423484883ed10dd00ee05480ab07463d4c06b806f1db100a601e80050c36008c84984a3005200ec80584c50ce219d427180491ea605f40c0902b1f42035c06e9085009a014c02a8b9120b20a44846826b07f6255a026c005094600a401d900b00923d4c0c08fa101f21ca2024c005094600ec805802902f20344815817b1f4203e4026403b805205e400280a91e8500a60119093007a425421680b900fe3d4c02f902b009200a484784991fb647740b1900b01ba421406b8ed90076016c34a404980be40ac06e80d700fe3d4c01e80492129017e0119093007a425421680b900bd01fe0119093007a425421680b901a240ac02fc4ff09e217f437d81c280b7097c131805a807b008c849803d08560176248908e80b74bfc841403d807602e42488495211e3d147ed40058046424c05c805b211e020c7a98005211a0fec04e400580ba020c7a980232126012c01e805d01b242140418f530046424c02d908f085600ec05c800520b23d3c423400580ba00146f28de70096124c246861d0a6e1d9a02ec0831ea6008c849805b211e10ac002803b015602a40528ed900fe40ac1e290850112017402f809f211a024484884fb094605b2049c0930d75027e01190930172027614587750127495c0c1405fa10a416402f8641108d02461b485391b1d02261f6800501063d4c011909307ea42441fd8daf211901fe76c802300fe424a041c0232126001402d908f019e3b64068902b00ff12540f68fda80b71244002c023212602ac0548de51bce4254216800509fe40ac06b83a301ba3b647a990850052423c02d805d092e123c1b9405d8076008c84980b915ce017202dc0050052423c05480ab0046424c84a84ff20560e8c7a983ed07ea35b48484029815202ac0119093212a) (q (ReplayFast.packedGroup 6 0xc5416340a9803a2c0a04ec4710139029e101898a809b2acc026892a814b19342fa864910da1b3415f40a19c960142048c0911401027e0e484f503650276268854c813724dc01284b918a5026600e888c81270154673851a812316ec5cb408f80e61f24017861f0aa62d8c5bc40818c4e0202044d0c10a7241ba043c135170102166218d83124d01c60a4808700e2035c81f80d9042a3da47d980890f82021435d4089a15e3da412f826b0fee35048384087842a3da48919219008e41c47d980850d761bdc0a7903f074a02f41af87c103824dbc8574085a45e04f49b18fe88107161c4504013820a004a03fc6230ebd01f601f802f168e015203bd2f7052101d687490ef077e3c3202fc05f156501ce017864280df13b4745800b1b8501a66a48d4b0ced018e0f1828480bf13d45c0405d8b7a13641404051938a25bc028810513663ac44ed405192de26cc00e89db1b06226c02f899b00c625f487b8ce70f921f4c0fa930d0d1a0144255805c80a326a400389cb09f20e1c0284063803a25bc4ed89b300be360c44d89db005e190c3e4915d12de263426d84f503ea018c00384f880c725bc4ed802f131a266c04780a680bf25bc4ed89b31b06226c00e830d00be25f401786430f924574986898d09b613d40fa81d100d6004c2738961033609a4697405f92de276c4d98d83113607444d989db0c5e45343e4930d058a00fc4e5896f1b06226c18689dd00be139c0cd81570d92263202fc96f0456001a02ec98d043e258202dc0a11049010e305804280ab009456540518c46026a021c6030085013600e852118990116657831517b50106684803d9cce0ed472e4039893e343201bc6271ac900b64ef896712a208144bc40278402273c51a81fd157d009654f8025155213443258acd004e2b1410382ea804f009c566806514ce1f1c87d802515523b6c5594027959a019453387c90efa2b14016862b14d22a7c0128aa909a22a142a383811526002c013859f0201009e566862b14d200945548a9f117a05743f187890f164c8c345863d0d92009a012cac50c9200940e48065153e2a4c26e888c80670e0418f4025958a00b454f8a69004a294c019800b13d62b341328ab2806729a40128a53056601945628159159a299c5b183190f9208743624025959a2acc5628a6900ca190c01288bd02b2079410387d30d1a00b441581f714fa00540d1803300ca2b14327802d158211e43fa4025804a2b143248acd003a0baa016c02d156500ce1888a90805b2aec6ae8a9f09ae2b141a28476804f00bc5294025958a0d1400582068003086c000401389ce0c3c04a80750025003e2d08009862a0c1a002c2d5000a083c1518009056e28c45e689cb157607f46cd836d165218e43218cff07c61f3c154831105da30dc10b400985aa00140ff8009001e27ac6d686430f92457466f84a6801f001416a800903fe083c0078a7d06720daa007c00505aa2d1a004c1af12dd001619b820f095e0daa000c0271f42009476c800900024244002909309323f6c0738ade800b00148898009801240ac09c80251fb6423c0009091004e3e8400780451ca5003e0138fa11db200cc0078fdb01ce0004848908f06ba10c4004902b05ae0d0408c87490dae075c92283d9102a471c06280bb210a3d4c13b825a805344d49b140258012053c815400f9fb6003c01e9092801f0024815800f018e00b2007d08f00024244007922f0939003e01393631f4100260138fa1000a002400790930052032c27f8f53004a423401b83ed0fb605e40e186f7245e00e4020805a8073003c8498025211a00dc000909106ce014201bc0371fb600e424c8041801e423c020813d05ad0106000909106ba495c0078227212500e60078009212613fc065800121221dd48944037804e3e84004800f212613fc0658001212210cc22f8f5b0ee9009600780291ea6002484984ff0002424402a8098801f00e484680012122009c7d0800f1ea60fe440592890099003e01c80012122009c7d08025211e003c24e805d245e00dc40c4025800242440048433004a44d4020935c80bb0004848800f1e6e1272026c00121220024219800f0ed5010606180988073002401c8fdb004e3e840738001212210cc8e3837d018642143d88ed8807345cc01c900b0082128c25840418932423c000909122e63b64061800908661dac92283d7007b0fb423140399db2030c0138fa1000242440048433096647740744037827a016a004d0950922002401c8029006e0b5a01cd095000a449a01bc2151ea5002600490948053009c7d081850051003e05e80c301323d4a004c491211e000484880271f42125472980451fb5000601b800f1ea6000481580271f4206140148009211a010403783ed00c63b6440c803c806f0004815800f1ea6009c7d08185005210f400280250dae4a2402f8464801f00e42029093000240ac026909509fe00dc065840f081a00248468de51bce01a40bc81c7065e003c3558ef91db24b6400b81f8809b013402e4069800240ac0659095006e13fc0e1404d800240ac01c840521260fb4004908d076210ac397403980de424c004908d004e3e8401c8491092a423c7ed842b07621dbc022d13726c500e6000902b00de424c0658009211a425427f8037038605e40228ed91df2003c3554037801e1bca000c0050002) (ReplayFast.packedGroup 6 0xb60bc825f065e02540e889bf005a0b542ce81511de63da481f803102e100d601f8aba8053054c014402d828e0b54014c59d00e1008e4fc8050804300742a94019803231fc6408aa900f62dda00ccc71004231fc640806514ce1f248ae80191551008663f80210016001c0fa8c811552088c5bb402198fe021455440058a3a001200cca2900a2392c5bb4011802204f401140118022008c0148f05006a00b46c080190cd6198c011866d0c4e19bc2c28e831afe38a473c842f029e05246de82a1004100d606d912680531244008c0230022036c1f88023042a448c02381530cd600643378291004619b431386631b9601a4693814f1b56068478340118c4e167401680230c0617fc0cc8029075600442be402980520c7c335866d0c4e16141cd8e5d083607ba016c02302a6008c33686270cd60c7c0168e43006a38ec01d8e3504da158c719839b0922106c0a78e3f021a13fc6d5403b9c760c7c01d83b11c6500ee011866d0c4e19ac0258391072e0da410a8420806b036c192402d863e008c33686270cde198c335802d1c6a0ecc1db8e331c7605240a7813d072201a46d58d6b07da086401e402d863e008c336866f0cc619ac22680291c660ef471d8149029e04f406d80691b5635ac232936307da1b5c944880b042a349a014c0230c4e3bd2011c0510046189c01480190c4e008c6f0803b0b3a38a2015c3bf063d00a60148243046e16746fb402980a2189c0118ce50076014a011c0190c4e19bc33580230b2e16145b98d091c5200ac0148ddb051208f44b040298032189c337866b03c600a2015c62704be083c00c8e291bb6098470640238c4e00b401580230b3a0102016c02d0056008c313856b0aee342473c8e8300a208f46ed8503006a018c72e8d3707f606b2020c5f9063d00b600c802b1c5215ac00c8ceb0046388c70e83b9063d00ae01180190cda189c337866b005a388c02081e3006a018c1078e19084a348c0158302808300640168ceb1b8e0904028403580ae0f52016c0410046340c00c866d0c4e19bc3358051047e33840f183d500c6083c02b842519aa0c0c67c802b9d760fec0178c388047020c18f80230032189c026859d1c52376c11e80c5006a01240168e5d02fe00ac0568545003238a435586ad23f64a2446888471bee34dc2bb84671d061f84738402b887e00647148491075e0e6c73e802b1ce208a421981291bed012600c8e29047a189c1c8841307da012469b40538b3a3422026cf051a11008e02980228077006411d823919d500a6181820e80470c7c782803b009a3c1400c86270cde19ac21f80831a1238a4062820f05a2097c1d785450922126473e8d7f004615dc6fb8237005210cc738846723e500a64349199058a0cbc17c4023803238a4062866d0c0617fc33786630cd63a0c2be843b00464d74014802080a7015c00c86270cde19ac10782d10f7e0e642098076809b189c678808d0032384c020c24300a100f671984131a4d00b6030802d007900ee020802d805a05dc67e402d87660eec67c402380a60f5200ccf05003200b417b862704210066016801900464dec0f08fc90046189c10781e1005a048418f859d05aa00ec2fc8ddb068612444ec805880470134016829f0046189c18f859d05aa390c1a1806708d639e40fd8079011e3424248850313b2376c4e38ab30406321a047c66d0cd60bd203cc31f0c0617fc03c857e80cf0c7c01186030bfe023a026c02d0032008c31386030bfe00fc033806b01060c7c2ce804d0812023e1d6857f05964bbc03cc4ef0bf1013601686270b3a390c1a1831f053e02d4235815302a217e4026849113b1019e016803f00ce008c313860303ea45fc77685cb01061b1403c8a4f06322992041c62705a901e601f8627184e366c56d4067805a32bc01f8627194100ee7218e3b078633c2016c067005a4cec335866f017e45447e4879326aa02cc01d402da2a20be4313820f1b960c74016832b004e0c5c7174067858a008c3138793054e4d542d680b900760c7c78282d51cf217e4721857705c23a0c6bf842f142100ee313800504be0c7c2ce82d51cf234dc68483bf0a063974076803b0a7d008e31385970c4e161401185df03123a0a011c62700ca177c741846d00461f2c6ed806700f20b7403987c90f421ea40718083158a080c12940838a160924336866b0b9a16dc2d98835159a30ec1e3837b040a108c13b8a4480f332742e68ca080cf189c64d80650f96376c12485df1d0611b4336866b05ba01cc3e487a10f52019c41a8ce30fca0dec61883c72526108a011c0650bbe3a0c2368cd100f238340118ca50c4e326c236806505ba01cc3e487a119c630c4047808300a9023e2d080650b520b7403987c90f4214bc0fa883506f61ea427b82548107071449f402380ca383431380230b9a16846508acd05ba01cc3e487a101060142011c0651c1a33443138ac5193a0b7403987c9022a071404e8023186a21140474023816e008c0698d36813b189c64e806519a22b1416e80730f9207144a28169011d008e05b8fc90172038468486f91cf200c46ed8503085e008a047c627193a31e42688ac50c4e0b7404786b5172e01ee296805080f319b4313807900f602bc4028bdd19a2383473885e103aa3a0c2d5887910fe2164562884310c621d431682ad013902c618a86ee8157))) (q (ReplayFast.packedGroup 6 0x9c0178d2509fa04140fa81d10116003c0048319036e0134163400f80060bdc07987ad1a71003602a802500623a4c013400780aa009401a84dd0c46000401686470b4e1a140038e4b004d000e02a8003008611cc0008056800700b402a80390c8e009431180330002009c0228003006a137403f80b10d0a1a2c0dc80ab002e0162001c027003e008c00340018042000400285b70019000602a8001001e00c40128041007a005c001800100520b6a000c03d005a000c0178055001e00c4012803b001a000401380151d2604243928029009643ec0088049007e362c59884e90622011c02783f7152100460258511006e00441c1804f05390006006802d000600bc007801b00aa00c4012803b0b6a002415586330002144431b80811d4e0a5c02d87250e5a0dec014803721f619ec69c82e900a6012c31b8657003204fc27486810a02172c2d0802b1dc63a6200cc04b0756124410580ff0031014e0298e9b093200ac2918154800300b4007801b0bbe00fc024800900a208b410d800102963e9a02fc54f03a6028400340418082061c0134037809600da02ccc0f1b62001c02881fd09fa009a019c4e7006a139c010804d004a00cc6c440579a4a009a029ce9b1f5e0ed418f4019898a0062027c3e1003101362728018809711e400c4005800a327a022c0050089006e002801a809300146534043800a31ea020c0050bcd00fe00282e2807b00146e1403b800a221a01cc00517b500d60028c38806300144a5402f800a3252016c005195d009e0028b9c804b00146314021800a3a2a007c00500dd00360028ca88013001459d40079486001602a8005000e002401381f5003a01946e88d9b00da2c44005845c8013001c0048027158a07d400e806501263742004c649000e0074032800916c6299c3e4930d0b76280412b8dc08013001c00e8065167a373431f4007801a002403987c9003a2e6c30f8031000a001c2a98107002a1714012915d16d6217427a931903ea041417b800f0c7209e46858127070604ac11282f0801f00240108004801b0144002800900e61f24003802500ca12e45cd915d003a00342e188e909ea392c0fa88a90616005416c800f0043042c20882f7023e010a007c00300e61f243be85110c7209e401e837b070608d4016400d8c3e0b342a9400780120bdc007801902f201cc3e4877d00120cbc0028065004a00340fa8007001600ba006c02500e61f248ae805f09ea2e7c0068b6a801f01cc3e4915d003a00140328051001e144401d831f0042001c23181f5004a027c26d8b5f16d6021c1c0808921a1008615a84e517ba002418680050b86002c422838308fa34e401a820d1a022dd2007c01d001e2e6c03987c721f61f248ae801d0c3e009401c85531b62373405182991b15003e5cd80730f92457430f800b000e07d404f8552801b01cc3e487870efa0b144178cc90dd21102004c00d0012007403987c90c3e2e6c2a94009801200140108bd50b722eb4005800f17710086004800d00e61f248ae80050042002c00381f5013d008602a800d00e61f4c34687c9261a4574007891b16d60494632400f80aa008400786cb1d622e02010c283129900260068051004200fc02a824f012201cc3e9868d00ca375c0048d210b4228f201fc065004200745b14021801a01cc3e4915d00a2187c6e680210bea19245208dbf10d900d629a881b22ea00d201cca3d1c962e5a007c00d00ca299c3e4930d22ba3a4c1568945001e23f2017c05103ea07f45118df10a4900160178005026100be017803900ca00140128b8914ce1f24986915d184e004c24f402f80a200e40328a670f924574002802f1576392c5184039800a3282017c0051711003e0078e30800b0b74017803f050e00e40028b5e8073001428e86eb007201cc3e48ac5003a136a01cc0730f921e840178005007100fe0028c1700e61f24193834d1899001600e831f004a0b7403987c9261a45740178005007e010400980a716d20e142984041808200fc01282dd00e61f248ae88e704f613d2020c03f004a0b7403987c922ba05e405281c518b900fe16e80730a4e1f22002c041000a00fc03987c922ba07fc50084f50049011e25b8018808301f4002401389ea4c640fa80128023004420c403d8022391201dc011088d00d600883fc805b00441e44027804e001c01684e700160194294861f003a190c3e48b9b00621df42458105261a2e6c006830d111a01540498dcd012207440cd82e502ae0c6441e8dc104d227d2018cddf0aa500b6018845d004e001c01885c31a720dec032802d0c861f243be801d0916192432187c9261a02a402a84b9129a095c36840319622019401686490c5e18f43e4930d18ca02a412b8b6a805b1804562402989c60062013c00d006a131c317803f004e45343e4915d18a63a9c49b4027805200b401a82d5099200fc0138a670f924c3427381d1061a062c082819b02ae1b2432384a70131009e59680271b3500b61288029863e00d4014803f005a26bc2ca809a805b00fc6c18936805300d401f831f00522cb44e790f90f92457401681d1137e041498c8b8c805b0c7c4e785950c5e01ac0fa80f1171900a646587c90efa00b4008839103a201ac01f831f05aa118c2ce8029037a025c14d814b0922125c247807503d2084c0278371003213ac6118a211899) (q (ReplayFast.packedGroup 2 0x73a001c0270c9a007400180250c4600042d386850d1600140098054800b001c0028027003a000402a81ff09f9001e00080250c46000c013801d0016193402f8054800700b4323803500a200bc001800500aa0b5402e400380a2001c2e280030616009401a84dd0c46000401686470b4e1a2c3428055001a) (ReplayFast.packedGroup 0 0x2a8027004a000c018864d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41861 : (runProg 6 (evenMask 217) (s41861,get4 s41861 0) p41861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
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
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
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
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h15 h23 h28 h30 h56 h64 h76 h84 h87 h90 h93 h107 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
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
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s41861 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4092,Z7298,(R u1 Z5 1)⟩,⟨Z878,(R (R (R Z5232 u56 56) u93 93) u120 120),Z878,Z878⟩,⟨Z1951,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1951,Z1951⟩,⟨(R u121 Z2950 121),Z6460,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z267,(R (R Z4718 u117 117) u127 127),Z7567,Z267⟩,⟨Z1118,(R (R Z5351 u90 90) u127 127),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),Z6708,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4990 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R Z5457 u112 112),Z1464,Z1464⟩,⟨(R (R Z2475 u44 44) u64 64),Z6008,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3493,Z6867,Z3493,Z3493⟩⟩,⟨⟨Z657,(R (R Z5102 u84 84) u93 93),Z657,Z657⟩,⟨Z1723,(R (R (R (R Z5569 u56 56) u93 93) u112 112) u120 120),Z1723,Z1723⟩,⟨Z2665,Z6228,Z2665,Z2665⟩,⟨Z3713,Z7051,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4256 u90 90),Z7378,(R u65 Z28 65)⟩,⟨(R (R Z942 u3 3) u23 23),(R (R Z5273 u106 106) u117 117),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z1974,(R Z5731 u127 127),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6512,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4921 u90 90),Z7615,(R u7 Z306 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5380 u90 90) u106 106) u124 124),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u107 Z2241 107),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3331,Z6743,Z3331,Z3331⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5029 u112 112),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R (R Z5491 u56 56) u112 112) u120 120),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2563,Z6056,Z2563,Z2563⟩,⟨Z3548,Z6893,Z3548,Z3548⟩⟩,⟨⟨Z704,(R (R Z5132 u84 84) u100 100),Z704,Z704⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R (R Z5586 u93 93) u124 124) u127 127),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2723,Z6292,Z2723,Z2723⟩,⟨Z3776,(R Z7097 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4392 u93 93),Z7454,(R u1 Z44 1)⟩,⟨Z986,(R (R Z5309 u117 117) u127 127),Z986,Z986⟩,⟨(R u71 Z2012 71),(R Z5762 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6560 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4951 u90 90) u127 127),(R Z7743 u28 28),(R u7 Z338 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,Z5906,Z2339,Z2339⟩,⟨Z3380,Z6781,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z583 76),(R Z5049 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1646,(R (R Z5511 u93 93) u106 106),Z1646,Z1646⟩,⟨Z2611,Z6116,Z2611,Z2611⟩,⟨Z3606,Z6931,Z3606,Z3606⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z5172 u84 84) u112 112),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1834,(R Z5628 u117 117),Z1834,Z1834⟩,⟨(R u62 Z2792 62),Z6348,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3839,Z7165,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z141,Z4632,Z7503,Z141⟩,⟨Z1077,(R (R Z5332 u90 90) u93 93),Z1077,Z1077⟩,⟨(R Z2055 u56 56),(R (R (R Z5785 u106 106) u117 117) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3199 126),Z6632,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4971 u93 93),Z7801,(R u71 Z370 71)⟩,⟨Z1375,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1375,Z1375⟩,⟨(R u62 Z2368 62),Z5974,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3441,Z6818,Z3441,Z3441⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u1 Z1675 1),(R (R Z5540 u93 93) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2644,Z6176,Z2644,Z2644⟩,⟨Z3647,(R Z6993 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z830 1),(R Z5195 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,(R (R Z5653 u100 100) u106 106),Z1902,Z1902⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6406,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3877,Z7243,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4120 u127 127),Z7308,(R u1 Z16 1)⟩,⟨Z897,(R Z5240 u112 112),Z897,Z897⟩,⟨Z1956,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1956,Z1956⟩,⟨(R u121 Z2954 121),Z6476,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z271 u5 5),(R (R (R Z4726 u56 56) u120 120) u127 127),Z7583,(R Z271 u5 5)⟩,⟨Z1124,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1124,Z1124⟩,⟨Z2161,(R (R Z5842 u112 112) u127 127),Z2161,Z2161⟩,⟨(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),Z6715,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z459,(R (R Z5001 u100 100) u127 127),Z459,Z459⟩,⟨(R Z1472 u30 30),(R Z5463 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,Z6022,Z2507,Z2507⟩,⟨Z3503,Z6876,Z3503,Z3503⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5110 u84 84) u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1735,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1735,Z1735⟩,⟨Z2674,Z6244,Z2674,Z2674⟩,⟨Z3737,Z7059,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4300 u90 90) u117 117),Z7409,(R u65 Z32 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5289 u56 56) u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1981 7),(R (R Z5736 u112 112) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z6526,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4934 u56 56) u120 120),(R Z7650 u28 28),(R u71 Z320 71)⟩,⟨Z1235,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1235,Z1235⟩,⟨Z2300,(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124),Z2300,Z2300⟩,⟨Z3341,Z6752,Z3341,Z3341⟩⟩,⟨⟨Z531,(R Z5035 u127 127),Z531,Z531⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5496 u56 56) u120 120),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2576,(R Z6064 u28 28),Z2576,Z2576⟩,⟨Z3566,Z6898,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5598 u106 106),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2732,Z6308,Z2732,Z2732⟩,⟨Z3803,Z7123,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4420 u93 93) u127 127),Z7469,(R u65 Z64 65)⟩,⟨Z1023,(R Z5314 u90 90),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R (R Z5769 u106 106) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6576,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4956 u106 106),(R Z7752 u28 28),(R u7 Z342 7)⟩,⟨Z1353,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1353,Z1353⟩,⟨Z2346,Z5926,Z2346,Z2346⟩,⟨Z3386,Z6786,Z3386,Z3386⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5053 u117 117) u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1653,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1653,Z1653⟩,⟨Z2620,(R Z6130 u28 28),Z2620,Z2620⟩,⟨Z3613,Z6941,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1873,(R (R (R Z5635 u56 56) u112 112) u120 120),Z1873,Z1873⟩,⟨(R (R Z2821 u117 117) u120 120),Z6360,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3859,Z7173,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z4646 u127 127),Z7517,(R (R Z163 u3 3) u12 12)⟩,⟨Z1083,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),Z1083,Z1083⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5817 u112 112),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u126 Z3203 126),Z6648,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4976 u56 56) u93 93) u120 120),Z7815,(R u1 Z392 1)⟩,⟨Z1384,(R Z5433 u106 106),Z1384,Z1384⟩,⟨Z2401,Z5984,Z2401,Z2401⟩,⟨Z3447,Z6834,Z3447,Z3447⟩⟩,⟨⟨Z629,(R (R Z5075 u84 84) u90 90),Z629,Z629⟩,⟨(R u65 Z1692 65),(R (R (R Z5547 u93 93) u106 106) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,Z6192,Z2648,Z2648⟩,⟨Z3663,(R Z6999 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5204 u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u117 117),(R (R (R Z5660 u56 56) u100 100) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2938 57),Z6416,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3881,(R Z7255 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4172 u84 84),Z7346,(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z5246 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1961,(R (R Z5710 u106 106) u112 112),Z1961,Z1961⟩,⟨(R u121 Z2958 121),Z6492,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z291,(R Z4908 u84 84),(R Z7591 u28 28),Z291⟩,⟨Z1128,(R (R Z5369 u90 90) u117 117),Z1128,Z1128⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R (R Z5848 u112 112) u117 117) u124 124),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3320,(R Z6721 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z477 76),(R Z5010 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1553,(R (R (R Z5470 u56 56) u106 106) u120 120),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6030,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z6885,Z3519,Z3519⟩⟩,⟨⟨Z683,(R (R Z5117 u84 84) u106 106),Z683,Z683⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5578 u56 56) u93 93) u120 120),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2681,Z6260,Z2681,Z2681⟩,⟨Z3753,Z7070,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4328,Z7427,(R u1 Z36 1)⟩,⟨Z971,(R (R Z5300 u56 56) u120 120),Z971,Z971⟩,⟨(R u7 Z1990 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),(R Z6536 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4939 u90 90),Z7705,(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5399 u90 90) u112 112) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2308,Z5874,Z2308,Z2308⟩,⟨Z3355,Z6759,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5039 u56 56) u112 112) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1614,(R (R Z5500 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2584,Z6080,Z2584,Z2584⟩,⟨Z3572,Z6912,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,(R (R Z5610 u106 106) u112 112),Z1819,Z1819⟩,⟨Z2741,Z6320,Z2741,Z2741⟩,⟨Z3820,(R Z7132 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4510 u100 100) u127 127),Z7481,(R u65 Z68 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5323 u90 90) u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2024,(R (R (R Z5773 u106 106) u112 112) u127 127),Z2024,Z2024⟩,⟨(R u62 Z3181 62),Z6596,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4961,(R Z7761 u28 28),(R u71 Z362 71)⟩,⟨Z1360,(R Z5418 u93 93),Z1360,Z1360⟩,⟨(R u62 Z2354 62),Z5947,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,Z6794,Z3415,Z3415⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5058 u84 84),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1657,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1657,Z1657⟩,⟨Z2629,Z6144,Z2629,Z2629⟩,⟨Z3618,Z6957,Z3618,Z3618⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5183 u84 84) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1879,(R (R Z5644 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2839,Z6372,Z2839,Z2839⟩,⟨Z3863,Z7200,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4666 u112 112) u124 124),(R Z7529 u28 28),(R u76 Z178 76)⟩,⟨(R Z1098 u30 30),(R (R Z5342 u90 90) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R (R Z5825 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z6666,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4981 u106 106),Z7848,(R u1 Z404 1)⟩,⟨Z1391,(R Z5439 u117 117),Z1391,Z1391⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z5990 u28 28),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3458,(R Z6843 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z647,(R (R (R Z5086 u84 84) u90 90) u124 124),Z647,Z647⟩,⟨(R u65 Z1700 65),(R (R Z5559 u93 93) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z6202,Z2655,Z2655⟩,⟨Z3689,Z7017,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z854 65),(R Z5210 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1926,(R (R Z5666 u100 100) u106 106),Z1926,Z1926⟩,⟨(R u57 Z2942 57),Z6428,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3886,Z7273,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4192 u90 90),(R Z7360 u28 28),(R u65 Z24 65)⟩,⟨Z919,Z5262,Z919,Z919⟩,⟨Z1969,(R (R Z5715 u106 106) u124 124),Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z6502,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z295,(R (R Z4917 u84 84) u117 117),(R Z7596 u28 28),Z295⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R Z5374 u90 90) u106 106),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R (R Z5852 u112 112) u124 124) u127 127),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3324,Z6736,Z3324,Z3324⟩⟩,⟨⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R Z5015 u106 106),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1566,(R (R Z5485 u56 56) u120 120),Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z6040,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,Z6889,Z3528,Z3528⟩⟩,⟨⟨Z700,(R (R Z5123 u84 84) u117 117),Z700,Z700⟩,⟨(R Z1763 u106 106),(R (R (R Z5582 u93 93) u117 117) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6272,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3759,Z7080,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4356 u117 117),(R Z7444 u28 28),(R u1 Z40 1)⟩,⟨Z977,(R Z5305 u124 124),Z977,Z977⟩,⟨(R u7 Z1996 7),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z6548 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z334,(R Z4946 u90 90),Z7725,Z334⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5404 u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2318,Z5890,Z2318,Z2318⟩,⟨Z3373,Z6774,Z3373,Z3373⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5045 u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1637,(R (R Z5505 u117 117) u127 127),Z1637,Z1637⟩,⟨Z2602,Z6100,Z2602,Z2602⟩,⟨Z3589,(R Z6922 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z758,(R Z5167 u84 84),Z758,Z758⟩,⟨Z1825,(R (R (R Z5614 u56 56) u106 106) u120 120),Z1825,Z1825⟩,⟨(R u62 Z2780 62),Z6332,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,Z7153,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4576 u106 106) u117 117),(R Z7491 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5327 u90 90) u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2048,(R (R (R Z5780 u56 56) u106 106) u120 120),Z2048,Z2048⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6610,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4965 u127 127),Z7771,(R u71 Z366 71)⟩,⟨Z1368,(R (R Z5424 u93 93) u112 112),Z1368,Z1368⟩,⟨(R u62 Z2362 62),Z5960,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,(R Z6808 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z605,(R Z5065 u84 84),Z605,Z605⟩,⟨(R u1 Z1666 1),(R Z5536 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z6162,Z2635,Z2635⟩,⟨Z3633,Z6980,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1894 u5 5),(R (R Z5649 u117 117) u127 127),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R Z2850 u23 23) u56 56),Z6392,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3873,Z7213,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4696 u117 117),Z7549,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R Z5347 u90 90),Z1106,Z1106⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3228,Z6682,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z421 65),Z4986,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z5451 u56 56) u100 100) u120 120),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u107 Z2440 107),Z5998,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3472,Z6858,Z3472,Z3472⟩⟩,⟨⟨Z652,(R Z5096 u84 84),Z652,Z652⟩,⟨Z1706,(R (R Z5565 u93 93) u127 127),Z1706,Z1706⟩,⟨Z2659,Z6212,Z2659,Z2659⟩,⟨Z3703,Z7030,Z3703,Z3703⟩⟩,⟨⟨Z868,(R Z5222 u93 93),Z868,Z868⟩,⟨Z1931,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z6444,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4064,Z7290,Z4064,Z4064⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4094 u112 112),Z7300,(R u1 Z6 1)⟩,⟨Z879,(R (R Z5234 u93 93) u127 127),Z879,Z879⟩,⟨Z1952,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1952,Z1952⟩,⟨(R u121 Z2951 121),Z6464,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z268 u5 5),(R (R Z4720 u117 117) u127 127),(R Z7568 u28 28),(R Z268 u5 5)⟩,⟨Z1119,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1119,Z1119⟩,⟨Z2141,(R (R Z5839 u112 112) u117 117),Z2141,Z2141⟩,⟨(R Z3233 u64 64),Z6710,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4995 u100 100) u112 112),Z436,Z436⟩,⟨(R Z1469 u30 30),Z5459,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6010,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3498,Z6869,Z3498,Z3498⟩⟩,⟨⟨Z661,(R (R (R Z5105 u84 84) u93 93) u106 106),Z661,Z661⟩,⟨Z1724,(R (R (R Z5570 u93 93) u112 112) u124 124),Z1724,Z1724⟩,⟨Z2666,Z6232,Z2666,Z2666⟩,⟨Z3715,Z7055,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4272 u90 90),Z7399,(R u65 Z29 65)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R (R Z5274 u56 56) u106 106) u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1975,(R Z5732 u112 112),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6514,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23),Z4926,Z7616,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z5381 u90 90) u106 106) u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2295,(R (R Z5862 u124 124) u127 127),Z2295,Z2295⟩,⟨Z3333,Z6746,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z525 76),Z5031,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1585,(R (R Z5492 u112 112) u124 124),Z1585,Z1585⟩,⟨Z2566,Z6058,Z2566,Z2566⟩,⟨Z3550,Z6894,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1788 u3 3),(R (R Z5591 u100 100) u112 112),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2726,Z6296,Z2726,Z2726⟩,⟨Z3780,Z7100,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4408 u93 93) u117 117),Z7461,(R u1 Z45 1)⟩,⟨Z989,(R (R (R Z5310 u56 56) u120 120) u124 124),Z989,Z989⟩,⟨(R u71 Z2013 71),(R (R (R Z5765 u56 56) u106 106) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6562 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4952 u93 93),(R Z7746 u28 28),(R u7 Z339 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5410 u90 90) u124 124),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2342,Z5910,Z2342,Z2342⟩,⟨Z3382,Z6782,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z584 76),(R Z5050 u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1649,(R Z5513 u93 93),Z1649,Z1649⟩,⟨Z2612,Z6120,Z2612,Z2612⟩,⟨Z3609,Z6934,Z3609,Z3609⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R (R Z5174 u84 84) u112 112) u117 117),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1837,(R (R Z5629 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u126 Z2815 126),Z6352,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3840,Z7166,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z157,(R Z4636 u117 117),Z7510,Z157⟩,⟨Z1079,(R (R (R Z5333 u90 90) u93 93) u112 112),Z1079,Z1079⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u126 Z3200 126),Z6636,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z386,(R (R Z4972 u93 93) u112 112),Z7802,Z386⟩,⟨Z1376,(R (R Z5429 u93 93) u124 124),Z1376,Z1376⟩,⟨(R u126 Z2382 126),Z5976,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,Z6820,Z3443,Z3443⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5071 u84 84) u124 124),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u1 Z1677 1),(R (R Z5541 u93 93) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2645,Z6180,Z2645,Z2645⟩,⟨Z3649,(R Z6994 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5196 u90 90) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z5655 u100 100),Z1919,Z1919⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6408,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3878,(R Z7249 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4146 u84 84),(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨Z909,Z5241,Z909,Z909⟩,⟨Z1957,(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z6484,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z287,(R Z4904 u84 84),(R Z7588 u28 28),Z287⟩,⟨Z1125,(R (R Z5363 u90 90) u106 106),Z1125,Z1125⟩,⟨(R Z2162 u44 44),(R (R (R Z5844 u56 56) u112 112) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3317,Z6716,Z3317,Z3317⟩⟩,⟨⟨Z460,(R Z5002 u106 106),Z460,Z460⟩,⟨(R u126 Z1541 126),(R (R Z5466 u106 106) u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),Z6024,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z6877,Z3505,Z3505⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1736,(R (R Z5575 u93 93) u124 124),Z1736,Z1736⟩,⟨Z2675,Z6248,Z2675,Z2675⟩,⟨Z3741,Z7062,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R Z5292 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z5737 u112 112) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),Z6528,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4936 u127 127),Z7668,(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R (R Z5396 u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2302,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2302,Z2302⟩,⟨Z3351,(R Z6754 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z535 107),(R Z5036 u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5497 u124 124),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2579,Z6068,Z2579,Z2579⟩,⟨Z3568,Z6899,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5149 u84 84) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1805 107),(R Z5601 u112 112),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2735,(R Z6310 u28 28),Z2735,Z2735⟩,⟨Z3805,(R Z7128 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4502 u56 56) u100 100) u120 120),Z7472,(R u65 Z65 65)⟩,⟨Z1032,(R (R Z5315 u90 90) u100 100),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R (R (R Z5770 u106 106) u112 112) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6580,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4958,(R Z7754 u28 28),(R u7 Z343 7)⟩,⟨Z1355,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),Z1355,Z1355⟩,⟨Z2347,Z5930,Z2347,Z2347⟩,⟨Z3388,Z6787,Z3388,Z3388⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R (R Z5054 u56 56) u120 120) u124 124),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1654,(R (R Z5519 u93 93) u124 124),Z1654,Z1654⟩,⟨Z2623,(R Z6132 u28 28),Z2623,Z2623⟩,⟨Z3614,Z6944,Z3614,Z3614⟩⟩,⟨⟨Z787,(R (R (R Z5180 u56 56) u84 84) u120 120),Z787,Z787⟩,⟨Z1874,(R (R Z5637 u112 112) u127 127),Z1874,Z1874⟩,⟨Z2825,(R Z6362 u28 28),Z2825,Z2825⟩,⟨Z3860,Z7183,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4648 u127 127),Z7520,(R Z164 u3 3)⟩,⟨Z1088,(R (R (R Z5338 u90 90) u93 93) u124 124),Z1088,Z1088⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z5820 u56 56) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u126 Z3204 126),Z6652,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4977 u93 93) u124 124),Z7825,(R u1 Z396 1)⟩,⟨Z1388,Z5435,Z1388,Z1388⟩,⟨Z2404,Z5986,Z2404,Z2404⟩,⟨Z3452,(R Z6840 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z632,(R (R (R Z5078 u84 84) u90 90) u106 106),Z632,Z632⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,(R Z6194 u28 28),Z2649,Z2649⟩,⟨Z3666,Z7009,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u117 117),(R (R Z5662 u100 100) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),Z6420,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3882,Z7265,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4176 u84 84) u117 117),(R Z7353 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5255 u56 56) u100 100) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1963,(R Z5711 u106 106),Z1963,Z1963⟩,⟨(R u121 Z2959 121),(R Z6494 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z292,(R (R Z4911 u84 84) u106 106),(R Z7592 u28 28),Z292⟩,⟨Z1182,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R (R Z5849 u112 112) u117 117) u127 127),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3321,Z6723,Z3321,Z3321⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5011 u127 127),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1554,(R (R Z5472 u106 106) u127 127),Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z6031,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,Z6886,Z3521,Z3521⟩⟩,⟨⟨Z684,(R Z5119 u84 84),Z684,Z684⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5579 u93 93) u124 124),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2682,Z6264,Z2682,Z2682⟩,⟨Z3754,Z7073,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4332 u106 106),(R Z7434 u28 28),(R u1 Z37 1)⟩,⟨Z973,(R Z5301 u124 124),Z973,Z973⟩,⟨(R u7 Z1992 7),(R Z5746 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),(R Z6538 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4942 u90 90) u106 106),Z7707,(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z5878,Z2310,Z2310⟩,⟨Z3357,Z6762,Z3357,Z3357⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5040 u112 112) u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5502 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2589,Z6084,Z2589,Z2589⟩,⟨Z3574,Z6915,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R Z5611 u106 106),Z1821,Z1821⟩,⟨Z2744,Z6322,Z2744,Z2744⟩,⟨Z3821,(R Z7135 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4516 u106 106),Z7482,(R u65 Z69 65)⟩,⟨(R (R Z1047 u5 5) u23 23),(R (R (R Z5324 u56 56) u90 90) u120 120),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2030,(R (R (R Z5776 u56 56) u106 106) u120 120),Z2030,Z2030⟩,⟨(R u62 Z3182 62),Z6600,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4962 u117 117),(R Z7766 u28 28),(R u71 Z363 71)⟩,⟨Z1361,(R Z5420 u93 93),Z1361,Z1361⟩,⟨(R u62 Z2356 62),Z5950,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3417,(R Z6796 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5059 u84 84) u93 93),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1658,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),Z1658,Z1658⟩,⟨Z2630,Z6148,Z2630,Z2630⟩,⟨Z3619,(R Z6961 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z798,(R (R (R Z5184 u56 56) u84 84) u120 120),Z798,Z798⟩,⟨Z1885,(R Z5645 u124 124),Z1885,Z1885⟩,⟨Z2842,Z6376,Z2842,Z2842⟩,⟨Z3864,Z7203,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4670 u112 112) u127 127),Z7532,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1102 u30 30),(R Z5344 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2091 57),(R Z5828 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3208 126),Z6668,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4983,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1392,(R (R Z5440 u56 56) u120 120),Z1392,Z1392⟩,⟨(R Z2425 u15 15),(R Z5991 u28 28),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3469,(R Z6846 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1701 65),(R Z5561 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z6204,Z2656,Z2656⟩,⟨Z3690,Z7020,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z856 65),Z5216,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1927,(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),Z1927,Z1927⟩,⟨(R u57 Z2943 57),Z6432,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4052 u84 84),Z7276,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4196,Z7370,(R u65 Z25 65)⟩,⟨Z926,(R Z5264 u117 117),Z926,Z926⟩,⟨Z1971,(R (R Z5716 u106 106) u127 127),Z1971,Z1971⟩,⟨(R u121 Z2963 121),Z6504,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z296,(R (R (R Z4918 u56 56) u84 84) u120 120),Z7605,Z296⟩,⟨(R (R Z1206 u23 23) u56 56),(R (R (R Z5375 u90 90) u106 106) u112 112),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u107 Z2226 107),(R (R Z5854 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3325,(R Z6738 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R (R Z5018 u56 56) u106 106) u120 120),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5487 u127 127),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R Z2556 u117 117),Z6044,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3531,Z6890,Z3531,Z3531⟩⟩,⟨⟨Z701,(R (R (R Z5124 u56 56) u84 84) u120 120),Z701,Z701⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z6276,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩,⟨Z3760,Z7088,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4360 u56 56) u120 120),(R Z7446 u28 28),(R u1 Z41 1)⟩,⟨Z980,(R Z5306 u127 127),Z980,Z980⟩,⟨(R u7 Z1997 7),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6550 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4948 u90 90) u117 117),(R Z7733 u28 28),(R u7 Z335 7)⟩,⟨Z1296,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1296,Z1296⟩,⟨Z2320,Z5894,Z2320,Z2320⟩,⟨Z3375,Z6777,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z580 76),(R Z5046 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1638,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1638,Z1638⟩,⟨Z2607,Z6104,Z2607,Z2607⟩,⟨Z3591,Z6923,Z3591,Z3591⟩⟩,⟨⟨Z772,(R (R Z5168 u84 84) u117 117),Z772,Z772⟩,⟨Z1828,(R (R Z5615 u106 106) u124 124),Z1828,Z1828⟩,⟨(R u62 Z2781 62),Z6340,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,Z7156,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4578 u56 56) u106 106) u120 120),Z7494,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2052,(R (R Z5781 u106 106) u124 124),Z2052,Z2052⟩,⟨(R u126 Z3195 126),Z6620,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4966 u93 93),Z7777,(R u71 Z367 71)⟩,⟨Z1369,(R Z5425 u93 93),Z1369,Z1369⟩,⟨(R u62 Z2364 62),Z5964,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,Z6810,Z3427,Z3427⟩⟩,⟨⟨Z606,(R (R Z5066 u84 84) u112 112),Z606,Z606⟩,⟨(R u1 Z1668 1),(R Z5537 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2640,Z6164,Z2640,Z2640⟩,⟨Z3642,(R Z6982 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1895 u5 5),(R (R (R Z5650 u56 56) u120 120) u124 124),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R Z2851 u23 23),Z6394,(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z3874,(R Z7217 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4706 u127 127),Z7550,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z5348 u90 90) u117 117),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5833 u117 117) u124 124),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3229,Z6688,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z422 65),(R Z4987 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1458,(R (R Z5453 u100 100) u127 127),Z1458,Z1458⟩,⟨(R (R Z2451 u112 112) u127 127),Z6000,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3475,Z6861,Z3475,Z3475⟩⟩,⟨⟨Z653,(R (R Z5098 u84 84) u117 117),Z653,Z653⟩,⟨Z1712,(R (R Z5566 u93 93) u112 112),Z1712,Z1712⟩,⟨Z2660,Z6216,Z2660,Z2660⟩,⟨Z3707,Z7034,Z3707,Z3707⟩⟩,⟨⟨Z873,(R Z5224 u93 93),Z873,Z873⟩,⟨Z1937,(R (R Z5686 u100 100) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z6448,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4072,Z7294,Z4072,Z4072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4112 u56 56) u120 120),Z7301,(R u1 Z7 1)⟩,⟨Z882,(R Z5237 u106 106),Z882,Z882⟩,⟨Z1954,(R (R Z5701 u100 100) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2952 121),Z6468,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z4722 u56 56) u120 120) u124 124),(R Z7578 u28 28),(R Z269 u5 5)⟩,⟨Z1121,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1121,Z1121⟩,⟨(R Z2157 u44 44),(R (R (R Z5840 u56 56) u112 112) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3234 u64 64),Z6712,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z440,(R (R (R Z4999 u56 56) u100 100) u120 120),Z440,Z440⟩,⟨(R Z1470 u30 30),(R Z5460 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6012,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3500,Z6872,Z3500,Z3500⟩⟩,⟨⟨Z663,(R (R Z5107 u84 84) u93 93),Z663,Z663⟩,⟨Z1726,(R (R (R Z5571 u93 93) u112 112) u127 127),Z1726,Z1726⟩,⟨Z2668,Z6236,Z2668,Z2668⟩,⟨Z3733,Z7056,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4276 u90 90) u106 106),Z7404,(R u65 Z30 65)⟩,⟨Z958,Z5287,Z958,Z958⟩,⟨Z1976,(R (R Z5734 u112 112) u117 117),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6516,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4929,Z7625,(R u71 Z318 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5390 u90 90) u112 112),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2297,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2297,Z2297⟩,⟨Z3337,Z6749,Z3337,Z3337⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5032 u117 117),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5493 u112 112) u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2572,Z6060,Z2572,Z2572⟩,⟨Z3563,Z6895,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5138 u84 84) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1789 u3 3) u43 43),(R (R Z5594 u100 100) u117 117),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2729,Z6300,Z2729,Z2729⟩,⟨Z3782,Z7102,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4412 u56 56) u93 93) u120 120),Z7463,(R u65 Z62 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2016 71),(R (R Z5766 u106 106) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3124,(R Z6568 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z340 7),Z4953,(R Z7749 u28 28),(R u7 Z340 7)⟩,⟨Z1341,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1341,Z1341⟩,⟨Z2344,(R Z5914 u28 28),Z2344,Z2344⟩,⟨Z3384,(R Z6783 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1650,(R (R Z5514 u93 93) u112 112),Z1650,Z1650⟩,⟨Z2613,Z6124,Z2613,Z2613⟩,⟨Z3610,Z6937,Z3610,Z3610⟩⟩,⟨⟨(R Z782 u15 15),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R Z1839 u44 44),(R Z5631 u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u126 Z2816 126),Z6356,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,Z7170,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4638 u56 56) u120 120),(R Z7512 u28 28),Z160⟩,⟨Z1080,(R (R Z5334 u90 90) u93 93),Z1080,Z1080⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R (R (R Z5787 u56 56) u106 106) u120 120) u127 127),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u126 Z3201 126),Z6644,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,(R Z4974 u93 93),Z7803,Z387⟩,⟨Z1378,(R (R Z5430 u93 93) u127 127),Z1378,Z1378⟩,⟨(R u126 Z2384 126),Z5978,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,(R Z6829 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R Z5072 u84 84) u127 127),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u1 Z1678 1),(R (R (R Z5544 u93 93) u106 106) u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2646,Z6184,Z2646,Z2646⟩,⟨Z3651,(R Z6995 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),(R Z5197 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),(R (R Z5656 u100 100) u112 112),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6410 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3879,(R Z7250 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4150 u84 84) u106 106),Z7325,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5243 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1959,(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),Z1959,Z1959⟩,⟨(R u121 Z2956 121),Z6486,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z288,(R (R Z4905 u84 84) u90 90),(R Z7589 u28 28),Z288⟩,⟨Z1126,(R (R Z5366 u90 90) u112 112),Z1126,Z1126⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z5845 u112 112) u124 124),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3318,Z6719,Z3318,Z3318⟩⟩,⟨⟨(R Z462 u12 12),(R Z5005 u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1542 126),(R Z5467 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),Z6028,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,Z6881,Z3512,Z3512⟩⟩,⟨⟨Z679,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z679,Z679⟩,⟨Z1744,(R (R Z5576 u93 93) u127 127),Z1744,Z1744⟩,⟨Z2676,Z6252,Z2676,Z2676⟩,⟨Z3750,Z7063,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4316 u93 93),Z7416,(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5295 u56 56) u112 112) u120 120),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1986 7),(R Z5739 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z6532,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4937 u90 90),(R Z7692 u28 28),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R (R Z5397 u90 90) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2304,(R (R (R Z5871 u117 117) u124 124) u127 127),Z2304,Z2304⟩,⟨Z3352,Z6756,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z573 76),(R Z5037 u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5498 u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2581,Z6072,Z2581,Z2581⟩,⟨Z3569,Z6900,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1808 107),(R (R Z5605 u56 56) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2738,(R Z6312 u28 28),Z2738,Z2738⟩,⟨Z3806,(R Z7129 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4504 u56 56) u100 100) u120 120),Z7473,(R u65 Z66 65)⟩,⟨Z1041,(R (R Z5320 u90 90) u112 112),Z1041,Z1041⟩,⟨(R u71 Z2022 71),(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6584,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4959 u112 112),(R Z7757 u28 28),(R u7 Z344 7)⟩,⟨Z1358,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1358,Z1358⟩,⟨Z2348,Z5934,Z2348,Z2348⟩,⟨Z3390,Z6788,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1655,(R (R Z5520 u93 93) u127 127),Z1655,Z1655⟩,⟨Z2625,Z6136,Z2625,Z2625⟩,⟨Z3615,Z6947,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5181 u84 84) u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1876,(R (R Z5640 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2836,(R Z6364 u28 28),Z2836,Z2836⟩,⟨Z3861,Z7195,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R (R Z4662 u56 56) u112 112) u120 120),(R Z7524 u28 28),(R (R Z165 u3 3) u12 12)⟩,⟨Z1089,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1089,Z1089⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5821 u112 112) u124 124),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u126 Z3205 126),Z6656,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4978 u93 93) u127 127),Z7830,(R u1 Z398 1)⟩,⟨Z1389,(R Z5436 u112 112),Z1389,Z1389⟩,⟨Z2409,Z5988,Z2409,Z2409⟩,⟨Z3454,(R Z6841 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z638,(R (R (R Z5081 u84 84) u90 90) u112 112),Z638,Z638⟩,⟨(R u65 Z1695 65),(R (R (R Z5549 u93 93) u106 106) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R Z6196 u28 28),Z2651,Z2651⟩,⟨Z3668,Z7011,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5206 u90 90) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R (R Z5664 u100 100) u106 106),Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z6422,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3883,Z7267,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7355 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5256 u100 100) u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1965,(R (R Z5713 u106 106) u117 117),Z1965,Z1965⟩,⟨(R u121 Z2960 121),(R Z6496 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z293,(R (R Z4914 u84 84) u112 112),(R Z7594 u28 28),Z293⟩,⟨Z1193,(R (R Z5371 u90 90) u124 124),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3322,Z6726,Z3322,Z3322⟩⟩,⟨⟨Z493,(R Z5013 u106 106),Z493,Z493⟩,⟨Z1557,Z5483,Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z6032,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z6887,Z3522,Z3522⟩⟩,⟨⟨Z689,(R (R Z5120 u84 84) u112 112),Z689,Z689⟩,⟨(R Z1761 u100 100),(R (R Z5580 u93 93) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2686,Z6266,Z2686,Z2686⟩,⟨Z3756,Z7075,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4340,Z7437,(R u1 Z38 1)⟩,⟨Z974,(R Z5302 u127 127),Z974,Z974⟩,⟨(R u7 Z1993 7),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z6542 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4944 u90 90),Z7713,(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z5882,Z2313,Z2313⟩,⟨Z3359,Z6764,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5041 u112 112) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5503 u56 56) u117 117) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2590,Z6092,Z2590,Z2590⟩,⟨Z3575,Z6919,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5156 u84 84) u106 106) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z5612 u106 106),Z1822,Z1822⟩,⟨Z2772,Z6324,Z2772,Z2772⟩,⟨Z3823,Z7145,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4524,Z7486,(R u65 Z70 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z5325 u90 90) u124 124),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2035,(R (R Z5777 u106 106) u124 124),Z2035,Z2035⟩,⟨(R u62 Z3188 62),Z6602,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4963 u56 56) u120 120),(R Z7768 u28 28),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R (R Z5421 u93 93) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2358 62),Z5954,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,Z6801,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z593 76),(R Z5060 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1659,(R (R Z5532 u93 93) u106 106),Z1659,Z1659⟩,⟨Z2631,Z6152,Z2631,Z2631⟩,⟨Z3620,Z6966,Z3620,Z3620⟩⟩,⟨⟨(R Z808 u112 112),(R (R Z5186 u84 84) u127 127),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1888,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1888,Z1888⟩,⟨(R (R Z2848 u23 23) u56 56),Z6380,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3866,Z7208,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4680 u117 117),Z7539,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5345 u90 90) u112 112),Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R (R Z5829 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3209 126),Z6672,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4984 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5441 u124 124),Z1393,Z1393⟩,⟨(R (R Z2427 u15 15) u43 43),(R Z5992 u28 28),(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3470,Z6851,Z3470,Z3470⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5088 u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1703 65),(R (R Z5562 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z6206,Z2657,Z2657⟩,⟨Z3691,Z7021,Z3691,Z3691⟩⟩,⟨⟨Z864,(R Z5218 u117 117),Z864,Z864⟩,⟨Z1928,(R Z5681 u100 100),Z1928,Z1928⟩,⟨(R u57 Z2944 57),Z6440,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4056,Z7278,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4240 u117 117),Z7372,(R u65 Z26 65)⟩,⟨(R (R Z938 u3 3) u23 23),(R (R Z5265 u56 56) u120 120),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z1972,(R Z5725 u112 112),Z1972,Z1972⟩,⟨(R u121 Z2964 121),Z6506,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z297,(R (R Z4919 u84 84) u124 124),Z7607,Z297⟩,⟨(R (R Z1207 u23 23) u56 56),(R (R Z5376 u90 90) u106 106),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u107 Z2232 107),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3326,Z6740,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z5019 u106 106) u124 124),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5488 u112 112),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2560,Z6048,Z2560,Z2560⟩,⟨Z3545,(R Z6891 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z702,(R (R Z5127 u84 84) u100 100),Z702,Z702⟩,⟨Z1765,(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),Z1765,Z1765⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z6284,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩,⟨Z3762,Z7090,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4380 u93 93),(R Z7448 u28 28),(R u1 Z42 1)⟩,⟨Z982,(R (R (R Z5307 u56 56) u117 117) u120 120),Z982,Z982⟩,⟨(R u71 Z2007 71),(R (R Z5752 u124 124) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6552 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z7739 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5406 u90 90) u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,Z5898,Z2332,Z2332⟩,⟨Z3376,Z6779,Z3376,Z3376⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5047 u117 117),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1640,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1640,Z1640⟩,⟨Z2608,Z6108,Z2608,Z2608⟩,⟨Z3593,Z6925,Z3593,Z3593⟩⟩,⟨⟨Z774,(R (R (R Z5169 u56 56) u84 84) u120 120),Z774,Z774⟩,⟨Z1830,(R (R Z5616 u106 106) u127 127),Z1830,Z1830⟩,⟨(R u62 Z2789 62),Z6342,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,Z7157,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4580 u56 56) u106 106) u120 120),Z7496,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5329 u90 90) u93 93),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2053 u56 56),(R (R (R (R Z5783 u56 56) u106 106) u117 117) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3197 126),Z6622,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4968 u93 93),Z7780,(R u71 Z368 71)⟩,⟨Z1372,(R Z5426 u93 93),Z1372,Z1372⟩,⟨(R u62 Z2365 62),Z5968,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,Z6811,Z3428,Z3428⟩⟩,⟨⟨Z609,(R Z5068 u84 84),Z609,Z609⟩,⟨(R u1 Z1672 1),(R (R Z5538 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,Z6168,Z2642,Z2642⟩,⟨Z3644,Z6990,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u5 5),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6400,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3875,Z7220,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4712 u56 56) u117 117) u120 120),Z7555,Z247⟩,⟨Z1114,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5834 u117 117) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3230,Z6702,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4988 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R Z5454 u106 106),Z1459,Z1459⟩,⟨Z2458,Z6002,Z2458,Z2458⟩,⟨Z3489,Z6864,Z3489,Z3489⟩⟩,⟨⟨Z654,(R (R (R Z5099 u56 56) u84 84) u120 120),Z654,Z654⟩,⟨Z1713,(R (R Z5567 u93 93) u112 112),Z1713,Z1713⟩,⟨Z2661,Z6224,Z2661,Z2661⟩,⟨Z3708,Z7037,Z3708,Z3708⟩⟩,⟨⟨Z875,(R Z5227 u93 93),Z875,Z875⟩,⟨Z1940,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z1940,Z1940⟩,⟨(R u57 Z2948 57),Z6452,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4082 u106 106),Z7295,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4114 u124 124),Z7306,(R u1 Z15 1)⟩,⟨Z887,Z5239,Z887,Z887⟩,⟨Z1955,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z1955,Z1955⟩,⟨(R u121 Z2953 121),Z6472,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z4724 u56 56) u120 120) u124 124),Z7581,(R Z270 u5 5)⟩,⟨Z1123,(R (R (R Z5361 u90 90) u100 100) u124 124),Z1123,Z1123⟩,⟨(R Z2159 u44 44),(R (R Z5841 u112 112) u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3235 u64 64),Z6713,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z450,(R (R Z5000 u100 100) u124 124),Z450,Z450⟩,⟨(R Z1471 u30 30),(R (R Z5461 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6020,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3501,Z6875,Z3501,Z3501⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5108 u84 84) u93 93) u112 112),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1729,(R (R Z5573 u93 93) u117 117),Z1729,Z1729⟩,⟨Z2670,Z6240,Z2670,Z2670⟩,⟨Z3735,(R Z7058 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4284 u90 90),Z7406,(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5288 u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1977,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6524,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4931,Z7641,(R u71 Z319 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5393 u90 90) u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2299,(R (R (R Z5866 u56 56) u120 120) u124 124),Z2299,Z2299⟩,⟨Z3339,Z6751,Z3339,Z3339⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5033 u56 56) u120 120),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5495 u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2573,(R Z6062 u28 28),Z2573,Z2573⟩,⟨Z3564,Z6896,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5141 u84 84) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1790 u3 3) u43 43),(R (R (R Z5595 u56 56) u100 100) u120 120),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2731,Z6304,Z2731,Z2731⟩,⟨Z3789,Z7106,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4418 u93 93) u127 127),Z7466,(R u65 Z63 65)⟩,⟨(R Z996 u28 28),(R (R Z5313 u90 90) u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2018 71),(R (R Z5768 u106 106) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6572,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4955,(R Z7751 u28 28),(R u7 Z341 7)⟩,⟨Z1352,(R (R (R Z5413 u90 90) u117 117) u124 124),Z1352,Z1352⟩,⟨Z2345,Z5918,Z2345,Z2345⟩,⟨Z3385,Z6785,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5052 u117 117) u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1652,(R (R Z5517 u93 93) u117 117),Z1652,Z1652⟩,⟨Z2619,Z6128,Z2619,Z2619⟩,⟨Z3611,Z6939,Z3611,Z3611⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R (R Z5176 u84 84) u112 112) u124 124),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1871,(R Z5632 u112 112),Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z6358,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3858,Z7172,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4640 u56 56) u120 120),Z7515,(R (R Z162 u3 3) u12 12)⟩,⟨Z1082,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1082,Z1082⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R Z5788 u106 106) u124 124) u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3202 126),Z6646,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4975 u93 93) u117 117),Z7810,(R u1 Z389 1)⟩,⟨Z1381,Z5432,Z1381,Z1381⟩,⟨(R u126 Z2394 126),Z5980,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,Z6831,Z3446,Z3446⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5073 u84 84) u90 90),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u65 Z1689 65),(R (R Z5545 u93 93) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z6188,Z2647,Z2647⟩,⟨Z3656,(R Z6996 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5201 u90 90) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),(R Z5657 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6412 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3880,(R Z7252 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4162 u84 84) u112 112),Z7332,(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5244 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1960,(R Z5709 u106 106),Z1960,Z1960⟩,⟨(R u121 Z2957 121),Z6488,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,(R (R Z4907 u84 84) u93 93),(R Z7590 u28 28),Z289⟩,⟨Z1127,(R Z5367 u90 90),Z1127,Z1127⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R (R (R Z5847 u56 56) u112 112) u117 117) u120 120),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3319,Z6720,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5009 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1546 126),(R (R Z5469 u106 106) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),Z6029,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z6884,Z3517,Z3517⟩⟩,⟨⟨Z680,(R (R (R Z5114 u84 84) u93 93) u127 127),Z680,Z680⟩,⟨Z1757,(R (R Z5577 u93 93) u117 117),Z1757,Z1757⟩,⟨Z2680,(R Z6256 u28 28),Z2680,Z2680⟩,⟨Z3752,Z7067,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z35,Z4320,Z7418,Z35⟩,⟨(R Z969 u87 87),(R Z5299 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1987 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),(R Z6534 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4938 u90 90) u93 93),(R Z7695 u28 28),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),(R (R Z5398 u90 90) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2306,(R (R (R (R Z5872 u56 56) u120 120) u124 124) u127 127),Z2306,Z2306⟩,⟨Z3353,Z6757,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5038 u112 112) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1606,(R Z5499 u117 117),Z1606,Z1606⟩,⟨Z2582,Z6076,Z2582,Z2582⟩,⟨Z3570,Z6901,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5151 u84 84) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u100 100),(R Z5606 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2740,Z6316,Z2740,Z2740⟩,⟨Z3809,(R Z7130 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4506 u100 100) u124 124),Z7474,(R u65 Z67 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5321 u90 90),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u71 Z2023 71),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6592,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4960,(R Z7760 u28 28),(R u71 Z361 71)⟩,⟨Z1359,(R (R (R Z5417 u90 90) u124 124) u127 127),Z1359,Z1359⟩,⟨(R u62 Z2351 62),Z5942,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,Z6791,Z3413,Z3413⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5056 u124 124) u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1656,(R (R Z5524 u93 93) u100 100),Z1656,Z1656⟩,⟨Z2626,Z6140,Z2626,Z2626⟩,⟨Z3616,Z6954,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5182 u84 84) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1877,(R Z5641 u124 124),Z1877,Z1877⟩,⟨Z2837,Z6368,Z2837,Z2837⟩,⟨Z3862,Z7197,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R (R (R Z4664 u56 56) u112 112) u120 120),(R Z7526 u28 28),(R (R Z166 u3 3) u12 12)⟩,⟨Z1095,(R Z5341 u90 90),Z1095,Z1095⟩,⟨Z2083,(R (R Z5822 u112 112) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3206 126),Z6664,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4980,Z7846,(R u1 Z402 1)⟩,⟨Z1390,Z5437,Z1390,Z1390⟩,⟨Z2415,(R Z5989 u28 28),Z2415,Z2415⟩,⟨Z3456,(R Z6842 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1698 65),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z6200,Z2652,Z2652⟩,⟨Z3672,Z7014,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5207 u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z6424,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3885,Z7270,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4182 u84 84) u124 124),(R Z7357 u28 28),(R u65 Z23 65)⟩,⟨Z917,(R Z5258 u106 106),Z917,Z917⟩,⟨Z1968,(R (R (R Z5714 u56 56) u106 106) u120 120),Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z6500,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,(R Z4915 u84 84),(R Z7595 u28 28),Z294⟩,⟨(R Z1203 u23 23),(R (R Z5372 u90 90) u127 127),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R (R (R Z5851 u56 56) u112 112) u120 120) u127 127),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3323,Z6733,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z5014 u106 106) u112 112),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1560,(R Z5484 u117 117),Z1560,Z1560⟩,⟨(R u121 Z2547 121),Z6036,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z6888,Z3524,Z3524⟩⟩,⟨⟨Z699,(R Z5121 u84 84),Z699,Z699⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6268,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,⟨Z3757,Z7077,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4354 u117 117),Z7439,(R u1 Z39 1)⟩,⟨Z976,(R (R Z5304 u56 56) u120 120),Z976,Z976⟩,⟨(R u7 Z1995 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6544 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4945 u90 90) u112 112),Z7716,(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1277 121),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,Z5886,Z2316,Z2316⟩,⟨Z3372,Z6772,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5044 u56 56) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5504 u117 117) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6094,Z2596,Z2596⟩,⟨Z3579,Z6920,Z3579,Z3579⟩⟩,⟨⟨Z754,(R (R Z5165 u84 84) u112 112),Z754,Z754⟩,⟨Z1824,(R (R Z5613 u106 106) u117 117),Z1824,Z1824⟩,⟨(R u62 Z2777 62),Z6328,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3824,Z7147,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4540 u117 117),Z7489,(R u65 Z71 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5326 u90 90) u127 127),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2041,(R (R Z5778 u106 106) u127 127),Z2041,Z2041⟩,⟨(R u62 Z3191 62),Z6604,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4964 u124 124),Z7769,(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),(R Z5423 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2360 62),Z5956,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,Z6806,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z5062 u84 84),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5534 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z6160,Z2632,Z2632⟩,⟨Z3632,(R Z6972 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z811,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z811,Z811⟩,⟨(R Z1893 u5 5),(R (R Z5648 u117 117) u124 124),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R Z2849 u23 23) u56 56),Z6384,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨Z3868,Z7210,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4684 u56 56) u120 120),Z7547,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5346 u90 90),Z1105,Z1105⟩,⟨(R Z2105 u43 43),(R Z5831 u127 127),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3210 126),Z6680,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4985,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1426 76),(R Z5442 u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2438 107),Z5996,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3471,Z6856,Z3471,Z3471⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5090 u84 84) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z6208,Z2658,Z2658⟩,⟨Z3696,Z7029,Z3696,Z3696⟩⟩,⟨⟨Z866,(R (R Z5219 u56 56) u120 120),Z866,Z866⟩,⟨Z1930,(R (R Z5683 u100 100) u117 117),Z1930,Z1930⟩,⟨(R u57 Z2945 57),Z6442,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4060 u90 90),Z7285,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4244 u56 56) u120 120),Z7377,(R u65 Z27 65)⟩,⟨(R (R Z940 u3 3) u23 23),(R Z5271 u106 106),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1973,(R (R Z5729 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6508,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z298,(R (R Z4920 u84 84) u127 127),Z7613,Z298⟩,⟨Z1222,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),Z1222,Z1222⟩,⟨(R u107 Z2233 107),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3328,Z6741,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5020 u106 106) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1578 u15 15) u23 23),(R (R Z5490 u112 112) u117 117),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨Z2561,Z6052,Z2561,Z2561⟩,⟨Z3547,Z6892,Z3547,Z3547⟩⟩,⟨⟨Z703,(R (R (R Z5128 u84 84) u100 100) u106 106),Z703,Z703⟩,⟨Z1771,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1771,Z1771⟩,⟨Z2722,Z6288,Z2722,Z2722⟩,⟨Z3763,Z7093,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4390 u93 93),(R Z7451 u28 28),(R u1 Z43 1)⟩,⟨Z983,(R (R Z5308 u117 117) u124 124),Z983,Z983⟩,⟨(R u71 Z2010 71),(R (R Z5761 u106 106) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6558 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4950 u90 90) u124 124),(R Z7741 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5407 u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z5902,Z2336,Z2336⟩,⟨Z3378,Z6780,Z3378,Z3378⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5048 u56 56) u120 120),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1643,(R (R Z5508 u124 124) u127 127),Z1643,Z1643⟩,⟨Z2610,Z6112,Z2610,Z2610⟩,⟨Z3596,Z6926,Z3596,Z3596⟩⟩,⟨⟨Z778,(R (R Z5171 u84 84) u127 127),Z778,Z778⟩,⟨Z1831,(R Z5625 u112 112),Z1831,Z1831⟩,⟨(R u62 Z2790 62),Z6344,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3837,Z7158,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4630,Z7501,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R (R Z5330 u90 90) u93 93) u106 106),Z1076,Z1076⟩,⟨(R Z2054 u56 56),(R (R (R Z5784 u106 106) u117 117) u124 124),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3198 126),Z6628,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4969 u93 93) u106 106),Z7798,(R u71 Z369 71)⟩,⟨Z1373,(R (R Z5427 u93 93) u117 117),Z1373,Z1373⟩,⟨(R u62 Z2367 62),Z5972,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3430,Z6813,Z3430,Z3430⟩⟩,⟨⟨Z618,(R (R Z5069 u84 84) u117 117),Z618,Z618⟩,⟨(R u1 Z1674 1),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2643,Z6172,Z2643,Z2643⟩,⟨Z3645,(R Z6992 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z828 1),(R Z5193 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1899,(R (R Z5652 u124 124) u127 127),Z1899,Z1899⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6404,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3876,Z7222,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z259,(R (R Z4716 u117 117) u124 124),Z7559,Z259⟩,⟨Z1115,(R (R Z5350 u90 90) u124 124),Z1115,Z1115⟩,⟨(R u121 Z2126 121),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z6704,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),(R Z4989 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5456,Z1461,Z1461⟩,⟨Z2463,Z6004,Z2463,Z2463⟩,⟨Z3491,Z6866,Z3491,Z3491⟩⟩,⟨⟨Z656,(R (R Z5101 u84 84) u127 127),Z656,Z656⟩,⟨Z1714,(R (R (R Z5568 u93 93) u112 112) u117 117),Z1714,Z1714⟩,⟨Z2663,Z6226,Z2663,Z2663⟩,⟨Z3710,Z7048,Z3710,Z3710⟩⟩,⟨⟨Z877,(R (R Z5231 u93 93) u117 117),Z877,Z877⟩,⟨Z1950,(R (R (R Z5692 u100 100) u112 112) u127 127),Z1950,Z1950⟩,⟨(R u121 Z2949 121),(R Z6456 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4084 u106 106),(R Z7297 u28 28),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41861 ok41861)
