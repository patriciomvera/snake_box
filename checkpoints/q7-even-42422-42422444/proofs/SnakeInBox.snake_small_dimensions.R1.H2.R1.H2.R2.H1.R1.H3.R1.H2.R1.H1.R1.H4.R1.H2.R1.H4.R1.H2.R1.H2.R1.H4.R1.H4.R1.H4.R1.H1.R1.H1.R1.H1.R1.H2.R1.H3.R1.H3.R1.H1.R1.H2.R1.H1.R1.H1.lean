import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s40659 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 7453151215494289850380) (lf 90117)) (node (lf 125905692565667) (lf 83569997676568) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 126452293746740) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 1117019159881777254) (lf 1941613) (lf 1941613))) (node (node (lf 900799099506311300) (lf 1116976279532273688) (lf 909808493958610964) (lf 900799099506311300)) (node (lf 103915728511117) (lf 7113965608) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 8456585270) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 1130512368053829652) (lf 958549) (lf 958549))) (node (node (lf 5570207763) (lf 15033491510) (lf 111063023091786) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 126450951569448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900403601361141784) (lf 116556688949312) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260675) (lf 1130496976098770982) (lf 3260675) (lf 3260675))) (node (node (lf 102815008776339) (lf 1026937272333533268) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161600707) (lf 1116987274044571692) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 1035951073288568908) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 1130525565817438282) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138823) (lf 3391851) (lf 693631313797922828) (lf 1138823)) (node (lf 95668720124038) (lf 837753102030815256) (lf 95668720124038) (lf 95668720124038)) (node (lf 50032947060803) (lf 119852807749686) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324303) (lf 138001058430984) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552868493) (lf 126453166161960) (lf 7305676349792728727578) (lf 112711552868493)) (node (lf 4228243495) (lf 954865381221548072) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 8412616119798322495546) (lf 6107603027) (lf 6107603027)) (node (lf 66528440295513) (lf 134702523662358) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3556974613) (lf 102263910383674) (lf 8781650082664010203198) (lf 3556974613)) (node (lf 103916399648923) (lf 1116987273641361452) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 126452293746752) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 1130512369530224682) (lf 3326221) (lf 3326221))) (node (node (lf 1279072873453092876) (lf 119855828156506) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907571876035) (lf 1116994970222805044) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260036) (lf 981901274113589332) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473723) (lf 7305541231908302716936) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 909804096448970764) (lf 2483134469)) (node (lf 58826892337187) (lf 8412634115505134338072) (lf 58826892337187) (lf 58826892337187)) (node (lf 981897982089117834) (lf 954875276826345526) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17181802672) (lf 1130484879725854732) (lf 17181802672) (lf 17181802672))) (node (node (lf 1187979) (lf 1116987273641295883) (lf 909828290939273254) (lf 1187979)) (node (lf 35737416605737) (lf 954873077803057192) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133264076821) (lf 1035951072080609338) (lf 51133264076821) (lf 51133264076821)) (node (lf 958557) (lf 134702523695130) (lf 958557) (lf 958557))) (node (node (lf 10256632912558071889926) (lf 9329164352) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356211759) (lf 1116987273641459756) (lf 35738356211759) (lf 35738356211759)) (node (lf 761933) (lf 954873079279550536) (lf 761933) (lf 761933)) (node (lf 3293467) (lf 134703329247300) (lf 3293467) (lf 3293467))) (node (node (lf 14966579351) (lf 1117018059967332363) (lf 14966579351) (lf 14966579351)) (node (lf 8412634141899923931268) (lf 109959619084340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 1117009264277127252) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211591) (lf 8781397851398063046664) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3441023) (lf 8781388850795878055956) (lf 188423)) (node (lf 59926672416811) (lf 918828887084204072) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793849485) (lf 1035947767908483126) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 134699570364428) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 126452897726516) (lf 101166881767472) (lf 1140957193)) (node (lf 12550824083) (lf 116555346772008) (lf 12550824083) (lf 12550824083)) (node (lf 14161600663) (lf 981894675969933376) (lf 14161600663) (lf 14161600663)) (node (lf 1810621) (lf 1103486373316771876) (lf 1810621) (lf 1810621))) (node (node (lf 5972893717) (lf 954875280517398604) (lf 5972893717) (lf 5972893717)) (node (lf 175926223028272) (lf 954857686116761644) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 1035937872572366920) (lf 15101321423) (lf 15101321423)) (node (lf 3260711) (lf 138001863278660) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 123155503185944) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 123159932780596) (lf 15503843527) (lf 15503843527)) (node (lf 66527500738633) (lf 125359358820452) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391829) (lf 891787498379329544) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 666609717644263436) (lf 155659)) (node (lf 1026915284114751620) (lf 83567179120664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 900822184887795766) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 138001460928574) (lf 7315693645) (lf 7315693645))) (node (node (lf 221195) (lf 9328558120) (lf 1071938082557460500) (lf 221195)) (node (lf 8707655931444491223180) (lf 4295409704) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 954865381221597242) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 134700107235348) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 9329164342) (lf 122058139484240) (lf 10134659219)) (node (lf 16644513944) (lf 8456585256) (lf 16644513944) (lf 16644513944)) (node (lf 51133398212635) (lf 1117012562409111616) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 1130507971215212582) (lf 3449251) (lf 3449251))) (node (node (lf 837756402512576650) (lf 1117009264881107028) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8338874188302428700867) (lf 119852807667764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 8486529206778466173004) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 16442523728) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3539307) (lf 7453223273088327909388) (lf 1204363)) (node (lf 1035923583015338118) (lf 83571339952152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 7114063926) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503516619794991923246) (lf 1103490769484300296) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046280383705464964) (lf 136347495235595) (lf 7453340374375221149722) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 102261695397928) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 9150503897146556252218) (lf 14698586323) (lf 14698586323)) (node (lf 140754200477940) (lf 1130514567211335702) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5704687637) (lf 109955995140103) (lf 107759119499332) (lf 5704687637)) (node (lf 105015911211163) (lf 918828887084285996) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 7822338331533634011208) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 1130525563669954602) (lf 3260687) (lf 3260687))) (node (node (lf 516127) (lf 126458870415371) (lf 516127) (lf 516127)) (node (lf 117111747322053) (lf 15032909876) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820014244) (lf 1035951073825439828) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277119) (lf 7305577260705321746440) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 828744804740546580) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 954846691000483864) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 112157300195382) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 1103472078054785036) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 109960491499572) (lf 101166210678822) (lf 1695889)) (node (lf 11215908654132681310224) (lf 109958276907048) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726248130400632852) (lf 8486529196882861523002) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056429) (lf 1130512368456482842) (lf 2056429) (lf 2056429))) (node (node (lf 10268893331) (lf 981894679258415176) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 8412616112101741101100) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 8412697192288196706376) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 16443179096) (lf 3490077) (lf 3490077))) (node (node (lf 532505) (lf 1117019159478976523) (lf 532505) (lf 532505)) (node (lf 1630279) (lf 1026932871938015284) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 1117015867520909402) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342663) (lf 882806691161735176) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 102263909990407) (lf 855785094202769428) (lf 1237127)) (node (lf 11068532859376786292772) (lf 1035922479140667432) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062962225558880396) (lf 125359358771254) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 1103512759985618956) (lf 2023635) (lf 2023635))) (node (node (lf 139273) (lf 136348502523956) (lf 909831590682116158) (lf 139273)) (node (lf 1387172460461703188) (lf 1026940568519524392) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16577519767) (lf 1117002666804314176) (lf 16577519767) (lf 16577519767)) (node (lf 69826438225983) (lf 1103490771363348516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462601) (lf 1026932871938015243) (lf 101715094462601) (lf 101715094462601)) (node (lf 5570601027) (lf 1026943871886327852) (lf 5570601027) (lf 5570601027)) (node (lf 1008928926708908190) (lf 1117002667207360584) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 1130534361507938372) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 774702703086764056) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1117012562409111604) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282128667113555558440) (lf 1117019166458445926) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178841) (lf 74773770665992) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 6051225687487578062860) (lf 548883)) (node (lf 1368103) (lf 981868287690719256) (lf 1368103) (lf 1368103)) (node (lf 13490503876) (lf 123157785034806) (lf 13490503876) (lf 13490503876)) (node (lf 1941709) (lf 1130480481410842632) (lf 1941709) (lf 1941709))) (node (node (lf 1269899) (lf 109960491499560) (lf 855785094336987158) (lf 1269899)) (node (lf 1433647) (lf 15032827944) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1035930175722225722) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1103512760522489876) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 918836587893719098) (lf 12348883032) (lf 10403111059)) (node (lf 34638576115739) (lf 900814488306352172) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961290) (lf 15033253952) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 137999850078246) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 123159933182042) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412161093) (lf 136347495350324) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 1035940071595622476) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 16442523736) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3482023) (lf 7453277316283856453644) (lf 1597587)) (node (lf 26940786663433) (lf 1008916277894905880) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 954873077803057206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 137997836746760) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385041) (lf 918828887084204043) (lf 7453277329477995986980) (lf 385041)) (node (lf 12819226795) (lf 116553870213160) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 9150539925943575281722) (lf 1728707) (lf 1728707)) (node (lf 1040507) (lf 134700241584150) (lf 1040507) (lf 1040507))) (node (node (lf 954846693886673028) (lf 116557561364544) (lf 108858631192646) (lf 954846693886673028)) (node (lf 9224227824150619963546) (lf 94565113970732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 8486421118188385828936) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 1130512369932877872) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 136354475335800) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 136347495432244) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 8486529211176512684116) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 7305586267904576503816) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 828747003763834900) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 1035951069798907928) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 123159530078262) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 134702523580428) (lf 1007667) (lf 1007667))) (node (node (lf 1302663) (lf 116553870114827) (lf 855785095679164458) (lf 1302663)) (node (lf 1466419) (lf 123158993141800) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1035930175990972474) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105581) (lf 137999044902938) (lf 2105581) (lf 2105581))) (node (node (lf 1253401) (lf 1026930675263766600) (lf 1253401) (lf 1253401)) (node (lf 96114251522628260181950494) (lf 1008918478260371500) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826911) (lf 1035951073020133448) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 1130514569895690302) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 136347495776267) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 112158642372660) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108016365720617126) (lf 9150612001129799385178) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490125) (lf 101164197412872) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79790579942186610048679940) (lf 83567178874887) (lf 101165002719252) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 3624304680) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 15033417782) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1103472078591655956) (lf 2056371) (lf 2056371))) (node (node (lf 663569) (lf 9329164340) (lf 1071961177267748926) (lf 663569)) (node (lf 34638307680279) (lf 126458870415400) (lf 34638307680279) (lf 34638307680279)) (node (lf 135254024700054) (lf 1026932871938015296) (lf 135254024700054) (lf 135254024700054)) (node (lf 14093884496544365527102) (lf 134701180911652) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 828746454143238280) (lf 1117004865827602443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5570650179) (lf 123156846067756) (lf 5570650179) (lf 5570650179)) (node (lf 140752589668572) (lf 954875278302806092) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375405) (lf 138001997561926) (lf 3375405) (lf 3375405))) (node (node (lf 29140078370853) (lf 83567179104280) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 15033253940) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076801067) (lf 136354475262072) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342681) (lf 6051198665889813790732) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 7010456379322219577356) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 83571339870232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490503816) (lf 1116994970222805046) (lf 13490503816) (lf 13490503816)) (node (lf 15906480301) (lf 1130493675550572552) (lf 15906480301) (lf 15906480301))) (node (node (lf 5167489029) (lf 119856096297000) (lf 6272631660065350516762) (lf 5167489029)) (node (lf 7449485359) (lf 136347495350312) (lf 7449485359) (lf 7449485359)) (node (lf 1513254010252525584) (lf 7527172404258653405242) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16712130791) (lf 1130493676490096662) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 123157785698362) (lf 7453367415764194721854) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 123156845461548) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825607806998102042) (lf 1117018059967332416) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 1130500274902138922) (lf 3326217) (lf 3326217))) (node (node (lf 1812111373) (lf 119853881704459) (lf 1812111373) (lf 1812111373)) (node (lf 97926090784102505085681668) (lf 981886979388424244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678058756990325784612) (lf 112158642618444) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522871) (lf 138004682096744) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3252619) (lf 101164465651724) (lf 872488965)) (node (lf 57727649128485) (lf 900803496814116888) (lf 57727649128485) (lf 57727649128485)) (node (lf 8043708269824413548682) (lf 1035937872303685686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140753462198448) (lf 137997836943368) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 385055) (lf 1026915282369413164) (lf 828759099599880230) (lf 385055)) (node (lf 16040583343) (lf 7114063912) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 981886980462428218) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 1130493676758532122) (lf 2056411) (lf 2056411))) (node (node (lf 116558434312324) (lf 126453166161984) (lf 116558434312324) (lf 116558434312324)) (node (lf 12685099180) (lf 918828887084367916) (lf 12685099180) (lf 12685099180)) (node (lf 6241869901) (lf 8043735289215570313288) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 138000521297968) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 15033524350) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 123158724673588) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214755541699262988326) (lf 1035944469642133588) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391811) (lf 828752500516749320) (lf 3391811) (lf 3391811)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 693635711844433940) (lf 11074183301)) (node (lf 837765199679471754) (lf 83571340296216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344827939107644646129676) (lf 1117009263874179126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 111830139851395718072385586) (lf 1103492968776024076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695903) (lf 15033491508) (lf 909820588586516522) (lf 1695903)) (node (lf 3959873587) (lf 1117004865827602472) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 102263037968442) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 1130496975964553252) (lf 2007261) (lf 2007261))) (node (node (lf 1677910025) (lf 1117002667811340360) (lf 1677910025) (lf 1677910025)) (node (lf 105015844126878) (lf 9150503889449974857772) (lf 105015844126878) (lf 105015844126878)) (node (lf 1576329145188204574) (lf 8486529204579442917448) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3227941) (lf 138001460822078) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 136348771008632) (lf 11208532131) (lf 11208532131)) (node (lf 13893181639) (lf 1035944469373550644) (lf 13893181639) (lf 13893181639)) (node (lf 57731273498665) (lf 1117012562409242714) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260753) (lf 7305793433487435923464) (lf 3260753) (lf 3260753)))) (node (node (node (lf 110511187370117) (lf 123155503054855) (lf 882786896194338836) (lf 110511187370117)) (node (lf 95119232770189) (lf 119852807651368) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 126450951569462) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 134702523645972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 109955995058183) (lf 108863999836230) (lf 11879456905)) (node (lf 65425170161687) (lf 1035953265466703912) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865689) (lf 1026937269984591936) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 1130525563267301412) (lf 3187075) (lf 3187075))) (node (node (lf 6107160603) (lf 123159530078215) (lf 6107160603) (lf 6107160603)) (node (lf 13624713411) (lf 1035922479409578028) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 8412697194487219961932) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 1130534361642156102) (lf 3522861) (lf 3522861))) (node (node (lf 55528894341157) (lf 981868287690702872) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 125351439925300) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609002) (lf 1117018059967381604) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490139) (lf 828743704692031500) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 666609716033650700) (lf 155653)) (node (lf 125905692565637) (lf 1116976278525083672) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 136347495776308) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 136347898544234) (lf 7315742821) (lf 7315742821))) (node (node (lf 900803497552822404) (lf 83571944439832) (lf 1071938082557263892) (lf 900803497552822404)) (node (lf 130304007577741) (lf 136347495333928) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 136347898544182) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 1130514567077117972) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 126453166161974) (lf 111063023157322) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 1117019159478976552) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 123159932780608) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 1130500274633703462) (lf 3318163) (lf 3318163))) (node (node (lf 120407194820755) (lf 1026937272601968724) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235342531) (lf 102258474139700) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 123158993387596) (lf 15369789635) (lf 15369789635)) (node (lf 3326257) (lf 138002266128458) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1204359) (lf 3441003) (lf 8781343810401557757964) (lf 1204359)) (node (lf 1035923583015338118) (lf 900803493190172696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829040083011) (lf 15032909878) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826438324271) (lf 1130507969201946632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835717) (lf 7113867271) (lf 765696604417376282) (lf 112711552835717)) (node (lf 7449468967) (lf 981886979388424232) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 9150485882748046737466) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 1130507970141470742) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5704458261) (lf 1116994970222805003) (lf 891820483728162884) (lf 5704458261)) (node (lf 103916399583387) (lf 94566456131628) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066955) (lf 136347495776320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 1130514568553513002) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 125359359058020) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 112155286831156) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260004) (lf 9150566961834990714964) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506491) (lf 7453115184498247565320) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 909804097522712588) (lf 4630618117)) (node (lf 58827831877675) (lf 1008922874964770840) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 981896874993221686) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 1130485979237498892) (lf 958515) (lf 958515))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 101166210482214) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 123158724673576) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 123157785428026) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 138001058578458) (lf 893021) (lf 893021))) (node (node (lf 10256632915856673923078) (lf 918844280247222279) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956087) (lf 7527172396562072010796) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 9150539933640156676168) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 134703463465030) (lf 3375389) (lf 3375389))) (node (node (lf 14966841503) (lf 1117018061242564708) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 954875276826345524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941351) (lf 1026943874973335642) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227975) (lf 7453250292487068925960) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3473791) (lf 828753600833699860) (lf 319495)) (node (lf 24741897609229) (lf 954857684640038952) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 119853881704502) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 1103503963892465676) (lf 2007219) (lf 2007219))) (node (node (lf 139277) (lf 9060565044) (lf 8781505959779352690736) (lf 139277)) (node (lf 102266595197074) (lf 1117009263874179112) (lf 102266595197074) (lf 102266595197074)) (node (lf 16577716423) (lf 123158724673600) (lf 16577716423) (lf 16577716423)) (node (lf 9445858999802391134396) (lf 1130507971080994852) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 5972893705) (lf 981896878281670732) (lf 5972893705) (lf 5972893705)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 9150620998433449492552) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 134703328460868) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 1026904284635398168) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 1026940568519524404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 1117018066946818148) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424597) (lf 891787498916200456) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 8781316788803793485836) (lf 286731)) (node (lf 125355399856260) (lf 900803493190090776) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874249) (lf 918836583665713206) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 138002266234954) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 3624206347) (lf 828747003898052630) (lf 352267)) (node (lf 8707709976289488486540) (lf 109955995058216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 981886979388473402) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 1103503964429336596) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 102258876825611) (lf 12348883024) (lf 10403094675)) (node (lf 16644513944) (lf 136347898544168) (lf 16644513944) (lf 16644513944)) (node (lf 52232909905947) (lf 119855223881792) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 1130512369261789222) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 1117009263874179083) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 15032827956) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 1026932872340865100) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424565) (lf 16845176912) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3285391) (lf 828753600296828940) (lf 1335435)) (node (lf 26940786663461) (lf 7527172385566955733016) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 136347495432246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 1130512367248523272) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 918828891648401546) (lf 136348770959400) (lf 828753601907441700) (lf 918828891648401546)) (node (lf 12819243183) (lf 1116994970222805032) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 918836587021303866) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 137998776270870) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108257235091) (lf 109960491499584) (lf 107759119564868) (lf 117108257235091)) (node (lf 102816351084699) (lf 954857684640120876) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 8043699260418551283784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 138000118644778) (lf 3293455) (lf 3293455))) (node (node (lf 778271) (lf 15033491562) (lf 778271) (lf 778271)) (node (lf 125907840344261) (lf 125351036977204) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 123159530258516) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 666607517010395144) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 6051225691885624573972) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 9150539907251877609496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710789) (lf 1117004865827602486) (lf 59928551710789) (lf 59928551710789)) (node (lf 974899) (lf 1130494775330652172) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 112155286732811) (lf 1071957877524906022) (lf 1302667)) (node (lf 11879702701) (lf 1117002666804314152) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726246480931749908) (lf 1026922976736215098) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056413) (lf 1130514567479771162) (lf 2056413) (lf 2056413))) (node (node (lf 10671562903) (lf 123158724673543) (lf 10671562903) (lf 10671562903)) (node (lf 69823216672815) (lf 900814490588217388) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305037) (lf 9150566955237920948296) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 16443179112) (lf 3522845) (lf 3522845))) (node (node (lf 532497) (lf 1117019160754192486) (lf 532497) (lf 532497)) (node (lf 56629748359235) (lf 1035940071326974004) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720846502) (lf 123159933075546) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162443) (lf 891813890416492552) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 125353386082315) (lf 891813891221798932) (lf 1368199)) (node (lf 11068532859376786292748) (lf 94565113888808) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1062970472097464460) (lf 126458870415414) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023603) (lf 1130534357749841932) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 136347495333899) (lf 104465953325118) (lf 3288473609)) (node (lf 11363716796102272647188) (lf 119853881704488) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135254830104774) (lf 109959619084352) (lf 135254830104774) (lf 135254830104774)) (node (lf 14093884496544902529118) (lf 1130512369127571492) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094446217) (lf 1026932874555457612) (lf 101715094446217) (lf 101715094446217)) (node (lf 5033746499) (lf 1035951071141085228) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668572) (lf 1008922878454431820) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260715) (lf 1130514570432561222) (lf 3260715) (lf 3260715))) (node (node (lf 1351717) (lf 7527046284777389129752) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 119855223881780) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757233557544) (lf 126458870612070) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3227993) (lf 74773770731528) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 6125012663782550487052) (lf 548899)) (node (lf 30239724216359) (lf 123155503300632) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514207752328) (lf 1026922976333217846) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941677) (lf 1103463281693196296) (lf 1941677) (lf 1941677))) (node (node (lf 1400971) (lf 112159514787880) (lf 909828289865531414) (lf 1400971)) (node (lf 3288719403) (lf 125351036895272) (lf 3288719403) (lf 3288719403)) (node (lf 1071978770998051014) (lf 102261695447098) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523800679) (lf 1130534358286712852) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 954865384912748602) (lf 130854232637528) (lf 12013723795)) (node (lf 34638576050203) (lf 918828887084269612) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961242) (lf 136354475212864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 1130525563401519142) (lf 3227913) (lf 3227913))) (node (node (lf 221205) (lf 1026940571136852058) (lf 221205) (lf 221205)) (node (lf 55530505183301) (lf 8456159284) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162274341) (lf 9150621000632472748108) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359031) (lf 138004682096728) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3359091) (lf 855785093665898508) (lf 1597603)) (node (lf 57727649128487) (lf 8486403077401597247512) (lf 57727649128487) (lf 57727649128487)) (node (lf 113813212455107) (lf 981894675969933366) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040960177) (lf 137997836812296) (lf 16040960177) (lf 16040960177))) (node (node (lf 647185) (lf 954857684640038923) (lf 855785095276511268) (lf 647185)) (node (lf 16040452267) (lf 15032909864) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1008926175781404730) (lf 1728659) (lf 1728659)) (node (lf 1007723) (lf 137998776467478) (lf 1007723) (lf 1007723))) (node (node (lf 116558434312338) (lf 15032909831) (lf 6980042832) (lf 116558434312338)) (node (lf 9224218816401005428890) (lf 1116987273641377836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 918844282260521032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 1130514568956166192) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 136354475212811) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 8456241204) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808365607) (lf 1026937270387376212) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440961) (lf 6272586614173472079880) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 7010456383720266088468) (lf 10000375941)) (node (lf 783720904639398026) (lf 123155503726616) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928551661581) (lf 1026937269984591926) (lf 59928551661581) (lf 59928551661581)) (node (lf 811091) (lf 1130507969470382092) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 119852807651339) (lf 101166478983210) (lf 1433735)) (node (lf 3691421747) (lf 1026932871938015272) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 9150620990736868098106) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105565) (lf 1130534358689366042) (lf 2105565) (lf 2105565))) (node (node (lf 1677910037) (lf 1026930675532202056) (lf 1677910037) (lf 1677910037)) (node (lf 105015844126878) (lf 8412634126500250615852) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825364451407) (lf 123158724952136) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326241) (lf 138001460625470) (lf 3326241) (lf 3326241))) (node (node (lf 2885984291) (lf 136348770959466) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 981901273039798324) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870067985174806694) (lf 1026940570264436826) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 7231979435594699227144) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760533807327459983364) (lf 900803497418096664) (lf 1071957876316946452) (lf 79791760533807327459983364)) (node (lf 103915728511147) (lf 4295393320) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 125351439925302) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 1103473178103300116) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 102263909990454) (lf 891820490707484740) (lf 5436219409)) (node (lf 30239992635415) (lf 15033253928) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254830006422) (lf 112158642372672) (lf 135254830006422) (lf 135254830006422)) (node (lf 2105593) (lf 137999715794980) (lf 2105593) (lf 2105593))) (node (node (lf 101165338640520) (lf 1117004867103031372) (lf 101165338640520) (lf 101165338640520)) (node (lf 6644392003) (lf 1026915280154820652) (lf 6644392003) (lf 6644392003)) (node (lf 17181712606) (lf 9150539935839179931724) (lf 17181712606) (lf 17181712606)) (node (lf 3440941) (lf 1130525565549002822) (lf 3440941) (lf 3440941))) (node (node (lf 55528357437477) (lf 900803493190074392) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 136354475212852) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 1035953265735155812) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359067) (lf 6124985642184786214924) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 7231817308207136849932) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 837753097870065688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490487432) (lf 109955995140150) (lf 13490487432) (lf 13490487432)) (node (lf 1957999) (lf 1130494775062216712) (lf 1957999) (lf 1957999))) (node (node (lf 5167751181) (lf 15033491496) (lf 828753601236353050) (lf 5167751181)) (node (lf 3154468903) (lf 8456159272) (lf 3154468903) (lf 3154468903)) (node (lf 1513254010252492816) (lf 7822320309438543102010) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2040055) (lf 1130494776001740822) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 1026922978950807610) (lf 882809986475393086) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 1026915279751774252) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350219) (lf 125352782102592) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 134702523826218) (lf 3178765) (lf 3178765))) (node (node (lf 172045) (lf 119856096428122) (lf 172045) (lf 172045)) (node (lf 97926681079912863791333380) (lf 123157785034804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 1117004866230616140) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 5460866824533992112136) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 101164465717260) (lf 1409359877)) (node (lf 57727112224777) (lf 7822338305145354944536) (lf 57727112224777) (lf 57727112224777)) (node (lf 927853687049044106) (lf 109958276907062) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15973843120) (lf 666609718516678668) (lf 15973843120) (lf 15973843120))) (node (node (lf 647199) (lf 1035922481624170540) (lf 855785095410728998) (lf 647199)) (node (lf 1450033) (lf 136347495432232) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 9150566947541339553850) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056379) (lf 1130494776270176282) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 9329000512) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 954857684640202796) (lf 1564735) (lf 1564735)) (node (lf 761947) (lf 1008922878185996360) (lf 761947) (lf 761947)) (node (lf 3195163) (lf 1130534360165761072) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 125351439925259) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 1026930672914726964) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 9150621005030519259220) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178821) (lf 6272640657369000624136) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 8781343814799604269076) (lf 13221666949)) (node (lf 1417261) (lf 94561490010152) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 116556688949302) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023669) (lf 1130514566540247052) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 15032811531) (lf 8191264189316566958122) (lf 1695919)) (node (lf 3691405331) (lf 123159530078248) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653250196) (lf 1116994970625966138) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007229) (lf 1130500274499485732) (lf 2007229) (lf 2007229))) (node (node (lf 5972893719) (lf 1117002668079775816) (lf 5972893719) (lf 5972893719)) (node (lf 12819218590) (lf 1008922876306948140) (lf 12819218590) (lf 12819218590)) (node (lf 12913288357382577569822) (lf 1026930673317609544) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 1130534361105285182) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 774702701744554008) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 116555346772020) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 119855224012890) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293521) (lf 882780299124572168) (lf 3293521) (lf 3293521)))) (node (node (node (lf 110511187435657) (lf 123155503964184) (lf 891794095985967124) (lf 110511187435657)) (node (lf 103915460059277) (lf 15032811560) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 1117019159478976566) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 1103486372243030036) (lf 2007157) (lf 2007157))) (node (node (lf 96766755176584) (lf 109955995058187) (lf 108863999901766) (lf 96766755176584)) (node (lf 11437260579116744491030) (lf 125351439925288) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426767385) (lf 1035944469373550656) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 134701181108260) (lf 3195139) (lf 3195139))) (node (node (lf 6107127827) (lf 123159530496084) (lf 6107127827) (lf 6107127827)) (node (lf 14161584323) (lf 9150620983040286703660) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 8486484170782192386124) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 134703731048522) (lf 3178801) (lf 3178801))) (node (node (lf 55528357404677) (lf 123155503284248) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933703852101) (lf 1117018059967332404) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261412394) (lf 125352782151780) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539291) (lf 7010429357724455305228) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 666609716570521612) (lf 286725)) (node (lf 94569074278532) (lf 83571339853848) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259970569) (lf 8456585268) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 137998776573974) (lf 7315742797) (lf 7315742797))) (node (node (lf 900803498022609030) (lf 94560953106443) (lf 81370840498196) (lf 900803498022609030)) (node (lf 6936768500368374268044) (lf 8456142888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449862223) (lf 900822184887844922) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 134700107169812) (lf 2040053) (lf 2040053))) (node (node (lf 3422773267) (lf 9329000502) (lf 111063023288394) (lf 3422773267)) (node (lf 1515672) (lf 126452293746728) (lf 1515672) (lf 1515672)) (node (lf 52233044189259) (lf 1035947767908483136) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326211) (lf 134702523793446) (lf 3326211) (lf 3326211))) (node (node (lf 120409073901723) (lf 1035944469373550603) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 109955995058228) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 1117015866581385292) (lf 15369789603) (lf 15369789603)) (node (lf 3277107) (lf 1130534361910591562) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335431) (lf 3457387) (lf 6272631652368769122316) (lf 1335431)) (node (lf 126455045701766) (lf 954846689523925016) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829979623499) (lf 125351036977206) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291535) (lf 1103489669972656136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 774698310208405636) (lf 7113867275) (lf 855785094605422618) (lf 774698310208405636)) (node (lf 7449600047) (lf 123157785034792) (lf 7449600047) (lf 7449600047)) (node (lf 12470404363979179180050) (lf 900822188511789114) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1693419988264583272) (lf 1130511268676403222) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801155093) (lf 1116994971498381370) (lf 891820484265033796) (lf 46732801155093)) (node (lf 105015911276715) (lf 837764092583657516) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 8456585280) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 138000118448170) (lf 3211535) (lf 3211535))) (node (node (lf 253979) (lf 125359359090788) (lf 253979) (lf 253979)) (node (lf 125907840311491) (lf 116553870213172) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099004218327990436) (lf 981901275455766612) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522875) (lf 5682263782215928414216) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 8781559983183671934988) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 8412670144302153367576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 123158993141814) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 1103466580496564236) (lf 1007735) (lf 1007735))) (node (node (lf 1302673) (lf 102263909990452) (lf 101166210547750) (lf 1302673)) (node (lf 11215841098488869093392) (lf 1026930672914726952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995510293) (lf 1117015865373425722) (lf 51132995510293) (lf 51132995510293)) (node (lf 1711434936395595868) (lf 1130507970409906202) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10256632915856606773254) (lf 918844280247222283) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956063) (lf 7822320301741961707564) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853205) (lf 954873080621727816) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 134703731900490) (lf 3391773) (lf 3391773))) (node (node (lf 999903581552459926) (lf 125353654730852) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 981896874993221684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 1035951074228093018) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 828759097586614280) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3506559) (lf 8781397857995132813332) (lf 581639)) (node (lf 59926403964965) (lf 123156845396008) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464516) (lf 1117012562409111606) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056439) (lf 1130525561656688652) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 7113965579) (lf 882809992917844030) (lf 3288473613)) (node (lf 29140480991253) (lf 116556688949288) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966907031) (lf 1026930672914726976) (lf 14966907031) (lf 14966907031)) (node (lf 69826975227999) (lf 1103489671851704356) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 84122774184073) (lf 123158993141771) (lf 84122774184073) (lf 84122774184073)) (node (lf 4765294659) (lf 954857687458938924) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 1117002666804592712) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 1130525565414785092) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 1035911484024356888) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1035947767908483124) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 125359358984292) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490133) (lf 891787499989942280) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 5682272791614206427148) (lf 548875)) (node (lf 1026915284114751620) (lf 918817891968008216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745161) (lf 954865381221548086) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315497005) (lf 16845283408) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 102263909990440) (lf 7010456384819777716246) (lf 614411)) (node (lf 8707709974640019669132) (lf 112155286749224) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 123157785083962) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 1130525562193559572) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 102263910039610) (lf 130854232637520) (lf 12013707411)) (node (lf 16644513944) (lf 94561624293420) (lf 16644513944) (lf 16644513944)) (node (lf 52232909840411) (lf 125359358771264) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 1130514568285077542) (lf 3383707) (lf 3383707))) (node (node (lf 981886983952621706) (lf 1117009265149542484) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 46734412128323) (lf 125351036895284) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 9150611993433217990732) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 138004682096720) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3309935) (lf 7453232280287582666764) (lf 1597579)) (node (lf 22542605918217) (lf 7822320290746845429784) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 8456241206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 1130514566271811592) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891447050372) (lf 9329164328) (lf 7453250307880231714852) (lf 918828891447050372)) (node (lf 16040468655) (lf 102263037575208) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1008922877246472250) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437688) (lf 137998776336406) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117108257235077) (lf 112159246352448) (lf 108857557385286) (lf 117108257235077)) (node (lf 9224227824150620029098) (lf 123156845477932) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 1008918480139419720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 1130534359763107882) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 15033253899) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 126450682822708) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029942616135) (lf 1117015867118256212) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 666607517547266056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 6125012668180596998164) (lf 10000343173)) (node (lf 102816082665643) (lf 954846692342661144) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 112158642372662) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 1130496974353940492) (lf 1007715) (lf 1007715))) (node (node (lf 1433739) (lf 112159514787892) (lf 8781505954281794551846) (lf 1433739)) (node (lf 11879686289) (lf 109959619084328) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400518164) (lf 9150611983537613340730) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056381) (lf 137999044706330) (lf 2056381) (lf 2056381))) (node (node (lf 10671546515) (lf 123158725189704) (lf 10671546515) (lf 10671546515)) (node (lf 96111964126363120197550110) (lf 9150485875051465343020) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 981894678385999944) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 1130511271360757822) (lf 3178785) (lf 3178785))) (node (node (lf 1297071879068254224) (lf 126452293746699) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 12027628456416746422278) (lf 112157300195380) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071983720075411622) (lf 8486529214475047567450) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3195211) (lf 101164197216264) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 9060565003) (lf 101165002588180) (lf 1630343)) (node (lf 11068532857727317475340) (lf 1116987273641295912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854107422429315212) (lf 15033253942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 1130485979774369812) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 136348770959412) (lf 104465953390654) (lf 5435957257)) (node (lf 1387172460461588500) (lf 1117012562409111592) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122059885166742) (lf 954875276826345536) (lf 122059885166742) (lf 122059885166742)) (node (lf 14093884496544902529086) (lf 1103492970386636836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84122707067016) (lf 1035940073810214988) (lf 84122707067016) (lf 84122707067016)) (node (lf 5570617411) (lf 123156845903916) (lf 5570617411) (lf 5570617411)) (node (lf 15101313244) (lf 8412670172889455689804) (lf 15101313244) (lf 15101313244)) (node (lf 3309867) (lf 134703462613062) (lf 3309867) (lf 3309867))) (node (node (lf 29139809902627) (lf 7822194189957278826520) (lf 29139809902627) (lf 29139809902627)) (node (lf 40136939708425) (lf 125359358771252) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084331) (lf 136354475212906) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277145) (lf 5534689831825006821388) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 6272586616372495335436) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 1026904284635512856) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514207752328) (lf 1035930175722176566) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906676941) (lf 1130485978969063432) (lf 15906676941) (lf 15906676941))) (node (node (lf 1663115) (lf 116557292929064) (lf 101165136805910) (lf 1663115)) (node (lf 3288719399) (lf 126450682740776) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 1116994970222854202) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 1130488178931875862) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 981886982677020730) (lf 130854232637544) (lf 14161207443)) (node (lf 32439015923739) (lf 954857684640104492) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 15033417792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 137999850209318) (lf 3260681) (lf 3260681))) (node (node (lf 221197) (lf 1035947767908483083) (lf 221197) (lf 221197)) (node (lf 55531042054213) (lf 102258876825652) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 1035940072937799756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 138003608305758) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 882806691430170636) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 900803495471939608) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 123158724673590) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248936113) (lf 1130525561388253192) (lf 17248936113) (lf 17248936113))) (node (node (lf 385035) (lf 981879282806915083) (lf 101166076461092) (lf 385035)) (node (lf 12819226791) (lf 125351036977192) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 8412697184591615311930) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 1130534358420930582) (lf 1007707) (lf 1007707))) (node (node (lf 954846693886673028) (lf 15033491520) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 1008908582655574060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 9150503904843137646664) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 138000521101360) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 136354475368568) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 918844280247222324) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 9150611997831264501844) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 7010456377123196321800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 7305604288900155785236) (lf 11074117765)) (node (lf 837765199746654346) (lf 1117015863091724312) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100344827939109294114947140) (lf 1035944469373550646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811059) (lf 1103489670241091596) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 119856096297012) (lf 101166479114282) (lf 1695879)) (node (lf 3959857203) (lf 1035940071326973992) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653364884) (lf 1035930177333149754) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105533) (lf 1103473179177041956) (lf 2105533) (lf 2105533))) (node (node (lf 13745439023113) (lf 1035937874786959432) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819316910) (lf 8486421102795223040044) (lf 12819316910) (lf 12819316910)) (node (lf 1576312102422429726) (lf 1117015866312949832) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178789) (lf 138001460691006) (lf 3178789) (lf 3178789))) (node (node (lf 2886000675) (lf 9329164394) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 123159530078260) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 9150621008329054142554) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211601) (lf 7305766411889671651336) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605864921497911300) (lf 918817895927611416) (lf 855765300040679444) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 109955995041832) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1117018059967332406) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1130494775867523092) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 4295409675) (lf 909834889216999492) (lf 9731940489)) (node (lf 34638307581975) (lf 136354475212840) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568218308758) (lf 981901273039798336) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249018081) (lf 134701180977188) (lf 17249018081) (lf 17249018081))) (node (node (lf 101165338624136) (lf 112159515197516) (lf 101165338624136) (lf 101165338624136)) (node (lf 97322144410151951708749891) (lf 9150611975841031946284) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17181712604) (lf 954875279644983372) (lf 17181712604) (lf 17181712604)) (node (lf 3457325) (lf 134703462809670) (lf 3457325) (lf 3457325))) (node (node (lf 29139809902597) (lf 918817891967991832) (lf 29139809902597) (lf 29139809902597)) (node (lf 57730333745223) (lf 15033417780) (lf 57730333745223) (lf 57730333745223)) (node (lf 58830516477995) (lf 9150621013826612281444) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391835) (lf 6272559594774731063308) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 7305604284502109274124) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 7379535382582227583000) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 112155286831158) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 1130496974085505032) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017446539126980612) (lf 125351036780555) (lf 6494019610548032061466) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 102258876825640) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010118275088) (lf 8043681238323460374586) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023655) (lf 1130496975025029142) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 1035930178205564986) (lf 891817185730150462) (lf 1220629)) (node (lf 11585104749883086422042) (lf 1035922479140732972) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350171) (lf 126450951569472) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 1130507971483648042) (lf 3195149) (lf 3195149))) (node (node (lf 761877) (lf 1117012562409111563) (lf 761877) (lf 761877)) (node (lf 112713432342723) (lf 1026922976333217844) (lf 112713432342723) (lf 112713432342723)) (node (lf 125909316706469) (lf 1008926177526235220) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 5682227753418909384712) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 101164465848332) (lf 2483101701)) (node (lf 57727649128457) (lf 8043699234030272217112) (lf 57727649128457) (lf 57727649128457)) (node (lf 981897982156300426) (lf 1117002666804314166) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140753462198448) (lf 1103463281961631756) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 647215) (lf 94565113888779) (lf 882806693175001126) (lf 647215)) (node (lf 35737416622125) (lf 8456241192) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972369429) (lf 981886981804605498) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007725) (lf 1130496975293464602) (lf 1007725) (lf 1007725))) (node (node (lf 84022336846697872777953286) (lf 136348770959424) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 123156845559852) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 8412670170690432434248) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 134702926594110) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 125353654567012) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167502018) (lf 1035937872303685684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 1117009263874359380) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227973) (lf 828753600028393480) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 828752501322055700) (lf 13221798021)) (node (lf 26941055131685) (lf 94561624227880) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 123159932780598) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056437) (lf 134699570298892) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574581133446) (lf 15033524276) (lf 909820590197129258) (lf 7600842271574581133446)) (node (lf 92484965266054652776169490) (lf 1026937269984591912) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14967005383) (lf 918844280247222336) (lf 14967005383) (lf 14967005383)) (node (lf 1941725) (lf 134702523777060) (lf 1941725) (lf 1941725))) (node (node (lf 48929945346057) (lf 109960491941960) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015844126878) (lf 8412670155297269645356) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101321435) (lf 9150611991234194735176) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 1130512371275055172) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 900803493189976088) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 1117009263874179124) (lf 15503794375) (lf 15503794375)) (node (lf 66527500754985) (lf 1117012562812010586) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342673) (lf 882780299661443080) (lf 3342673) (lf 3342673)))) (node (node (node (lf 684626317392527492) (lf 1026904286984699928) (lf 891794097059708948) (lf 684626317392527492)) (node (lf 103915728511141) (lf 125351036878888) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 126452293746742) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 1130507970007253012) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 112159514787894) (lf 108864000032838) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1117018059967332392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549287205720621080) (lf 116555346772032) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3227907) (lf 137999715991588) (lf 3227907) (lf 3227907))) (node (node (lf 6107389979) (lf 123159530078219) (lf 6107389979) (lf 6107389979)) (node (lf 15235326147) (lf 1116987273641803820) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 9150566957436944203852) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 138002265931850) (lf 3211569) (lf 3211569))) (node (node (lf 88253503491431971867082756) (lf 1026904284635496472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874309) (lf 125352782102580) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288167125515646877738) (lf 1117018060370149476) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3162463) (lf 7231790286609372577804) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 8191020978444014092300) (lf 548869)) (node (lf 125355869642914) (lf 837753097467379736) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333810761) (lf 136347898544180) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742765) (lf 137999850315814) (lf 7315742765) (lf 7315742765))) (node (node (lf 106507) (lf 94567328481320) (lf 999880488116797460) (lf 106507)) (node (lf 8707709976289488486564) (lf 102258474139688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 918836583665762362) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 137998642053140) (lf 2007269) (lf 2007269))) (node (node (lf 5570256915) (lf 136348770959414) (lf 12348751952) (lf 5570256915)) (node (lf 2031801) (lf 136347495776296) (lf 2031801) (lf 2031801)) (node (lf 52233044189211) (lf 119853881704512) (lf 52233044189211) (lf 52233044189211)) (node (lf 3350935) (lf 138001058676774) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 116555346771979) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 112155286749236) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 123158993551436) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 138003608223824) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3506539) (lf 828752500785184780) (lf 1597575)) (node (lf 126455515504774) (lf 83569997774872) (lf 126455515504774) (lf 126455515504774)) (node (lf 58829979639883) (lf 126450682822710) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291503) (lf 1130511267736879112) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918813498284261508) (lf 9329000488) (lf 101165405372442) (lf 918813498284261508)) (node (lf 11879702699) (lf 1026922976333217832) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 1008918479199895610) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 1130512368188047382) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3556941829) (lf 102263910547514) (lf 107758045757508) (lf 3556941829)) (node (lf 105015911276699) (lf 900814488306368556) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 136347898544192) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 138000118513706) (lf 3244303) (lf 3244303))) (node (node (lf 253975) (lf 126458870685798) (lf 253975) (lf 253975)) (node (lf 125908377182403) (lf 119852807749684) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 1026943874570682452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244351) (lf 828743704423596040) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 5682272796012252938260) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 8486457120597125791768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162635) (lf 1026932871938015286) (lf 59928820162635) (lf 59928820162635)) (node (lf 974947) (lf 1130488178260787212) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 9328656436) (lf 999900283486847014) (lf 1433745)) (node (lf 11215908654132681342992) (lf 1035937872303685672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400632900) (lf 123157785591866) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105595) (lf 1130511268944838682) (lf 2105595) (lf 2105595))) (node (node (lf 87421443301523) (lf 954873081225707592) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638576148527) (lf 1008916279237083180) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 1008926176720928840) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 16443179088) (lf 3473693) (lf 3473693))) (node (node (lf 532511) (lf 126453166194790) (lf 532511) (lf 532511)) (node (lf 8412670172896167501956) (lf 123158993141812) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805189808295) (lf 123159932911706) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293511) (lf 855785093397463048) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 3539327) (lf 828759098391920660) (lf 1122439)) (node (lf 26941055082509) (lf 1026915279751708712) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 119855223881782) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 137998105378828) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 9329000500) (lf 891817192172601406) (lf 5435957261)) (node (lf 1387172460461703204) (lf 123159932780584) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16577716375) (lf 1035937872303685696) (lf 16577716375) (lf 16577716375)) (node (lf 69826975096895) (lf 1130511269615927332) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 101715094462613) (lf 123158993657932) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033730115) (lf 1008926174841880620) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 109959619362888) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 134703328591940) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 774702702281457688) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 119853881704500) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 126458870448230) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539285) (lf 74772696924168) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 828744804203675660) (lf 286739)) (node (lf 125355869642884) (lf 954846689523843096) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 981886979388424246) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941733) (lf 138003608412254) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 9328656424) (lf 828753600967917590) (lf 1155211)) (node (lf 8707709976289488437388) (lf 116553870131240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 1026922976333267002) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 134700107366420) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 900822189384204346) (lf 122058139484248) (lf 14161191059)) (node (lf 1531963) (lf 94562295382060) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 126458870415424) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 137999850012710) (lf 3178761) (lf 3178761))) (node (node (lf 981886983751221386) (lf 123159932780551) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042021443) (lf 7113982004) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930430971941) (lf 1026932873683042380) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506485) (lf 138003608223832) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3342703) (lf 7453250294686092181516) (lf 1335443)) (node (lf 57727112241189) (lf 8043681219631762702360) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385855918090) (lf 918844280247222326) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911023) (lf 134699301863432) (lf 16040911023) (lf 16040911023))) (node (node (lf 139275) (lf 837764098019508268) (lf 828759099465662500) (lf 139275)) (node (lf 11745452199) (lf 109955995140136) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 954865382698156090) (lf 1794259) (lf 1794259)) (node (lf 2056315) (lf 1130525562327777302) (lf 2056315) (lf 2056315))) (node (node (lf 83572884127876) (lf 112159514787904) (lf 108858631127110) (lf 83572884127876)) (node (lf 9224227824150620029082) (lf 1026915279751790636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 8412634141893413404744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 1130507971886301232) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 15033524330) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 7114063924) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 123159530422356) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 828744803935240200) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 6272586620770541846548) (lf 11074084997)) (node (lf 102815948431523) (lf 1026943870544150552) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551710733) (lf 981901273039798326) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007699) (lf 1130500272888872972) (lf 1007699) (lf 1007699))) (node (node (lf 1695883) (lf 116557292929076) (lf 7453277332776530870314) (lf 1695883)) (node (lf 97318457409680) (lf 954875276826345512) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112149942421) (lf 1026922978078392378) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105589) (lf 1130525562596212762) (lf 2105589) (lf 2105589))) (node (node (lf 711652314142883974) (lf 123158724673547) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 96114251527134608856825886) (lf 7822338316140471222316) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008927827197329612) (lf 1026943873765376072) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3244321) (lf 1130512370872401982) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 126453166358630) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1117004865827602484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 1026940568922259546) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457357) (lf 101164197281800) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 83571943833624) (lf 999900282278887444) (lf 1122313)) (node (lf 11068532859376786243596) (lf 94566456066088) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062970472097415308) (lf 136354475212854) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056403) (lf 1130488178797658132) (lf 2056403) (lf 2056403))) (node (node (lf 401425) (lf 8456142855) (lf 104465953521726) (lf 401425)) (node (lf 34638307680295) (lf 125359358771240) (lf 34638307680295) (lf 34638307680295)) (node (lf 135254830104726) (lf 123158993141824) (lf 135254830104726) (lf 135254830104726)) (node (lf 14093884496544902398014) (lf 1130514568150859812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101165338640532) (lf 112157300195339) (lf 101165338640532) (lf 101165338640532)) (node (lf 6644359235) (lf 1117015864433901612) (lf 6644359235) (lf 6644359235)) (node (lf 140752589668572) (lf 8486457149184428113996) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326251) (lf 138001997496390) (lf 3326251) (lf 3326251))) (node (node (lf 55528894275619) (lf 837753097467363352) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852103) (lf 126458870415412) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930564976683) (lf 15033417834) (lf 59930564976683) (lf 59930564976683)) (node (lf 3293529) (lf 5682263784414951669772) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 828747003226963980) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 83569997692952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514207752328) (lf 102261695397942) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906676909) (lf 1130488177992351752) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 116557561364520) (lf 101165136936982) (lf 1155085)) (node (lf 4228259887) (lf 7113981992) (lf 4228259887) (lf 4228259887)) (node (lf 12396576851988690042896) (lf 102263037624378) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 1103472078725873686) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 123157785034763) (lf 7305793463174249873470) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 981879282806980652) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 1035953265466703936) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 1130534359494672422) (lf 3293449) (lf 3293449))) (node (node (lf 761883) (lf 1035947770391609434) (lf 761883) (lf 761883)) (node (lf 55531042086981) (lf 900822184887795764) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 1117004865827848268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 1130534363252768862) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3424627) (lf 909828289194442764) (lf 1089541)) (node (lf 26940786647049) (lf 9150485864056349065240) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 1026930672914726966) (lf 120410282221763) (lf 120410282221763)) (node (lf 17181819116) (lf 134699302060040) (lf 17181819116) (lf 17181819116))) (node (node (lf 647179) (lf 1026915279751708683) (lf 828755801064947750) (lf 647179)) (node (lf 16040452263) (lf 126450682822696) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 8486484160886587736122) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 1103472078994309146) (lf 1007675) (lf 1007675))) (node (node (lf 116558232961156) (lf 125353654517824) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685107373) (lf 900814488306450476) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 918844283602698312) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 1130525564072607792) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 15033491582) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 954873077803057204) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 1026937271729553492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 7305604282303086018568) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 7453178241490100633620) (lf 13221601413)) (node (lf 837764100167843978) (lf 9150620972045170425880) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114947084) (lf 116555346772022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 679987) (lf 1130512367516958732) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 15032811527) (lf 7453367404769078444074) (lf 1433759)) (node (lf 3557187603) (lf 112157300195368) (lf 3557187603) (lf 3557187603)) (node (lf 1098995421161226388) (lf 1116994970223198266) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007277) (lf 1130494776941264932) (lf 2007277) (lf 2007277))) (node (node (lf 48929945346069) (lf 109960223342664) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819316894) (lf 918828889097732140) (lf 12819316894) (lf 12819316894)) (node (lf 12913288357382577569822) (lf 123158725115976) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195173) (lf 1130525565012131902) (lf 3195173) (lf 3195173))) (node (node (lf 3422904355) (lf 136347898544139) (lf 3422904355) (lf 3422904355)) (node (lf 13490512067) (lf 1026937269984591924) (lf 13490512067) (lf 13490512067)) (node (lf 57731273498697) (lf 1035947769519194202) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244369) (lf 855758701897170952) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014209030) (lf 954846692946640920) (lf 7453367392674450538516) (lf 79791760605869320014209030)) (node (lf 103915460059301) (lf 112155286732840) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 125352782102582) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 1103478675661520916) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 9328656438) (lf 107764488208452) (lf 11879456909)) (node (lf 65425170161703) (lf 15033417768) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865737) (lf 123159530078272) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105569) (lf 1103503965503078436) (lf 2105569) (lf 2105569))) (node (node (lf 1269787) (lf 981901276328181844) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1026915281496997932) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1008926176989364300) (lf 1859683) (lf 1859683)) (node (lf 3506477) (lf 138001997692998) (lf 3506477) (lf 3506477))) (node (node (lf 55528894308389) (lf 954846689523826712) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 1035953265466703924) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 1035953267077333092) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440987) (lf 6493920523659648335884) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 7453178237092054122508) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 7822257240352062128152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 116553870213174) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076833871) (lf 134702523547656) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112709673787525) (lf 125353654517800) (lf 7231889373497756303386) (lf 112709673787525)) (node (lf 7449468971) (lf 900822184887795752) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1008916280176607290) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1130500273559961622) (lf 2039929) (lf 2039929))) (node (node (lf 3556941843) (lf 102261695397899) (lf 1071961172301447230) (lf 3556941843)) (node (lf 105016045559979) (lf 94565113954348) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733439179) (lf 1117019159478976576) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 1130511270018580522) (lf 3244301) (lf 3244301))) (node (node (lf 761869) (lf 1117012563684425818) (lf 761869) (lf 761869)) (node (lf 117111478853827) (lf 102261695397940) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307497435301) (lf 8412697198885266473044) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 7010393326728413020168) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 7453376395475658784780) (lf 4630585349)) (node (lf 1400875) (lf 1008918476918194200) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 109959619084342) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17181819056) (lf 666609718919331852) (lf 17181819056) (lf 17181819056))) (node (node (lf 81605370723245044590002182) (lf 94567328989228) (lf 891813892429758502) (lf 81605370723245044590002182)) (node (lf 35737416622121) (lf 918844280247222312) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076869) (lf 1026943872825851962) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007709) (lf 1130500273828397082) (lf 1007709) (lf 1007709))) (node (node (lf 10256524826167014998022) (lf 8456241163) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956091) (lf 1026915279751872556) (lf 69823350956091) (lf 69823350956091)) (node (lf 761941) (lf 8486457146985404858440) (lf 761941) (lf 761941)) (node (lf 3277083) (lf 138001461477438) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 1117018059967332359) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 1117002666804314164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 116556689129556) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162439) (lf 7453232278088559411208) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3408255) (lf 7010501419716539875348) (lf 73735)) (node (lf 26941055131661) (lf 94562295316520) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1026940568519524406) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 137998105182220) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 125351036878859) (lf 855785096081817648) (lf 1187857)) (node (lf 12550824099) (lf 1035944469373550632) (lf 12550824099) (lf 12550824099)) (node (lf 14967005335) (lf 954873077803057216) (lf 14967005335) (lf 14967005335)) (node (lf 1941693) (lf 101166076616740) (lf 1941693) (lf 1941693))) (node (node (lf 1677893641) (lf 954875276826345483) (lf 1677893641) (lf 1677893641)) (node (lf 4362592305) (lf 8486457131592242069548) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195727) (lf 1026930674659786824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 134703328395332) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 954846689523728408) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 116556688949300) (lf 15503777987) (lf 15503777987)) (node (lf 57731273269289) (lf 1035953273654001764) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342675) (lf 882780300735184904) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7379382255801213173892) (lf 1035911486239457304) (lf 8781541973183208931348) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 126450682724392) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 136347495776310) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 1103489670777962516) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 119856096297014) (lf 1071965575314260038) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 125352782102568) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549304248486395928) (lf 1117009263874179136) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3252619) (lf 1130534359360454692) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 123159530528852) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 94566456573996) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 1026943874033811532) (lf 6913024067) (lf 6913024067)) (node (lf 3244337) (lf 138002265997386) (lf 3244337) (lf 3244337))) (node (node (lf 88255274378863047984037892) (lf 1035911484024455192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 1117019159478976564) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176132714901618730) (lf 1117019159479009382) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3244383) (lf 7305577262904345001996) (lf 3244383) (lf 3244383)))))))
set_option maxRecDepth 524288 in
private def p40659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aa43578a8091471bb437886950aa64902377c6bb15522c24357823f06361e943db88670a321bb434a8a968a331e943db88670ff61ae45758b090d5e228c242847f0dde192428c48a38532229445191f2a55b11047a852a984b23c728b2c6bb255a4aa48b252af8d76324c956d2ad067a0d2469252ad99020cfc61452aba53646fe1b091bf0f354aa61a18c16a54f0b5417352a59ea211fc7ad51d581221aec8ea52a383760d728eac25704aa00bc06b91d4841f06e410752a181224a7635c86bb25394a7e04886b90d7600ec73e929d8216063a94dc2d906920c62540c31905aa2a0242dc85d10b6471a94ccebd0be63b2a71ace351c2d4a5e14982951e0149f6240847d24f94a5635d81bf06b948d607a9234a527076410251ef818a032c8f74e6f9cde39040c98e469cdf066c0ca8e6ea4f71a0c93d52918d8e4a3e3648640a51b01a40df814ea4f70b5493d528b848e02fc90b8766a5131ae479191951e414a1e41c875e8e9f1d3c942c8390e254a0e35c8e2d232a38aa940c061027d49fe35c847f090649f678691951e1549060309240a4f70b9c8db8318a4f321743cd52778d7246547b752758d060b9c8e286a48efb1d9c3be82c4a4e71b243638638a4e33c342da8f6a8e3b212c38e51f3a3e60b12937c6b91d763b2c2da91951d91454632c86c522a220ca936c70d0ddd49ae33e870d238d49a6045806303aa4944123875d24cf212c3b3526580c64942931c72310921c6a930c057015148d604792348e0f11fc2418f6a8e071f2405f87070e591be63ad87630df21c0c38787c7247d497e39380be8dff02fc39187270df21bfc38787c3247f48fc03a525d817e0f3c393925b90721f0a92cc76310061f1a92bc7810589495603180651e15494e0e78258a4a3075410c524f86d60f52926c02f04b13cc635c847f09063ccc8ca8f30841f0244107524ba32a3dca924cec9232a3b2a923c071000604f23bec84b0ef9490e92180bea48b20e439952438e5245fc09e5241817e1c9c37f873302891e063818780a47f001c1e7523d8112022c75e523b8c3a2c7291cc08f23dd48de424872ea46b012c052521180c24842919c061007a03a40ac923180e247c605f91f10e1d48be15a8ee780d6088239fc82b0e7d38667738e1907da3baa902d2050eb548b637c872f027d48ae424875aa453019c03e52278d760d62912c84b0e75488e147922183b6096290fc8490f7d487623a80650362486e05f87270dfe1f0c1e65219817e1cec90bc84b0e4948561558358a42747c43a64e939d2606540478e6aa423040c907c0bf0e4e483637f8733027d482e02a80a4a4131cd44158760a40f04f4038872f240b21243875177812a45da901c7030ec54806025807ca3ff217c410c851104147de3b180bf0e061caa107c6bb0d7247da103c207003a083a8fec6bb0d7247ee048818ca3f3075410b51f7822206428fac2c323e702fc3bd91f190921c8a749c193032a3a4c73591ef80a602928f6c6b9090211f48f5cf79232a3e128f4d1e11dfd479e337915aa3cb0314063835ca3c701ac15a91e183b20882041c0670105477e03582b503b2088a8eec01f23b700cc10251d98d26475e376870d90b61c34426c84d0d89475635d86b923a702440c851438d1a450a8e8c6c90d8e18da1abc6bb06ab0d5c06b8354a39f1aec15c8631239b03641ac47998d120ea42a684d28e171c2c3cc51b7a36e1e6a8e5c6890d5547260f181e50cf1471e34691baa36746cc3cd51c5907a1e2642887888e1320fc38487b306c1470e15d83608d531a1437986a8a383077c01a51bf8e1a1eba8dec6950ddd1e4e42e8792a3771ac437751b990b646de42e8786a2f30ba43c5c6c522f21e2a353c67d0d4d20de41b86588fc721043f151b58ff220143d147f390ba1fca8d9c85d107546c6384879705fd46be35d832f06620b7c12951ad90821e2a2c5c02f0062162a8d5c1e90566094a8d4c2b104a1469e1578252a34b1a1c2d086dd09a5468e34a834305f9468600d8031077d467e0ee81db2311467619791892337024c0ed82b104a509de0ed827704a1466627284dd0235465e03380f900f945761bf915ca32b0254243837f0881464e084812ea3232b3c6b985e31ad9463e8c78fe707e23f8a8c7cfe51fd20fd47f0518d858a462e3ad88490ef50cce35d83370665462635d8332a30f031406485688d5b1a6c3564fe5880e0fbc7f2518580da1a741f15183827e46063e2917f90561cd28bec0cf01aa00d28bdc6c5101645e6420885283bf07740ef867889db1a74276806d090e0f8a8bbc489088145d634d86a8a2e718dc32082ad22e3124406e516f8a9611aa8b6c6670ce613ba8b5c47309311ff642487fca2d3152c237516796820cdc64a51658d7633628b1c06701f202028b0c7bf22bf21243e9515d812a121c21c515b8cca13ba279c4f30cd213b28acc6c70d9615d271ace2d0a1a38d28abc6c506c2213c42887b0a2ab137c0b751538a721ad421286050a23144436287f322a32174426514f8cfa1a942cb914d907a20264288808a2971b143ba883110a945262a586e2a28f1ad42a9851908fe1baa8a2c6b50a72109428b51438d4a1bb48a0c83b227f217442d513d8232062a89dc6730cd2173c2e482b7044144e633e86910d4d44de25584ad006944d635b82d9067a0c5a351c67d0d45) (ReplayFast.packedGroup 6 0x4a747804ed991ea3b6473e923f02b206ec78480e90346017c045829d017e1c8c424870f1e2a01cc2058f0e9db300ec9508e749cfb1ae493e422181b2035c06586b90d76088423e8485090247b431885c5253e3daa110d23f04421f1441587351cfa3b6401e82210f7e212438792d3247e017c8f480e902b24bd40385301854a3cb28f4c2210f8620e439381a300be47a276cc2210f8620e439381bb0346017c9778ed91dc647a6045829d23c303a405f4e1986be0b22110c0d701a247a411091e101b2032c02f806f0d723bbc8ca84411dd60d8c1bc8e1907993b6696992ef1db108868f492d3247e06ec0d180d901ae034406586b9044200cc2208f511e46022c14e923304763e0a8f4d2d3247e05dc0c681bb034602348f485f31e3a0a9497792ff9db248cc97ac23b1e554bbe06b80d123c147a606b80d100be4bbc97a92ff0b56493c8f485c523c23baa8f4c0d701a247a297fc0d901ae0344114863103b23bfa97ac08d25a648fc0dd81a301b2035c97f8631011a4b4c02f85ab249e17147a792f51e414bfe7ad8f2d25eb0a7491952ef81ae034402f8221044e07642d5924f25723bfc11d8f98a5731714775823b1eed494e1f683cea47f083c0de8eaf25d606ec75188f51d364b4c74e829d01d2068c02f808b017e1cac401882d0e4e20e43e1872310921c3c0bb818d01b2035c06880cb0d72494c91f8eb50be63aa4220803325724bb62d58222a47f036406b805f0c6217142d58ea71d660fe491f5253841e06f475792eb03763a8c47a8e9b25a63a7414e80e90346017c04580bf0e56200c416872310921f4c06b80d124a63a640ec82230b564ae475a85c51d663a9c75583f909354ae6374862aa4a7083c929529f888200c40c7525384763aca47ac20f01961ae435d929f11ea4bb49778e429217035c06586bb23f2085c9298e9c91eb083c0dd929f1d460a84074890b00be3a7c118835f11ea4bd294fc0e92572242c0bb818d037a068c06c80d700be4a7c118822d25fe3b6a94fc90b03464a7c1508159240f017c38b88030ec6085c0078005240d4ae648581bd0346035c065805f0d764c0494f82a101d24ae40ac871710061d8c8fc8217248f494c794471780be1c5c39b9246a5734c0494f82a11216068c06c80d700be4ae441587290ec2085c10e800b0b5602fc31892fb890a47b295cc90b25f54a7e48581bb0346017c94f80e902b24ae4038530181ae08b411a80e9121605dc0c681bd0346036402f92f925ff4b9c41592faa5fb1ae435d8c67067e303a97dc7350346017c0ac8142a5f33bf497bd2d11e554b0e41587a8921706ec48582f525864bc611a8f58a42702fc90981cc921706ec107805f0d763a8c07482a125e24ba4118835f25ea242c1a4893ea5eb083c0dd8ea306be06f475792eb03464bce05f872310921dec16452f1841e4bb472180cb0d721aec977c18f041e042c0cd8e6ca5db083c0de8eaf25d606ec75182a101d2068c02f80d725da02fc39188490e1e4a84736803b02be01c4116920b1d314bb604580871d3a4b7472152eb8d7211f42408ea9232a3a9a961c1bb00be0bd494f80e902b201c438788490e5e39f294ed2c304b139f60dd81590346017c94e8e7d01fe04fa94ec0cb25394ba679782f51d3d4b9e14d81d501161ca43b080bf043e16ac30f863123da3e5a90bc015017e485c37d476d90061db276dc6bb1db63c64910c09324414b961568630a5a3076c96847bd90721ef2971c1db05154b86084928ca5bf1eb43e452dd811e1aec13a8254a4c7498c05f52db83b6081296cc725017d4b5e05f915f8936457c39152d5855a18da969c09325614b4635d809304e2095a452ce3311494b3e0ca8e4aa59b065472152cba50a1c7a964c10302794b1e1898244a58b01ac15e52c3805e063a960c08b04892e3e33e8b8ea57f0cfc1b052b18d764ac295ec85f0f3b21443ce52bb8f5a1c8295cc70f10921cbc0a152b79d724ad607b827f059d482e04780f704fe482a959c2351da14ac60f082af04b128069558a0102462f6a955c12102522922906c2a90441479e352915b8d8a20f4428884e9d5b199433784ea9c67056c0b18e14914b3ab40ac8e32831b06348b292ae857b0aa48f0418d857a0d5c3f08ec50d721aec490818d027619bc0de915a857b229415e8c28971f1a3435247f5a41a1da23cdc8510fe90af615e8b8f0d5e1e6c3ca4b8f85b21a5435782ff02762e3c8de885f0f3721443ce929a857b0b646028683057a1abc18c879b10ba1e1c32e866d0d924aaa452c2bd0cba19b435786c90d760d5470488a505b20c643cd885d0f0e479c955cc0505ce07ac0fb85a31bf5479e35782d906321e7c4208797057a4aac8d182331eb146fe34886a505fa08cc1b04b8f8aa2479a554d2450ed12a0615d861b0c71229635d8355057a38243578b8f05aa0c643cd885d0f0e1ebc173836104723d6241fc841107d228e39580be8fc33b141078ea2857b1aec5548b09057a0cfc55c46ef90a21f8215ec3570579146634182d505d10af615e82bb15721aec55486af237e2a0215ecec5041e3a8c0d386b915d62c2445286af1e5e2ae40778519057a4a8473e80ff25621e943db88671146186c93945199e5e03bc762820f1d46069c35c8aeb1612229435786ef1e3a0a4c9508e7d01fe4ac43d285190f6e219c45152b18d76)) (q (ReplayFast.packedGroup 6 0x1f4c35d83150dd20c4c66343159ea63d3c1f9849485ef022424281a30d721abc35d82f71e1223d47048f510a1a17cc65c82471bb610bc21883150dca0dc217bc6b90d5e1aec3748313197a0d4466c850d0a16141c2f885ed1e1a382c177c2f705de45423adc5f319710dce10d82211d2a0d3c75780cb01b21ae435d80d706e63a7412c803308823aa42868e9b03b63a6411686cb0d8e15c4573461fa3ee08621b9c21b069e3abc9758e9b0eb6088474a80890346036406b805f05360dcc75a86310b56187c10c876310061cac05f80ed1d550dce10d8e9b05360d3c75792eb0eb6088474a80891c0a068c02f86b90d5e1aec4858ea90a1a17cc6ed8cb90dca0c5407480bf0e4a212c3b387cd048e10bc21883718c1a0dc41b9819722a1242e1108e950112068c06c80cb00be1ae48ca84411d4e0d8c1bc85b51d4a0fb41e787c310721c9c8f0434f8436070474d834f0c3f08d4759434f8436070474d875b04423a5404481c31d460a8407486650346036406b805f0d7219b41a791651916187c75a86310b5608642e78eab0ec646544018ea90e5611cc05f461f8eb6088474a8089054203a40d1805f0c3e1d8c401872b017e109c23c848324ee3aa230fc2a10d76085c19e834315590d3e10d81c11d361d6c1108e950112070c75182a101d2068c06c80d700be1ae41a782190b56187c3188e9f1d6a16d475391951d5211fc05f872510961d9c9508e9d062617cc125461f8eb6088474a808901d23a8c0d1805f255e462c75a861f253d1d6e06b80cb0d76073c0ea82591d390d3e02f821b0382070c75182211d2a3a6c074890b05421d6c424877b069e0b24974434f8382086c07482211d2a022474d81c31d460a840d1805f0ec6200c39580bf0ebe20e43d3876901b2035c35c866d0cca4a8474e81d506260d3c12586211d6a18c42e78eab232a11cc75452a18442070474a80d725ba4b32485c0890542068c06c80d701961ae435d890b0ec61d7c40188390e561e9c05f834d06263a7412c803308823aa42398eaaa53f0a8c02f80eb25e5462e14a80d901ae18c42d5821923160b2294ec3e307ca01d241ac851106a196294bc76310061cdc0a2523f8d762a6c916c33f150d3cc611a8f949daf07541898e7584b60912645c6b90d764bf419e83431979308635c86bb1842342c1a48c8a84370d5c10d4e078e5e325e424874d03991cd6081813e8e2f017c116803d00e1086e38b873504351c5e39a82210e2e056407481a301ae017c75d8f0925923cc43998e4b032620e473a87a723de48b4780829d0feb0c4c1a64735827608840e285510e2e056407481a301ae017c39a8ebb1e12022408182f905e23cc472581931cea47bc12d922d1e020a741898c9724163b5c0e987f50489325e1108ebb1e123c04189829d04b6022470381a300be1aec7818b9505d21e443db8867192e08f478a4c978d76325c35791f524fe1baa916c25b00be4b7413c8f031dae0a5c11b803d058601c47aad2850efd3cc611081951d751cd611082f51d8a0224074813b03460314065805f0ed63d4c7278037007200f401f8e531dc63d3405280a72416096c22f92e91ea208c414a847323e91c5e0ac80e9027608840d180c50196017c35d871706aa1cd417a8ec501121dac7a98e4f006e00e401e803f1ca63b8c7a680a72416117c9748f5104620a5423991f100ed393e1108ec50206056407481a300be01cc916870e91eb035c06586bb039e0754954476b9ea610247aa47358d761c5c1aa8f09067a0d0c36586c70d7615d4663471782b203a411081a300be086c75d808925921cbc39a884910561c3c3948717017e1dac76b803d00e208ec78a476b81d20314065805f0ed601c401b80391c96482c0528f0304f24a5a3b5c2211d760afc781920b259d1c5e06c80d70d7219b4332927f1cfa3c5c789863103863c2497e9165084e3c348ca85ce843705640748221034648fc3b58ebf04363ae49688ebd05364acc903421b82b203a411081a301b2035c02f822d03a2481c38b82a310063b4c3b1821a8ed7068c91f88f502b203a402f808925921cbc39a884910561c3c39487610ed6393c7988039045a01c291fc15901d208c414a92068ed7017c0ac81a325921cd441587610e5e212438780e901b2035c3b5923f240e01c41518005007a3b6410dc21b0b5618c291fc22d046a4be279dc1951c993b6679692d11dfd1dae02f815903464b2439a882b0ed61d84394808901d2036406280d703aa0a6c05f821f0b560b3c318825b048e0914973861f0626070c7ad48f582b203a40d180d700be23d404492c90e5e1cd4424882b0e1e1ca43b08ed9046208b411a8f31256a3bf2798c1a301b2035c76d81d5053602fc10f8f310b5618c479d4ed982b203a40d180d901ae017c9038071052a0a6c1518005007a3b6c10d92dd0b5618c479648f582b203a411081a301ae23d4903829505363afc96e8ebc91eb088406b8231045a4adc75f42298c6217147b74221a47e23d40de81bb0346036406b80d10196017c35c82211e263d5c96980e902b23ca4045829d25de3be401e8ed9246601c438788490f7e49f47c0919508823dcc019836306f208a47b285ab07da0f4293ec0d901ae11ec23f8f731f2e47a62e286309db308840de88f51e264bbc77c823b1f29088647a80d701961ae435d82211db2) (q (ReplayFast.packedGroup 6 0x242e110821b25a648f40d192911d3a242c90592fe9dff0af4948822104364b4c91e81a301b2035c31891e91d4e3c847a78195053a395c90592b924663baa746ce8d0fc11c4e38980769d1b086c15e8e8d1db7036406b86b91db64bec7b9927d0aad3b6e8f48f7308ee3dba746c21b25a60af475281bf1d660a741898221247a068c02f86b9017e1c8c392884910961f4c3b38ebf1db63dcc7cb9195032606547c08e8d1cca17cc8f7825b04913b6e75983130a1a3b1c37486cb0d8e1aec2b78cc69d8f1ae48f54ebf857a086c06c80d705ef47a47bb82f71edd3ace35c8f4f1eae46542868f509d4b4a242868f28857b0af48e84e9f9e3a0a7c7ad455b8dd2156a74cc6e906a139f60aa813e9ceb3a747218e9923de393e0e98e749c13017c0ac813e9c0b031406b82ce9a17086c9698221127f063494c8ed2886317cc218490b84364b4c1108f3b1d790dc614e9300857b0f24948821b25a6088406c80cb00de1b2c32e86b90cda1b2435d82bd090211ec23a8f871e4a3b347c58f7d03860fe421e84411ea60de418984150b423d842378ca10b22482c77942bd81b2035c31885ab04360884969923d0346032c02f86b906e20af47958f8b053a0fcc05f890b0e4e125c41c84430f8610f41e7836b1f051cd674e81590e690af602f80cb01b2068c10d92d3044248f406b86310b560dc41fc890b2522034424d8f25053a1bfc11d82bd1de5242e35c87d70fba20e43d687c30e5a0f3c05f836306d60a742208f228e0f0a7496b437184420dc41ab8ec486e3036406b86310b56068c1b88f591f1606fc1f987071d650dc61fc80d901ae18c42d581a300be242c2a881c306e20564081893f23060f3a49fc0071c9d242e1fc80d901ae18c42d5805f121606fc3f0470782061c1a485c0d901961ae47a9849b0fae20e43e183cf06c60dac95647e184420d5c0e247a9a50a1f5a383c05f02b204fc8c083d28e070a741898011002605fc214824a8dff017c37f42f98e060f4a178c2f905e245422abd1951f010dce3838f7908f63e121b8cf5703823a8a1a7c723017d086e10d80e904423aec04483710346017c1a78f131cfa02fc39188490fa63c5478782f78816126a10dc37101b2035c17b86310b560d3c110805f04363b3c04480e90aae0dcc06c80d70c621ae433686650b9e3e1c8ca84731f01155e10d834f1e610dce0d180bf0e4e20e43af80d701961aec30f9251248d086e1b880d901ae0bdc31885ab0442068c065805f0d721aec1b9821b01d2155c37282590066073c220861f011a3b2a372d23d1d7a075430f45578d7211f42409248843702241b9821b06e2036406b82f70c6216ac0d180cb00be1ae433686650d7603a42e783c9232a1b940e7800f03aa0964944847d0a1a02fc39287270e52212c41c882b0e761d7c400817f043a0d242ab46e58c3e11dc217c47d1ef90dce10d82f7069e0884118822d046a3b4479c80d901ae18c436586b90cda199436386bb0b9e3bf42b8919525a23e0c795850d062632ca10dc37101b2035c17b86310b560dcc0df834f0436068c02f87e111ea3d5c04480e9085e4bc430f442f8d7211f42408f51232a3d3a1b8c0d706e606fc10d837105420a5414d87e11e3a10bc797437181ae0dcc0df82211d763c2414e82971e023c0c96e92ce85ef0dcc0df82f7062b0c5415182a51e110c5678b82a11eb50bde0748373037e0d3c11081a301ae032c02f86bb05ee3c5c7698f5b1f2e47b404480bf0e4621243878755062a3cb412c8255039e076c12d8eff045a00f430f807503fe175c7cc431584423b4c04481a300be47b405f872510961d9c062831303aa091412d8e9285ef03a41b981bf069e088435c82f71e263d5c76783151e520c4c1b8847f090617c69258f8086e30c5479481d504423b3c04481a301b2032c02f86b9017e1c94393884b10721d9c3e1824b0be63e048ca84411ee60d8c1bc85b524a63d9218ac2211d9e02240d180d901ae0344065805f0d721aec12c8033039e076c2208ef91f0208b401e847f0c3e02fc2d585b50e463dcc42485f085ef03a41b981bf0346017c35c848506e20bdc3728089017e1c9c41c87c3062a1ea47848f0d1e061ba448547a981ae1ea4118822d1db5242e1af850d1a151ea624281a300be022405f872310921dec0df87a901ae032c35d8f1d1e5e095412d82c48f531ba4485835f0f52322a485c089090a1ae4685929f0f53143479946e586e606fc242822103463aec7628ebf0dd208c41af893f253d0bde1b981bf06e2121411081a301160bdc75d8ec51d7e08c41af929e86e31214074822103460364065805f0d720dc40c68ebb0dca48f475e9299017e17cc8ca84410e4e49bc764836306f220e476387c324a51b9611081a301b2035c06880cb00be1aec12c92dd25a200cc0e78e471d72021c01c822d017e187c39185ab0b6a212476485f18e1e4a721b8c48501d2068c02f8089017e1c9c41c87c305ee0c54394882b10020dcc0df80d70be21ba41b8850d1e464b740ca8e5a8be3035c78e842fa5ba065472943718346156a18ac0d901ae032c02f86b90d761074220803306c60de412c8f1f1e020c5494442f781d20bda18ac5b524a50bde1a783730d8e1b2c2b880cb0d7203640df84850346017c04480bf0e4a212c3b387cd0e5220ac3d482f7087a110c8ca87231092) (ReplayFast.packedGroup 6 0x3cb404992b11e2e0cec18a821b00be1aec76c82a7045a074438b8259042e0544012802f05ea053c75a4f1985ea481a781c4731edd3be635c84911d3f45642b44e938206383e17a92409c17383c04481af1c15383e0768f869c1749cc35c91951c163e5c7b98483053e017c05f872310921c9c41c87c31c1e01ac3e982a91f0e3a4c48585ab044d3a4e04a86b905df0d8c1774e0f9f2e3dcc241805f1e2616d41e94e0b8d7246547b983f31f0d141e15392dc85df10fc2218496857b00e404e4179a3a21ae42838179012a4654245843d08823dcc221836306f23d9401f83ed1f0e022402f80ed08ea0af414882ad056e0ae479b8f131eae08c40d78220857b11d407686310b56125c8b0890a82f3141c7c085090a1e383c0be808900be1abc7c380ed08e605e414882ad056e0ae41598f371e263d5c794823103aa06bc05f87250e4e212c41c87670ebe47cc12591f904c217d417741798a0e3e047c3847304361aec15e81791e52382c0d78e929c17141c7c0821b0d76382c749c35d1ead393e11a861e8fc311cc02f836b0fc1382e31885ab08e603b4044805f053a02fc3928727109620e439d87670f861d7c381890b1ee647a47898f191f29242e02f87e187e60f3a0bcc5071f0e03b4044821b00be1aec04992b104aa0964789825b004a076c06e8ef9059a08b479b829502f247ca15ec5071f023e1c15e8f570a171aec10d8358857b141c2478f7307e60324067847301da05f4044805f035e0af4794829d017e1c8c392884910961f4c3b3849708861094222844904923d94732825b24c10af602f86bb2562096478981db05420af477c45079c9e0ae414880db019a143435c85071d663d447a9844106c6242a283ce4f056e0ab414880db019a141c285850d036205f4044805f0d721f847059195087a1104221836306f23a4c7878f351ede3d8411880eb090200fc1f68221844202fa749c1b10112017c0768477121602fc7ae872307fe39d64248e5b8fa6125a705c05f0d5e382c7be8f331e1a03b423b81d5046202fc30f87230e4a1c9c424884b10721dec3b3875f058a092c10b86070afa0bba3f0ce4f0566034c28681b10fc1393e10d86cb0d721b1c3648e751c9e025472d4e4f9c9e143410d86bb06b23d4273ace4f0a1a1994337848f09163a4c27a4e4f84361b2c35c86c70d92393c04a848b1cb710f422080271e5d393e727829d1d3e14340d8817d0112017c77f8f7d01da11dc05f87230e4a1c9c424884b10721f4c3b387c30ebe396c31885ab1e063dac8f48f0d05ea075410f4e5b9efa11dc07680cf01aa396a727c50d0362022435c8e4f1cea0254245802708813a7e034817d04361b2c35c86c70d9239d414e8e9f012a122c21e84411e5f03741bc846f1e3f03dc3204e9f8a1a06c4044805f1efa03b423b80bf0e4e20e43e1875f1d3e18c42d58f031ed647a47868f831e3308d49284f0388ee3b6e02f83f307a53a7e044850d1efa03b40d8805f08ee02fc39388390f861c9442587670e4621243e98069019e396e064848f1ed60fcc74f8e5b04893a7e02f81cf002607541e792ed1e19396e36586c904b6396c05280ab00ae119272dcf7d08ee396c04d84949ceb14340d880891c9e39d43f0c7e12511393e35d8f7d1e4611dc04992b104b21c4c0e781db1c9d3a4e7a882b9252939d635d80930566096401986b909161102727c05f1ed63df47868eef091e03b423b82a1045a18c42d5861e9c870acc685c5cf0c611f86240850d0112086c36586b90d921aec3898095091610f4220803306c60de423787e112163c9415982589217022407683f324391f8635d8291052e037412c80f71e311c4e02f86bb1e463df4074809325620acc12c83f31e1a076c1508eef057b02fc116803d04431c9c9428074843703a410d822101b2035c35c82bd0e263b248ca91e91a151dae189817e8e271c4c3f081c31c860af435c86bb12161dac1b99195254a0c4c65e8cb90c423a7a1b9cf7906e611e493b476b92161c4c06b80d904360af43f081c306e20704721929104424b4c91e81a3018a017c35c80bf0e461c94424884b0e1e1cec3b387cd1d26393c8ca8e75020605fc1898f510ed60564218800700e539d67518ea90e0610c2727cf4f0626393a485c71301ae036410d82bd0fc2070c1b881c125a639d4485471381ae036410d82bd0fc2070c1b881c125a647a47908f4f06261c4a3f0c7e123a13a4e7ad8e930626096c0bf800f04893afe78e8f290ab63cb23f0c21b057a3b6c11092d3247a068c06c80d700be3afc3f087dd037e1eb41b8872d8e5a02fa77fceaf0a1a3aa2746ceb508fe3aa21b8c371053a0a7c7a791e91eb50dc69698f1d1e4247a41b84e439d1a07040be8e43017a1c4c10d92d3057a39d405e817b02fa4a44110923d0346064c0ca8e9f08f211fc93b8ea91d06396c90591ef1dde096c0e982450ed220e43998e089d3f3b1c2398f8c9ceb4a2423f8f2c8e270af4948822104364b4c91e80d901ae017c31891e91eee3a9c7908f6f081606540ac8e4f1cae1da4905883925721c4a721ce8d0382070c10d92d31dfe390c736c3711d3d390e746822104364b4c91e81a300be02fc3928727109620e43b3873302f605f40e092910442086c969923d0346064c0ca8e091cda390c9058e749c9f064c0ca8e811cae482c8f78e4f1dd5)))) (q (q (ReplayFast.packedGroup 6 0xbde0d2871305ed04fe969817904361ae435d83150ad204fc7bb8735062632e42f98f648e6b017c39a43158d721aec7b98f291f2e4654189875b1f010bde044805f062a041c154875506e202fc39188490fa6474418a82f7020d1d5618a875523a11dae39388390f861c9442587cd0e76041c96981790112086c02f86b9114a15a47bb83cd0aae00443b548a582f202247cb8f291c161c5c7c04755820e1d361f9805f23151cbe22489628e2f0dac2184713820e086c1549226862b0c548e8455ba5a63ca424485578e4e20e43e192d31e663c8a217c729105620040bc855b1db10416082842a86e706bc0d88f56862b041c154806b0c5a089a083c21b0d76485408342ef853647e2083c2ef1ea60bbc0bc821b0d7206bc08383151df210bc1b9919509ca3a34645855724fe0bd4633862118c5155e037813f1f261cbc7198c96885f120c7c6431588e21ae418a92fb1f2e120c23f855713410c5623886b91a1646542178f86820f06bc17780890436017c08387551df20c5405f872710721f0c39987131e223a6c08382ef0eaa06bc044805f043605e477c8315017e1c9c41c87c30e661c4c788872310921d34387806f0e2e13944528c8b03991c5e7b881630e2e0654775920b1cad1c4e02f813f1e2e1c4a3aac1790d7219b433286bb091a124479a91611e1e174c2da8cb71bae0cfc6824107835e022402f82ef020e1d5418a80bf0e5220ac4008f8d1f0e06bc0bc855a8eab086c68582ad00da3b5c7878f25054207547274107835e0bbc0bc808900be1ae435d80cf01b6327418a80bf0e46212438787551f0e3c3c7c686e9197a0c4c7928f9925a2096412a80391de6007401781cf04b608b438b81fd02a204840978e86820b1504083810522a132760d782ef0112017c245848f1efa3c3c7b7836b054202fc39388390f860f543e4c5b11f150bbe17791651d3d1f063e0871b90961f32381c093054e037221ec09508790bbe04486b905de1c6c2f887031eae3c247a781b100da46548e8821b055a18c476b85ab1eb23c74205829b1df917c635c847708e617c2381c71b05de05e410d8703062a268435c9195011206bc02f80bf0e4a212c3e681790d76457c2048e4b0f920c4c65e8c9d1f25392e04481af00be02fc394882b10021c94425873b02f200440bf83131cd63b6264ec4311c951f26394882b10021c9442587cd035e05e404487c91db1268635c86bb1ee63de43748cbd13420c4c79082a71dad1c0e0bc821b0d721aec68582ad0c6201b48ca85ab1dae1c0c7338f151e02102c18983dd1939399e0d781790112086c02f86b90d760a8405f872510961f3477e840b1f063cac21584490626399c48a80f701b93bf602f80bf0e4621243e984970e0e08d41168f831dfa112495a8e668e0f017c05f872310921c3c03a80050c3d1c0e0d7808900be1c0c78a840b0e0e3c0276bc6bb01260954732c2cd01b91c0e00981af0112017c15080bf0c3e1c9411a822d10963e0c77e873b0ece1c0c97b471b85de1c6c7a7848f23a1392e3748f808f93156c7c08f290856141c2248e648e370bbc02f81790e3611c404481af062a02fc7258729105620043e48409035e11c4735c55b1f1d392e392884b0ece1cec0d780891d8e3b64381872510961f3423880c9019e05e40448ec70856110c22284491ed239ac02b80a68f931c8c42487d308e2126a38dc1af08e2036c06780890d76122c2478f6b1e160a8405f87230e4a2124425871b0e761d9c3e687c90856001c3818f210a0e095472b825b01391f2615080c9019e0224221844508923d7472b850700ae3c8476b80a885df022402f83c908ea0fcc1778d0b062a392c7ab81b10f91392e1e482ef1a160c541f984750112017c0d787c9817e1c9c41c87c30e270f241e683d306c60dac8f092711f090bbe1778f571e1206c48e8847502f2022402f848b1ea20dac38987e10b623d62389c7c10f86212c41c87cd0e4e10ac05f84490536124e72985071e390bbe23a83c90112017c0d78713062a124c05f872710721f0c39188490fa6033c1f9847500be1ae417783cc8e27122c0d780db019e0fcc23a808900be1aec8c180bf053a0a843898f0106d6141c12a83cd1c96096c3e4844925760af28f6c4491aed460e02f87250e4e212c41c873b0f860f340d78179011200441b5817f06261c4a285d1d10572142a0bcc17923063a7e35c821b1d3d47ae1b1836b23c23df28c5c2b708ea18c42d5918aa3d3342c8e84f1189060f2402f8f1106c60dac8f092711eb60f4a8f0c6b9088302542204f118906017c1e683d507ee16d4788518b87a61efe3df88490fa6126a8c1c17922cb12448e85161891a3dba8acc06b055203727ccce5f0a0e3c92685c66d0cca342a7cac3ff09293dde04a86b908820de4013843d0d920aa406e80f722d13d967988f6a9ec30adc8f44eb58cda199415686311e62173a3a7c74f039904fe02f8eb5020604fc0ae8f9285ef0aa417b4eb59ef2139475a4e93835e02247494e4f80be18c42d58e4f1f153d6e1fb8f7e9e73032406d82ce9a170ab46854f3780be3cd41e683d507ee16ac3188f929e6b12447c647359e42139439a4f33a5a60dac02f83cd07ee3c9a74dc05f1e16139474d8103027e05747884f318d961ae4363848d1e5f15d42b44f1787ee3e4a76cc72710721d7c39188490e1e) (q (ReplayFast.packedGroup 6 0x3c947808e9d08e603c474941798d961b242358f3b0626142c96682f5259d01f608380d7018a034406586bb085e141c12c801d0aae05e403e4557820a0654708442f820e07041b983c9085e1c5c1898557018a03440a592008e2f1b1c36585710d721aec7528c5d1b960d24659442f83821b2c06c80d70c620f2406280d10d9211ac21783130aae052c1ee80848aaf1b1c3658571020a1ae435d8e351965142e35c86bb182e303c2128c0a885f1b1c36585710d723c947268ea523d90dce08380d923d1041e08391d082f305947374107820e05e435d8093054e09640128ed6848b498c04e4107820e47441b98ec5036610bc1228e9486e706bc0d683731d460916272850a83234a5c10f4107820e47420c6c465081e0202083c191020a1b2c36482ad020e06347628ecb1c2e3aec74a8ecd00ce03e417a8245091e037404787170aad041e0c886cb0d721b1c399824500da0f242478f2f055a1b2c35c86c9020e03e406e808f08d61cd47a88eb31ea61cbc72947358d721aec18988f3122a24844888eff084a0bd47864107820a1ae435d8e1b1c2a388c71a81068e670ab408286cb0d721b2470e8f1d1e463c0474e806701f20bd4122848f01ba023c48288ff0e2f11ac21288fc848b1994337850b09e906468e882ad00d210a408286cb0d8e1b240c8818d1d96385c76680f901e2091468580dd09ca023c2ab857108d610944b34191832205e468586c70d9613942b883c9055a01a408286bb0e2e38d475980f90626246406e47178d8e1b2c2728571055a01a408286b90e2e0c4c71180f91322037238bc6b90d7632ca389c0f11ef91b9e0788f528beb04140788e3083233c8c2fa8f2d08fe3c040318ebd085248f40c886e68df7059403e41919e5a11fc78080630e4e20e43e186fb09ca064479046fb8e5220ac4008f2d08fe3ca42868ebe8dcf02fc0788f2483230dac0c88f25079e0fbc79345f59e4a0ab40828e1d01f23af4791806908521b2c35c86c701e2091477c80dd0ae23ca42868990885310a414e829b1e1110a62148f1c848b123c92a849108e248f405f872310921f4c2fa8245031a3b147658ecd027e109424c424588e2123c92a80bf0e4a212c3b3873b0e4621243e9849101920ab4167825b048a0c4c7a98f4f1eb20fc424d4245848a003c0ea817f1e1a143478945f58e5220ac40084711e463af4794850d0aa9142e2488d0a820b142c082437188e211ec7b08f4e820b0414948421b81164902082c10523a1064679685b51e010416082821b06e2064409f45578d961ae43648091011e0254723846b0e5e3b2a214c2a11e010646082821b03220dc68fe8ec48323041410d837108520644082821b0bea155c7b091fd1d91155e35c84290322342c8ca85f5055a18c42d58557053a022c082821b00be3ad421785f1017e1c8c42487d30dce3c347c1840b1df91b9e2148105031a1abe212916a8beb10a40c883c90e9a342a214c105043603b41b8d1fd1d9906460828491085e123c245847101aa033c2ab829d0116086c02f86b90d7602fc39388390e6610a42fa83711d9a083c0c88eab01fa042c73e8e868beb041410d86b90d763b240c8802f24190dc6082821b00be1ae435d83711d96083c0c88ea901fa042c73e8e828853155c045829d020a1244217847100be02fc392884b0df6123c24580cf085217d478786af1ef910a60458105031a086c02f86b90d763b247858f6b0322075421480fd0216005401d8e808beb0414248842f091611c4067821b0d721aec1b88ecb1e1a083c0c88ea901fa383a2abc1050436155c96991fd1d79156e90f870e8aaf1b9c156810504361ae42ab8d0b0c6201b41e491950b563b5c9448f251e023cac04684730542102c798842f1df9155e37382ad020a033c2458491091e17d42ab855b085e0a8435746e781c203b47cc46af811a11c402f80bf0e4e20e43e183710f92493a2abc10504361ae435d8ec90aae3c822fac10504361ae435d8ebb0aae3c022adc10504361ae435d8ecb1e46155e926819086e304140c6842506e110be0d981b71d5e083c7674371811a0fcc02f8315817e39d439142f79e464b44777410581d204120bcc491091e3ab209fcc8b1841041e18982f5181d0416948821b020e0aa4082847102f204fc0bc847108f6120435c8f871efa3ddc2b4417988e21ae423a847908e617c476385691ec23ddc7b54105834a041c154821b0d760d74082413f84524742082c10505ee041c15492d302f2022402f831504520dc405f872710721ccc7a9813f1e4a1ae435d85f4862b45842178f250aae3d4c18a86b90d760c4c3748cbc8aaf3e34217c48f1edd04161ab82f7020e0aa496981790112086c02f86b9020a156c73680bf0e4a1c9c42588390f9a1f0c7a9842f0ed622942b48f770aae3d6c1b587171e6d10be044805f020e4b4c15482f7020a156c736842f017d156e02f86311e4a16ac7a991eb1f160a741fc925c820b0bdc08392d30112017c08286af1cda02fc7a9872510961f3417b86af020e4b4c0bc80890ab622942448f350e2e3df2357c4911f0d041617b810725a605e402f81051cda3d4c044805f017e0bdc217c1790d721aec21785f5862632f43748f8c820b022435c86af0d76122c7be8f531c1a3c941b5829d062602fc65c8cbd0e4a17bc2fa86e710961cec3e6810502fd) (ReplayFast.packedGroup 6 0xba634182e885db1a0c17644cd8d021332265c6810995132634084c885cf1a0c173424b8116092a352c67d0d491bae35886ea862f1adc18b45178d6a145a289c6b50a250c7635b831c86371adc18d43198d6e0c62263c681098d1bb635886ec8de31ac437845958cfe16522cbc67f0b2d20163429174892701a42494803908220da3cbc8410f2d2006420880a8ed721443b5437590a20dd23a2c8510e891bf641c86fc8fd720e440c47cb90721faa3acc8390eb10d3e424834e8f6f21243e547b58f6e1ed23d2c7b70f491e463db87908ef31edc3bc474b8f6e1d2a3fcc8050ff11f9640287e48fa320143e84749900a1d223fac83110491fc641888128f9f20c43e747ed9062203232cc85d0cb11eb642e881e894b1eb425247df8f5a20ba3eec7ad10391f363d687f08f931eb43ee47c3900620b23dcc80310350b7641582dc8f5720ac400478590561fb23a8c82b0ea11d5e42587568d8b2164362477590ae1b123b5c84f0d891d9e42a86c48e0b214c362465990661962252c7df09490dd63dc837485bb1e1416e40158e0a0052380c70100291bf637e80148ec70c4c0d7829d06990bbe03182ee8ebf03d402592288eb701ac90647558d064a9a3a6c69b23951cee04991aa8e6b024c8d34733812646a213bc09304ed10e604a8438815b023c05640a9811e02a22d1c6870b4510ee04a843a887f025421f422580d60892111c06b0445089e035822684b3024c12c425181260942129c09304a50956049825484af024c12b432f8d760cba26ac68909a914b635c852c8a5f1ae429745318d7214c2295c6b90a550f8e03683e2829f01a40a7407f80ce01fa042c0670109029e04780a6814b023c05240ab811e02aa2d0c6870b4116a634385a88b4b1a1c2d245a78d0e169a26dc68909b5135e34484d689a71a2426944d98d121362040c06701011aae34286aa866b1aec19a43318d760cc2196c6bb06591cbe048913c831702440c54189812206220c7c091031d14ce35c85328e5710742844105820a4a0a394c6990d511c9e02791628e4b04147164723820a389a38bc1051c451c4e0828e388df720c43ba46e78dee15aa372c619050d1abe0ca8193200119760d7806305ea4b222fac569095e14c22f8c8030f55143e1508063035e1fd428791f88aaf0a840d7831323f20d44287c75f10721e9a285d0c105ea424a284c35700f9141e02791968927013437d4429820a388203ec0bf00f9083e0fb914e817f083c332866f23fa06f4277407d817e3b2c03e92d3127e0dcc764847b1d8a3af414e923d1d9a3b441f8806506e306a407892d68493052c27840bfa52202fc8e8422987ba13c205fc42900fa0aa424883730c6216ac05f8f5106e23d4c3738f4f0a163d6205fc07d055210a424886310b560dcc969923d035e02fc7918f7d0e263dac7c1829d00ca11d41f882f8817f06bc03e82a90852124431885ab06e64b4c91e849301f20b3c28783130be202fc14e825b06e6141c07c82a90c6216ac03580f101c6142411485f500960dac0e98081258e0f943b792df079d02fe189829d04b6141c0d780bf0e4a212c39d876704924b1c007800503a605fc21282450aae17d6779827f1cbd17c61b984910d76018403288691d4e07048ac455786260a7428381af017e1c8c392884910961f4c39d876704924b1c00786af02fd143e28392d31e4a3cac79080f10a170fc4032836b0f7e0f3a284c0f101c6397a283c47b1e05124e0828e1d0bea38c47158e39053a11cc032836b07e24972217c0bf0e5220ac40085548853474403e8ead06e7123c7b042f7856618c20c8c067009e02020c6c50f0a1245420bcc22b23e904fe04986cd0d921aec911825480fb1b1c03e928e820f1ca405f407d8d76041c06580d7034601f47628ecb1d76023403182a1027e24fc76992d10a0e095423f8eb91c8e096c020817901c609120bcc4491d9904fe75d82a100c63b2c04681a301b2035c06586bb0c623b4476685ab08e604fc968850704b23ae472381cf045e05e209fcecb1d9a11cc06b80d90c6216ac7688d0b011a3aec0828e1703460634073813f1c8d063675e81d50542018c0828e170dca02fc11787271d863ae441c804f232e1d7c0b4821f05ea3a520bcc0e70c3d01f68e8807d1e123d440828e2306e6041c06280d701a2032c365865d0cda1b2435d8f531eb205e411f92d10a0e09642498ee30b4611ac00e8449045e0204569840f0b223d320bcc07d1ea23d4c239810701ae036431885ab1eb23c2447a8063020a388c1b98089034610a4373861f045e3b8c02783dd22c504fe02580c501a2032c36586c9031901f68e883730112041c0d180d901ae18c42d5807d1e1a3e0c03182a1027e3aa417a817905ee08bc91f8a8882f30bd408182a100c607540c8413f9efa0f240d181c10e2617c405f872310921f4c24d84071efd01f608380d901ae18c41b980c501a2032c08286cb0d921aec03e81790a0e0964235801d027e10bc38b8e1a885f0bd4966413f827e05f4285417980fa041c1b98089018a034406581050d961b242148179085e0c4c2ab8e1b009606360c680a68aaf035c06c8631018a0344082855705ea3854025871787ba02022abc1d500c6035c06c86310b56068c36586b90d921aec2858c17181e087c23284270ec6015c401872b017e17d42079162885f))) (q (ReplayFast.packedGroup 6 0x46f64ca85f8a3631adc3b5514d8d6e45328b2d165214946ae06580cd06a600a40a7808f124e059c8b280912149249e047809111e723cc493519d8d2246728d4c79d0f29250619e8940a34f46c443051a5a32e0bfa80cc7912031467617f86a7232f1c2c4234941869225028c6c2d522f1462e04a8091230712bc29842bd807201cc96582bca2eb1a4416c82e910ba0bfa8b8c1291189458e0cd81932041414e4018860921b3c8c26348af915e243280cc8470d49249e829819b203123ce0c981951ff522be479813b111a23148b1892705a6023c049869505fe1e543cb87890f660b9c1b081eb03e20aec14288aea2cb065481951638686249a8b0c2af03c2088a8afc2a91fc9456e35886070c3a47628a6c6070486213493c8316a287079c0f48678a27b19e40f49188a127022c14988a29fcb07641114f998b6a0f4a7cbc43b08823e562a38ecc9f2708f48644f8f854206dc92f4f8d82ba050a7c5c1bb065206227c3c2a704e2076c1284f8590b620ea7c1d14d0d493dde0348f769f0315ec2cd4f7f889211147fe4f7d9d0e0f327bcd00502ba3fb2355c3050d553dde03684f28ab711d41f983038ab60f4a17dc2fb0c960c0a1bec5f306f93dce02c81349ee317141114f6f81260ac406e4327864e0d527b5c0ff02063fba7b4c061241d3d960e9826325813d86050828a9ebb120c2d683ce9eb7036c0648223003a0202798c4871e613d66194873285070a0c7abc0f701513d4e8d687b29ea30d2489c914123753d36053828a9e7715243714f378a92134a09cc10b031104ce09c801b02653cd61d585a09e6712a43cc4f2785620d6a4e4c4a909a5219643289c90de63c9a798c37f07c53cbe3a581a09e5b183c32043c78c1e1b8a1dec3bd003e0f1a795c6f30dc53ca61bc83be9e4f219440289c89e4b0b4c3c882e69e471f943ba4f218a8a12a426a4f1d8c063ad278bc4a909b13c5619f831a9e270ed426c49a98c0e17ee42687ad0bf5219643289a89e230ebc4e6c4a709ad219643289858dee15d2432c6dd0da626143fc8865139a1a3431b856d0c3615443754f0f85a60d0c17f4f0d8ece1fd42fe4f0b8a923c2625384d49e071eb43b84f01876a169a77fc79f235a146277ec5510a593be619d832e9de70e2c2694eef875e4692775c2d105d13b8e2c280349db31b7c36a8636908b1f9442286a69daf1a343534ed3875611ba768c5850b0600d2767c4a90a553b36257852c9ccb0b2c7324ecb866e1b8a756c5371d593b2609481a09d8f1de413649958fea1d9a4c2c089011a14d42a18549132a3ab44c24ec5863a3afe93c87428c8b1b1432286a69d7b213416a927906393aee16a831c9d73076c1294eb5811a022c7574eb3a2b61a9a757c57b0bf93ab625085169d570ac419492a28f8f018c3e3925b2406497c00582189d53023423f834e9d4f006c1024ea58a8e14c2751c057014d3a7e21e844106f245a274ec36b07f23a6e1e7855b8ab601d274ac29706be0d32749c6870415010e226804304893a3601f83ed079e3a1e2ad80729d07012c0534e818aca12bc2954e7d837204440c445738a4a1cba2b6c5730da615b273ac1b902ce053a737c67903be00d42c1820c9cdb06cc17a813c9cd712bc2a1855d0a55399e0ba814e9cbf039c02184510139395e92b873686fb09741be4e538c661b8a2e0c5bb0b8219e21c0c383070219e2727c54b08c9393690282188cbb0bd432e9209042d142e28590e89c97129c2694e479552092a71cd19f041538d623b834e9c671e2c1754e3185560b3a716c40900e638ae38c87c90935389e0e0814e9c47066c80f4c21809a3082710c1690a0d387615682ce9c3715343714e198386382a3acc1d3048e1d640ff4e17894e1e6270ac3650799384602e83be9c1f16ac1f14e0d8432004c1e74e0b857245c2704c2d5062d375e17387890f620d82685c1df041534168bf8700997b0ddc1df4cb780660f0264ec6df0daa190264bc2950b5e322e8c6821898c70b840974c2182d648a2607c86900ed302e94280749343123c1bb83e292cf06b4434493f8cb21e1a48cc109029d24560d681032501242e2bc914e8513123c06e428585121b7c14248ffa2f6166a3bec37707850df614981d30efa091a1bdc37d06f619e247ac2b906b5229603888698e1e48dc940485d8f261e1a0fec1fd0eb31d643b44859809a48a242bc76122fe051242ac167025d214e922814490a349641e7484f82060512425c1b12421091604382448c3f018c30f48498d6249b237cc0650df121060d3923289db13b4277455780c6155a41cc08b258d20de0768f94906711dc24d4831852e3862218c08d086120be358926a905b1ac48a146ad8d0a1ab2415c6bb233920960d38e08903f11d448542bd810e0af240ec29b24d1206e35b927a90331adc94d481380b20812406c6b12379202e2048fe480eb017c03a407180be01c2039c05f00e501de02f80768bff1acc2ff45fb8d6617ea2fec6b30bf917e635985f88bef1acc2fb45158d6a14522ccc67f0b31166e33f859a842f018c10b409d810e0272123c08b048d05fe044817e87a301941e843cf80ca0f3a216c08d08590f3603283cc87ab01941ea43d380ca0f4a10fc063043d08660318218843b018c10e414580c205120a0c0610281050e0308142827b018409e442b811a10aa175c68305d5) (q (ReplayFast.packedGroup 6 0x134a9a4c6dd0c02239430788df1d6a209c3e8808d010e1844465934708b20e5c468838b13914d1e308854111954d161548226a68700bc00d820aa6830cbc19a83370e754cfe0ec8224a67b00341e64e9b8cea173a37cce9b0df118fe0ea863ea677016409b5339872e3e028c7c54909a9415682a918ea66f4624138882a901741547f4880b1fd541ee5dd81291a79415683d90548a4b04642924e0b80ce03d470553358812126a999d20902853a0e07a8e82a6630134084816502614cbe5b4839716b54cb6254852ca65706f409c53298cf20dec993c58900694c961b3844508551cd60f087348737450c12c404980920ff42c8839aa64712242938568902f184c1674815803e04ba3f5c69d0b91163e0df835a816311d42d8858f03a217a440b88150fd61d5c90f922b0fae0f3c10c8007016207fc3068496a64309d498fc05701494c761fd845101ce11d494d925b0fae125298dd25b07994c063048594a4d31a3c2bc92690d494bee16991508d7b15e42ea86a5107a202441a86bd0b294a5e2da9296a53f074494f52e9823a3c2a816c52703150c7e32d84f484ef0c7c13b487b834e21ea7d8c2050b4d3ea6043808d2059034697d80d090f703bc7b440ff834e03fc94040d1a60203420abc54708d503467d4806d00ce3f8c033806d00d23ec40ab811d01a2008c0b6819310f63edc97484f2a63319cc26c53178a9a136a98ac087052a0394396531380da01ac34e85ce84cf1a7427a409d84ce0272988c72d0f921262987c24322694c3603680690ce6199c27a530b8f220bb2984c66b09e94c1e3529303a38a0ba297ec34f1ed21c3c0018070a5f701b4033907b231e4bec1f78fe8a0f70fdc83d52fb80da019c8c78feaa0f70fcc1fc91329f530f947d4907b25fa1bdc98183f307da0fdc2ba92fb224d4c160ea861ea6074bf4980c06d20a9499614d9264a5fb41ec7d483e500da019c9808fe31fc20fec97e8fd8a603019c1f293011fce0f9c97e8fdca603019c1f283ef07d23f6c97ec6f725f94bfe7c28b8ea5fb15d497dc027002e13442a583bea53f08ac94f52ed894e3cda974c55d0315483e80c91f88e57009c00b86890d0e0f0a392c72b0e4944c69078518a0f744c435489b11f9e269c2ed907aa2634bb47d4512f8a9a392a842c64b05d141ee35489b111b226dc5c78901107a1e248fc5055a0aa10242059130a0ab44b4206912e9f5741540ca8ffe9f533eac033806d20f63ea27d5d0851f553eb697489a29f57019c7d683ef1f553eb60338faca5f31f1492d917f24be002494052f78b02168a97ac6730cce13c2979c2a11e313f3e34e8fcea10b0fe41fb9084a0fb1e24176507ba0fa103483d45d18ba2199c2e652f18a9a3c22977c3ed21ed4bb60118017026d4bae0cd819320390f1e34383c69e27153478952e98d3a4a92973c68d0dd51f063e0842aa5bb0cfc8e352d386d610aa908c1ad24214b4641e92cf8f120b9a7d2c1f70ea93e767ce8f9b032a3e927cec19b03263e72966d0f31f953a6e00980051d354b2e22183c4a593183c2d050f387e60ffc87952c78e1e487c1e652bb8c2e1b8a6ebc2d31bad3a361b28e8c927f24fc17352b9a4020b9a354c69b0d514ade34d8fcf80da01a425384f09f5f3f3c0ad8faea567054c7d7504982b2057c824485790ae087a958c343101a4abe1b087b510cd4ab607f8f68919f09c4167486f919e21ba954c7e70a314a9e118822d215d4a96036806b254716042e749418db62502950c7150f8a0fcc1e6800700e53a560d48e94a53f0a5430f46f98df2086294ec337065d4a6e1b283e907994a660e8929785460862605cc0b0fad4a5602580f500fd4a468be83e2a51f123c1f1528986f210e2292c52523a54a0e8e48ee6a4ff14340bf4e99836e0a9474c484f835a213a93ec061036a228a31fc29b043d18ee31d86d10c7d49ee0d98144a4ef151c21a8e80a4e703d4040476f848e1dbc3ef8628a4e319e4937c48b24db0e1c21d526b8ece1fd42fb4a45a4d604840948a44a4d727f40918bd690df21dc094886e919f048c09088cea4d320f44048594a4bb182492e5263872a49862bd8594a09f1924325904ea4bb0e4c2f085948d471a3435152598b021682794c5a30b42017479452578c1a026c22dc7670f9e116a92ac8070f5a17da1d0c3a1076600d2929c60b03e60b04137525180ae02b2927c68323dd493685b90c10be6432a925c215219149262c0924787ba173a91fc039048948f608e82ea9c9b393403a523380563b9a913c2bb04dd47b62a591eca447186c3765051a0a206547fc51ed8c2247b290ec2e9241f1e4442386a6a41b150429d89629d27023c00c80930056082c14649279212249c1898e92a40b165c900c7ed0f1947f6169812105d147e616982e884531a7411451f7a35a1d528fac1951fe13cbe79786c49d27023c0488e93124d47be3c58754a3db0254047846aa3d715ec2cb490992120654484808f0126064c7fa51e9819a032c04a835d00f9411e04a80910a8a411a8d5c4250bf9413e26482e90fcf1e443f35047895214c2806c02b04093a4e74982f5208e066c806504d82fa4292749c08f012241340cd901292833a4c14647a18fea1e82484c08f0126024480a819b209d23de3fa85f8915f46ac457894112120cfc47b4e9d88f63a728ecc28d23a300648e5c02b0415) (ReplayFast.packedGroup 6 0xb5477f831ca13b1b143b387a50fea4272950c69b0cf14886910863b1f0e168a910c6d50c6a0acc910828ea4ff04a41765273a6860a3a4a3c0d1128d495e5eb8bdb249719fc8f4523f8d0647a2890c6850dc6450c1398259056618e288fc1e1055e0962871c01d0036096406b8188a1af031c0628259005e0622867c687219b1b8c1398640a143042c09b4ec583b6082a75ec2a70c811d1e0bc85290a8e10d421b86b9012a0cdc0c3824f0dc61d1c745d2691c2700d44bcc46f00ba0b3414747478cb6428233dce8b1d0a39ec7398e1308ee039c0db82a1247d05e629481770a8e10d435c823f012a107412d809704f209d422f827b014602847c581790d9e19ec9348e770b4e15dc333858107360a4415982af1d7a3b143a38979195a36a46d78c5119ee18741a4911f219a438c89081c701e211dc10a91f28e8f3b243a387430fea49e42ff8ebb198218746634ec59d8a36aa75ecb9b17e22fbc5fa8b8b0c3a20643d085fe9cef3a443418e771d8a1acc7648f2f0e86180c93c8ebb197d3a465f6904524ae2fc233dc9ab11b225ec3598f2f0c06492c4d14179812a05dc35c823f083a096c371867b0d0e433c93490d702f239de6568da71cee36aa0bcc1770d0e433c09481789cef180c75e41799f1649cc06b829105660abc09c8e911ce639c47458e851cf639dc2428063036e03cc0bc52739f16096406e802f03c2068c09b8e731ce23a2c7428e7b1cee018c15080f108ee05e61af81789d8b3b1466150d797da411486b8bf0a4d309340c280dca19f268c4d588d912f6180c8674f8b85623e2c0dd802301b9498e5eb8bdb208a495e33f90d6a4974c342d351e98d66435e30190d6a1bb4c3401a50db8992436632b82e89d7b1adc75e50d78af63c32762c12905aa3b140d050cf8d663cbe34081291e5d428e358868d1d654286034806d09e9427e159863aa13b17f432a857b063a2e7284ccb9f1e2a30125d7cbaf0c062eaa822c6b70d662e7a2fdc6b30bf5410e0dc84f4a0630c1c7a4502f8d621acc60250258a82495a7a8c6951ea1399e0e08e66a04703b499a4f9789163e5a80fc5d524d1250636b8940a02b03b495050138bba492a7c7c0631f1d3f0e23b85588ab703b42ad465d8542197264bc233192d3ece33a93409c17180c99c409d811e382a020c04101393ea603193149f3306c493f4f818c06498a7b8c4831f313b1e37b86409d6b18443204839853a20e2419c0f1106520c60778830905b19f44164e7588e64c924e4c1bd264526ee0de902c933303dc99049958c063e02469c2b71ee1232e1a1880c917b070c47a48b1822239d2292c1bd0a4909de15882768ee3012c9394573837a15ca2e6c6bb23d1083605380570b9902b610688cb0a8222c2055c6130c2202b406480aa815b184c308843b003e02b212bc283116602a2106c20d0ee2021c04686130c1e232c12b82072051095e307861304ad22de21e843b09520de426c47718ee20834043808b1196184c307820704ae4092459c01d003e1dde12980db08751dc646586130e6a1dc445884431166036c159843b06fe1dda459c7351162110c12980330876122c24387778d661804046808b0ba22194469857d0bf90836465820d116e22cc07a80c70c2622c4221860f015e0004046808b24a202b400e805504a6436c85690d71f8643643bb83ff181620ca45bc8cb1162110c45980c90876007c30980ac916722c422186130155221629686772311095e12b877783ee07c445b477191621b74300808d010e022c45e860f137607e413687770fa211641c583971c96261a319c08901163aea2e6c01f00a63c5c21f4283818e032412980330875083646588b10dba1804044808d010e022c2a8820d117a183c4dd81f904da1dcc3b88777235a1fcc3e8851508b226641c58397130e12a44ca420d919615443418601010e022c359820d0b9a0a0c0f586c51d8e22ca141c08d0116021c817860f1162184c22190ad0c660a0c86e804b1f8608ec12b4633811602348568087205e183c45886130886433c44280f50c652216043808b011a40bc054804b0c673f0c11b82568b9b0834465860f0c26023404387350b9a031c129801d03b618cc07b90431f5240a411782568c67183c04680870c663ea44e490288c6722c422180ac8b9b232c3098735041a183c44285cd040e3ad22e6c089010e023480f81bd0e6a3ea431982a72086411412985af004a07a44328703091a173275ac087011a40a47d4860f139340c41158256916b124415980dc910b22c422180aa84af22740fc8884841b232c30786831162184c35984430dbe1804057800d000202dc044808d010e022c244843b087a00cc00f8379070e0dfc293820d04ae405484c909f214202a414180f5214642747d983e7046e01d4387921f079e15f478642578112021c39a825704a6031c15882b301520cbc811901d202619ac2da85d310c922ce45886dd0c02022404680870c26183c45b8eb5104e1f443fc84590a2a0e2c1cb88b5139222ca45ec61311794d1e335832c932b136408e82ec92df20fc352496983b23b9a469c683132922c630788b10c2225a2458c6110c261804043808b116207e44b7826d1e063ad2468c55d0ad5232e36e86010112023404386110c1e239446588df1d6a209c3e887f9268e11641c5839711a24d244698517093e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c11f841d208a164c8f48cb51972369a65ad0450b26107411f868323d232d420e823f0d0647a48da8cb9197d32d684c911f232a08fc20e8d9f196a374c09485190f1a1fd42e885ff1b99164e2c98dab1973152c3734593a08a32e484c911f047e341c2c94ccb867e2e3c8d98e088b27107409491b509421ad48ca8cd919ae332c2c9883d171e17542e88cd08b271a0c3c486ef0ed6164c93f4d078de6341a8dac17d1d5a46d475d4d07a13218da65cc23f197236846ed81291a0d427628c91c5171d341e16a82e90f0e49e4704833f1a0d426624582b326d50c6e18f8179063641165ce825901b62f8e2208b9f870e0de42d04b9d83d2076c2d1431b847e10749318681208a2e7c8f48b9d17c62ff40be8ead0ff61e9418d833f17552e7e5cf8be726de05f43fd87a521322eba822c681208a21343f9936f23d242745ce817d17c54dbe5cf8be702fa3ab29b6c48b0c6d4dae12c8033088139ce7398860a6d313dc6a95367868631fa9adc6730cce13aa867c34323f246e437648278d2618742ff88270fea0cec867482789421acc2be86930bfe208c41388030ff20b449ad8eaca6cb0eac92c5363837204440c550db8d4e20f43c486ef21b54d8632a82eb099607ac1c585a6a6bb3bac94e47478d621d1a4b7c96f104542163b58705107a46b484286a4a6b705dc94e53559e46132a99ccee70ba1422634d84eaa10f1a642e45075a11241d43749086a24315f4786431f82f20c7c245901320fb1b4c31b5067a0fa20f282fc03505c2415625986788e5f1a6c27586770e5e419a809c48b0866036406a86e70c764654809824d05c2419c08884f2a02709d4237838b04e20aec35d83371e56093c1269195012a107401a818b0772016c1d6805120aa417c1ad8683049e093411f8095083a4a7433586751dce0c1c2e4933923d236c48908add2026314a99cc68323d204a479a8de4a0bf344482f833b1b560d843d887890dde4aae955865706394aae09484caa0ab1aec19b8f2b047e0b945f892ab1017415440552aba3d22eea833c35b2539390e259811a863f05e435d823f083a1104018801f070a0e1c1bc8137063e419c15d827504e23a7c2d392ab0da61b6472193390d064d5419d83250cf20c1c345935b23d2369c0949050a6b734446f783610f5e44fc37693598c3618da9aac4410062007c09b823f083a4d64183868326aa47a49ad8da6a6b3344482fd05f1b554ce611f9338a0bf37845798def18da04a40fb834320bd390e2208385070e1aec8ca8e43064a19e434c82f70c6d390e127824d253a19ac7738e430c6d4aae220837904ea11ba833c17908820de41c385a1049e05e4220801f0416419a838c5e125fd419e20e8179232a110401383850062007c09b831f066e41c41478461012a093405080dd0dce093c126823f26ba3b9c18393350d06419c9ac8daaa0cf1a0c95591e915de04a48339063045641729afc0f306294aae955906720c641741158af2a55705bc955533585ca08fc99a535d837e4a7433584eaa6b737946348129068641a2838c6f30c810c7e0bc844106f20e1c35d823f083a05dc195831f04ea09c474f85a725421fde99c86830b4e08fc83887f726b347a46d347f7a0e21a0c11f91e91b863ab409487f7235a47e4634420f8bc6083a838c031003e04dc6d58307025237846f68af30bc641c299cc41d26714a862208387070a1a149505357a3d2343218fc17908820de41c3824f066e0c7c14785a1269d4d5633d86031a194d4e23793518da619029a7d34d08813cae3428f2aa69b007c105431f82f21104018818b03720cac1c38385066e1aec8ca8461063d4d2e34191e91b4e3b243a187f31d5a370a18fc31f0d9e19e431d869d05ed4d2632d86e2a68308fc18f86f70de64ce6172933597e247a45f6431f863e1b8a992c02501a609620bcc54702f23b327c2cf850d4d17fe2be861d0bfd4c8e19f8ccca643076c2d3530d84b2034c01a45938b26132a981c3ad08dd48fe3c882e8a24326248908db4a4430b4c0949303227144868398034a19f218c3765073877241be10185a69f170eac20a41799c2605e279ad06920e61ba48374e73907e2e3a709c6f71ce5030e06180a11c253a2e40188229ce7151c2b842e58cfa1a045ee417982ee08fc20e817905ca1b542fe8e7d1ce63a2c3798f35195a36bc67b8ebb067e1e7440d87b103d60d8415d828e9e6b04a49868129198a331c79a883d0f123e2a79ac68d0d4e13dc64f916d1e693e2e8fc8c109d17107411f8e7317522fc45cd823f0de62fd45f9833f0d1a0c6c3d288670dda18745f78581244139ce74886831d1647a465f8e731b4d3a2e6d58cc31ce704a498645fd8a8e10dc04a85fd1ce60344769894c9ce7093c0c38547006a0ee423745fd849e061c36a8547086a10dc11f8095083a17f474549a383d60bb23a3c76b107a2e3a33dc6b30d0647a43828f0d1b4e46b432a831c8bfb26ac46c923f13450b960bc85470d721d1c86782e4863b04a417442e5812a10d486b8f8b0a8e1ae420e8e73047e3a44237838b21c6428488f90d71cfa05dc11f844304b63ad413986e3060e05bc914867b25562914301857b0bfa208c41488010f4a26540fb82e5063a2a92739c6b90a8e14a434d91208cf738f473980630cf53c363598f0ca62b0cfc40d46a38d621dac41e86a2a61b) (q (ReplayFast.packedGroup 6 0x17fe20e935304e24bdc6c08129047e361c2ff8823235a47e4622505ba0b6065480540b1847e107405890618c0a268e34081291e1a194c8da40b1849e1b4c99a90210d0e4d2c11f9045083a36144d182710c6a45842d185a90ce615dc1c3852d08760ca48be805b0d023c346c081291b0e187483a908320ca418483f85dd0bb602c2810c5810b461684101837922fa10ea4d1cd8102520cdc3478d870c3a17fc41188290fea46b43a588630dda0cec81081771d92025c4d1828ea69f05dc7665339883a02bc822823f049a093c866868726964ce49a75353a6822e7c21d534f815e43343438bc726971bdc2a18ecaa683122c31e53398c0a1a0489085fb17de186c99c5335896e061c29653258baa1a92986c397203d193e3c787910fca1b1432784caa557182480f526b97922fe48908bf6a19b08fc0579045083a4334257926b2556492c6b88dbf0c124c348448dbca61b1a0c358876b107a1a3435285d509d61a746dc52ab8d0635b46d991211b9a36c2935c4af219a1a0c126823f015e411420e926b249613ac279866b0cb6163c94e85211d961bdc6f786b11b060e5c30486c50eea1e443f292aaa613436426552a1a4964a841cb860902521a0c26687e50eea1ac486d8e02a543498c6cb526b895e4334126823f015e411420e84eb09e619ac32d869d0b1e4a742908ecb0dee35fc6f086832242377a931c12921b546ce3418eb2a24318148904f239e46133286dd04f21b543360579045219a1bdc2a18ecb0cc2437632d84eaa19b1074057823f24ae1a048228bf1203a410c8f4861b0aee15f43f58bf6a03b40742fd504586fe121c21d5043a03a3c32810c52d0cee4a7280ec60524962f22809cbfb2496300a75fc41100a210624bcc48b0c6102be0578979232a0cdc75f901282f3025424582b902f1404e80988f506b60b2c31d501ba41616a2809c0af066e25e48ca832d066219dc1708e7703153afe06c8441070a39de75f8e769b4b313c1a18da49f2b05dc28a4f618c36164a75fc1bb037e4c248c44e77865a0cc433590429c2700c41708441065a036c1ad497d8376062a4a6c0d1129925e60578547066e22140c2897901a625f44c3c35b065925f619b8547110a01b40348529261125e604a80af086a151c19b8885030a061c21b891f9cca05e43fb828703ba0cb415c863a922f1acc2bd860311cb45ec2cb48df85a64b42435c2b90c791fde732803501460a2a2c9c6b30af6180c93541799cca3d8406e40af815e21ac822886b02f202bc472823f083a164c3fb486b90d6151c35c8179015e237c34386f72199237e46d897d0112021c46f891691cb022404388e5130e247c46fcec91d7e18ca435ce1302f202bc20e823f0112021c73b47f7a496237a057ccb9015d17f6931844088c3160422ec69d0cf102be3fb86d326da1fdc22e84610bfa02bc22083870b4e09c49a947f7815e17f48098441070e0de499240af8fee17f48ca817910d602bc00680b70112021c221846108ba4074810901b07ce21b624b931b0fad21ae2fe83370d7605e40448087047e1074795886d26691fde2fe886b0bfa25e436987f700623a469b684408fef25e423085fd1d220cac013824f0d7605e40448095031600d406c8f9504e24a841c3845d047e10743fb4f9581b2093c19b934f051d25e62fe8027232a0cdc12686bb02f20224043823f012a1074809844101ba0e140dc934110db4d2c4d6486b818a4c322fec24f066e1aec04a84370a8e3e540c3886b0d0e1b8c2fe827908be028c86e85a68bfb17f47ca486b9f2a061c2a38435086e093c19b8179047e025420e886b006a49a4051897890d721ac925886c9d971aec7654af98bce176c57c427384e64d5c8d9936b232a153420e8e171e1213cc09781650ada08fc4058d532496353a9b8d0670d4d4dbe33e8f0d0aee16824a8c54d12a14d5e127809504e6009c9b5913704e6093c9ab536b8a9a0edc051846ea6c303641ad5357804e153404a879909a613541db8379006a042427653258b4e09e423750e3812a438c269530d831603240188440a4e70de42695263870e1682871c379006a042c26a4e918036007c665c18b01b21102474c67d0cfe2fea139c4a90a9a14b4474843521ae4c94139802f0306042c12c870309b20acc1da845f0c7a1b5493942738a9a1ae434484a90a5a23a404a843521c6447c0bb8437047e1074986879903d2076c8a18f010d16461413986f70de63a44341936123d24d5c65f8d4f1bc637946658ebb067e176c3d28ddf10ce488c2e84e91883a3a42139c4a90a9a14b447490e30f3210dc21a86890d72025498691430d16076c0f48f0102ee08fc20e86e30ae209cc9318e910d064d849258de526ae32fc19f8ebb0f4a18e44339222a6c337b46a98cc31d761e7c41f86a50bc23782931c69905ee18e2474c435086e08fc04a841d238a12a43cc92b70a9a23a44a8c3b509a523a6474895723d203444a8495781a2255a474c67d0d0623a28e2c187049e1534934803501420edc23751b58d661a043828f0d235a1f8c2bb9360a36700bc018825901b6110206ac33b05f9009e01380d4a31b1a1437a86e2a13313ac33987ea9d5f180c7574b098bc62c2218fc30d1db90c6e34a83430dd9035606a844082f305e418f85930635373634e84ea9a0f46dc7044cd18d6e32d6341918c8b27) (ReplayFast.packedGroup 6 0x1bdc5a85381a4d21bdc5b84fb18132030c0588fb0a6f303249bc53758d0220aa7d8c6810d663abc3628791025210748fc8fb10da6150c9ba938718d14dd634093749f633abc7d886b327024cbc04d9389a69e3cba997c6810d8a1e442b5932ea70f07e417653818d021acc36287910daa1bdc44281771e5e026c997c12905da07e46bf4fb1a65e3ec29bac82b165d3ec62b58eaf16a21a0435987750fca1b143c88fb0a65f1a043598eaf0eea1f9436287910dee2d447d8c12905d24cbc83a4eaf8c063ec204cc0b101321b0421d848b0eee1acc3408eaf0d8a1dd43bc9257a0fa49a436a92569d5f1b0421d848b20fa3aba360c033003e1b02934c0db01924c3292bc7d10d0e1aec20e86e30dee2f1c04d8459071616842d4926f03d6489e913863a9d5f2c8c3bb86870d661a0435d841d0ece1fd47578ecd0a520c8491184611639488e2be861d0bed3abe35d86e313531bdc58c47778c0e1814589409981864114058841d01321ddc36986e10a420cc48c4833b0cea4334340882b0d662ff45fd8b1b171a456c34a876b17ee217c911908690574d642c94777813202c435d841d0bf607f686686b30d021dd42c987d10c3607f41cb845901362c8412bc6f30c6d07f65e78ed91e550266061904501620c3c20e81fd0dc214841989189067619ac33a90cd04ae1ddc340809923d1095e359868117fa2c6c346876b22b6217c5fb82570dd907f605881fc8eef1a045e885ff0b26095e30d85c883fb107412b90cd061e17ec3bb8099872e15ec35986810eea1c142c987d110020a7c22c8e0b2602026c04c81d31eca178c0fe47778bf6107434085930c3618dc37b8bc68bf71b9c5f64257a19a1acc34091e90bf61b145e48b1b17da186c3bc809b0dee4dd413540c38162107411f87770186095c41586c30a8235ac9be8b4f178635b475781f910521de413482bb1d8d20ae29f825784ae02c43bb80c3047e495c341882b0d061cd411f9045083a26a292bc41d016208fc3bb80c304ae495a415cb611b7e35c46d9901303f220aa4d4c6b3249635b45ae9121135236c430d85d09e4b3c94362501da03a410c8f4861b0aee49ac8438bfaa027404c305860916ad404e5b9860d1b153ec6303860516a5095e058825727021ddc34080c3047e411420e901324d23ec29c0c2830de64de421d80331d7b3af41294fb196fa380c6cb8fb11bf14de637980db261b0b3c9a05269847e107493485430cf549a611f86bb083a49a479583231d9949a634091e921bb1b9c6f150138d0240bc8098e8b23d24074821926b0c3615dc8434fb183f21834415c6b10136147e8a5826c84af10740589045047e1ddc06188b3026e095c7d8812921ba1b842a1851f0a4219ec5b68d8309d637840fc809b0cd620ac7f850dd847e411435d841d1d9a14a419190dd09d6196c34e86e30dee360c6f08de716da182c98650dd8cf61bdc86e86e28cf7419433d4fb1883a411411f86810e6a1aec8178e8b23d22fb42a18ecd06463ec2745c6811d153ec68f4901d20862fb4935861b0aee1bdc9a485d28eef00bc01887769d172c7c5fc8bcd0c1a0e5c48fc09b0eea1f4422c40c39166030c01986c1870e0de47d840c388762e748be40b1a6f210d421b80b10a6a4cd419b80c3110a0614373853f066e02544bd891e82f305e431d40c3a70202c429a80c30d760cdc79586e71b59030e9c09379012a02c429a8337266a10dc12780c30d7e1b04373824f047e10d421b9335012a10746d7897b17aa36ac346803524d214b424f867318a241cc1698da70af63a2c75753818a7e02c29bdc53f1ad715046b553798d760cdc05885351e5610749bd853f26fa4e049bf86bb066e14d479586c30a8235ac6ba934b0cc61a1c1968d6d067615ec9bc86f7107a211c41087b50bee4e165408360a7070154053537b8162107411f86bb066e14d4795853f26fa4dec9c0c5411ae54dfe2a08ceca6fb15046b8537b8d760cdc29a8f2b0a8235ac6ba934b0d0e35b47578823107e4de68c88b8ea6ef46d41ad5375857618e29b9d20105d54dc60fb8aba901f203c40887910fca41d4175535d83ee2af29a9c2bb050d4d1e302860319e143363028603179102c619b80af016246d482290cd066e39de73b84eb26730d6c9a351b5818e036c165843b0516007c05350cd8cee14a419944c9899a13241c5865705d607ac2d44bad8c3a2eb2841c61d063541fe3ba864f05d21f9483ac6570995419630286031afd413e30286031b1917fe5e48bcb08a718742c940b1a19a1a1c9a580af08a602c48278dab049e4194229823f0bfd413e057824f219a114c0588687269608fc3699335204236ac2ffc41d0bfe1a0c20e8d6b224236a22ffc2e5178644845ec44538de6190413885a324de18da058d0cd0d0e4d2c0588ded015e433405885ff0d0e4d2c2298ecb0a42413a830c79305f9413e12790650c820aec68881291bde379c579868d0bba1a9441e88470f121ed49ae833b06c126ae094904f26e1114e05790cd0162114c2ff4745812a0e842d085a9070e080c01a4453849e1b4c343934b1b064cd482280951d9a05dc29489ab1bde1ac4346845326d20e8427586670b41114e09491b30d4e20f43a286ef0342114c26645ff8d0e4d2c5f840b1a19a1a1c9a580af267202c42ff841d047e4182832d02125ee00c413893410875))) (q (ReplayFast.packedGroup 6 0x7e42bd868d25ca453a9d4d20105d94b566d5868325aa2d6c35885470c0e1d9c3f693b71b6a07e448b8995071610049d48d42a76f1a0c35886070e0a20fc34686a525cb369c2f18adaa5ab4b546d38dad16b607e434686a7107a1e240ce82eca5ab1ac497293b71b6636f430592d4a76f4b943038dad26eb1ac496a52e58d622d745b08b630c064b5634691b29f174b543204e6fa5ca19023c5c5470d7639ba351c0990a8e1b9c3c5812901621a8c29f86811f164dd435486b11bda181c9dac6c50f2247e463753758d522dba7c5c1290a7e1a046f78b710d66181c362879123f231c23c5d02f01621a8c29f8681083a2fd43c58bf317e2181c3b387f524461ca45f748e18d363cc4275478b8d522c82351c0950d7602c404c8547266a1e2c737853f0d4604a44708d15167a3444671860709ee132635886810d8a1dd43c887e5099123863518129012a1aec05880990a8e4cd43c58e6f0a7e1a1c20e88e10dc6436c27b9369168e4ed41908ecc8d47025435d80b10132151c99a878b1cde14fc3408bf516322fc45dc860709ee1a8c2f38a7a9cdf0eac23785a1246a19d47c5806d1cdd238629f878b0d0202642a380b1083a238409490db09ee4dd435893af26d22d1c30393b50d8a0b4491f53af87564ea6237923508354dd66f78b711aae4ed41d586750b4123869ba93af205e14fc3c586810132151c99a80b10d76025420e86070ece1fd45fa922311c21a0429f8705107e4ea2470c3ab26ca23842d086751cdd4dd60588b189cdf1a1c1d5846f0b4216a4339866700aa39ba486c6811219237e46f9138a5a34b4435344c58d4e20f44048789132a13141764f038af6180c4ca838b08de18dc32080970c360aec2fb8f0304dd2cb607b863a8f1702640589375165a151c9db86e70a7e04a43408def18da2db435891f90c161e2a9dbc5470dce37829dac6b30d0214fc30386c50e961c148d6812905da0ba432a8f0d047e098c12e8ec922ae05dc19d8334965b02c404c93750a7e1a0420e8b2d1056151c2b89392a767180c38291ad107e1f8c9c3c2ed05d2195c32584cb0b221a92596c6b3025214fc34086f72726180c38291ad23f24e1c59653938d6604a429f868118d22da48fc86070f154dd69ba854727264ebe37b8bf0a72715c45f85375a05e4e4c9ba853f0d024eb620e882aa6eb10745d5937527594ea65dc93a917154eb629f868117fa2c6c5c686070ed6217c9ac831aa75313dc89c5393a05e1bdc379853f0d0210745f6860323d2164c382823f107e4e4c2948bf3273a2e2c89c84f717724e7e34e83dd09d52eb65d68bb2a47748ec59153758a7e4dd29cecbf50c3a2fba9cdc38b1772178493053998d2e19fc2ea91e6a4ab186c92a532581364e62936d1f9165d46463479324813302c404c853f1ad61bdc9cd8099016214fc2a08d7517862d3c9be9045232249b46b951919ada07e42bd86c30d3e1a348c8914ea7371b04934843aa4db4de421d9227870a422204cc099208a02c420e922716c22f6c6df8d710d061ac4306809b24da1b0421d848b2722095c6dc8dbd0d1e1dd43e8845907161a0c358876b107a46cc2088b8f08023502936c0b10132489c5b08d71013636fc5ed9045083a36cc30686b10d061dd43e8845907160e4c2088d40a44f026482280b1083a1acc91386c10876122c9c8825724da4e6c341939d0c0e1d9c3fa922324d21bdc6d4539d8d662d3c9ce8b5ea7371acc3bb8bd905ca4e2a936d2690dee36ba913c09901621074822939f275e1a0c9d48683083a3abc35987670fea488c9d6876b10be1b143bc939b03f2164c30d926d0136489a936d0451ade35cc843937924d94e6e8228db51b6233e49bc843b070e421c9cd8c52a75b10745ae93ad16c54ebe5eb8bdd0cfe4eb62c986f326b14e7e33e8eaf273e4ea434693ad274f1acc33e87750fa21b143bc93af013611649d393b1871619f43b5883d23661a9420084111a794ebe34f867d1ada07e48c88916a75b3abc359867d0ed620f45ae93ab8d1a1a942f18a62a7531acc75786c50ef235d45b28db701364e9e0fc8593274b09bc9d1c61b27430aec31d539f8cfa3abc3598b1517862f7c5eb809b0af6164c3ba87050c3618743e8880117b2116492e838b176e18ec2e88415055203e4167539d8c0a4e2a9cdc61b06354e5e0fc8fb185a60b9a061c3970c0a1a043ba870523d21f44400845904c6382a04cc0c3016202647d893970d8210ec9ce86b1273649a437b93931b0605dc306809b1e5d4e7693486f71bdd4e6e93486f716d94e5e05880991f6210749cb53998d0207e41cb864f08b20bac3e786510ecd4e5e80981290d022d5c9c0809b272e1ac436287750f221f448fc8459072e31ca9cbc1290d0237ec0fc83970c9e0bb29c0d0131b1636640fc930b8d62495e98586c496af404c094868116ae2dcc1cb864f23f22cc27d8c681083a40bc5e68b1f0c1a3a2c36287750d821de421d848b24ad02660619045016202647d886c1270210ea9cac6b316b2366c6c9860727171d9c3fa9222a703122c9c886b30d024e0430387670fea4e2c04d8f2f02ee18dc9c9c6d30daa22129c5c41d2716488c93486f71b014e4697b938f8ba24b1431d538ba4d21bdc6c353818d661a0420e93812716181436287670f221fd491192690dee04a41768b6b271b07ac97b538ba4d2) (q (ReplayFast.packedGroup 6 0xbac168918902ee3ab46e444c98a7e05ec05780ad0252026431184c9091611043608cb92725132604c91950a7e02b4094817b015e188c3598681083a17fc360844101b6032406c926927221b4c36a86f70cf61a8c303884d09921eb427b9223275e3542351c12916d6187435182531c2602aa351c01d005e04dc052818b20b519ee359853f0d022dc4303884d13461fcc11f80ab05c246240bb8ead1b95188e3598681276517fe31b86f7272505ee04c843d087e036c019803102f6094c06c80c901b602ac2b8c6d5261905ee04c80ad087a122c21f803101b2036c19b80ab06f20e1c0bd81fd8dee18da0bdc41d0b4214fc11f867a815b14fc04c817b015a02bc0fe438f9f1625e20fec6b30a7e1a0420e86a3109a1eb40fe878b0b26186c31b86f70de62fca0fed195083a1b04220848b26f24e44603922317fd02b621e843f0062122c06c80db0a7e1a048ca86bb083a02b41c7858d104e08fc05586e1066e07f21c7c43d087e15c424586b3232a1074426838f0f5a17fa2b8c6c126f22fea1c7c43f006200cc21e848b01b2036c8ca841d066e02ac11f901d2242095c8108bfe83f7152c2b8417b8d6614fc3408099232a0c3c20e86230c06221405791e90b26186c0bd82dd0a7e1a0442687f30c6e1b5437b81fa85bb19ac33a85c883f708fc8c481771d5a2f820bdc53f0c061acc340884d0f5a164c91d817b24462fbc37b935882f714fc34091e90482180c359884d0fe61c14400808b0af62fac4778c0109423ab434785d5273245440bd891724c20b740fd838f0e01221620e843d087e036c06c848b0062209c11f8ed90155209e29f924a8157062c05546238d6614fc3408099232a107431180af0d4621343d6878b0d821104245926927221bdc413922317dd209e360844124d21bdc5fa478b99722fb2351c60701621b0422089a924d1188e20e9195087a036c06c848b087e00c4056853f087e0de41c38385232a10742d086b30d0221343d68bfd244637345fb45ff97a22f249119391179502b60c586810c0a43343bb8bd1178a4e4419b8bcb104e08fc055c35b0661026605580990dba02b43738daa81ab186c31d40ad8bfe02b435986830132184c30880ab0c1e1b7c300841d0c4603540fc878b0c2233b43598611159e07e434186110c020b0492a86c512f635aa06ac6b30d061844822860f0c261b7c300841d16ca2d3c5b185410ed647a42c98b5f0f2a08fc30d90870ba219d41088b2b065a0b4c34a80d48c472d7467c86b30d0635b42a0884d0f5a470c0f88adc8bff02b405580990d661a0c36e86110c1e184c3688601083a17fc31181f90d461e2e2a0809b0ece164c37d93a48d47411420e8d750d1a4e9c2b58d6a8c471804309860f0c2217fc359868316ca2d3c2a0876b107a4eaa2ffd045083a36dc6b68b5d0d1a15049d340ad8132184c30880ab208a183c300841d205e2f0c5ed8bdf17ae15040568bdd0c1e2f5c33f8bdb083a4b92056c57b0cfe2c545e1809b0a821c143b388010f9e497422c8bb707161042055c099083a02ac308860f0c261b74300853f0d0202b4061812904d607e417d930b1b310bee094853f264909ae29f8b56818714fc8178e8a815b14fc6c58dfb17f22dcc04d86b1271102ae2ff80c305f602643098611015602b436f86dd0c02026c094853d0d661a0499a841d0ece3cbc37d87cf02ee115c2968885034a03c41c2823f0e6a22cc21d912104d609b409b8471253e3fca2ffc0c305f60264308860f0dba1b44300853f0d664cba17dc2fb0bfe0264061860102520e5c29e86b30d0241fa2ffc0990c26184436e86d10ade2d4217dc0990c26184406186b30c1e18045a981290d0214f438291ad24d90b6e0fb8a6e81871acc04c8611208a183c36e841d0d461e2c2fd8947083a030c29f861117a21acc34080ad0dbe1b74300841d1746164c42691e90e0a1dac30d86230c421e4c11f883f0f6222142e8852904220b6c8448bce85b70d0c89c91a306c20bec27c82db10f5030e58980c30d0218443078bd10a7e17fa589c6b30d021844307860117922ff45fb853d27151e2e35186b301321844307841d170e251c5c640c38a7a1acc06146a38132184c30890450c1e02b4300830f083a2c6c5898b230f160e5c3518b0f0d2a2c6c58983970a7a15ec359868106861dac82187050eea21242c98795053e20043e884850c36382c22c84550ba23d9407382110eda49f417d497b8dba1b442b549478a7a030a3c5c61316191a8e309860f163615ec3088b130c0248ec58e85f71046200498085d914b5196616986970cb102c630186071635026604c85470dce3c0c35192d51b5e02c45ad8dab012a02c404c8547266a1e2c4a384370c0e3b8c0f5897aa4ab1de43c892549dc716a42d183b91dc525ee21b897b104646b47d88c5092f7107434386bb012a488c4bd8da90b024bdc2d0805d095e1a748e051c38d061b143da879105ce19541688f0d0bee08fc30d832d0c760cec8e152d58d462f52781c0990a8e1b9c35180990a8e02c435d841d1b5e4b547818f2aa4ab09bc0cd82ec9e072f5478193b896bf2d742298b5e9e071bcc3618dab1b4e2d6c0fc857b1e06495476c53b99b561a0c37986b116b6181c3b387ed1b4e4ede0fc8f02a5cb164c30e872917b14b5605880990d4636bc5ea92d50d8636ac6d38dad16b6) (ReplayFast.packedGroup 6 0x3bc94f48858d1a15046228d8105a60d0c0ce90cf05d2186c3c4888496af1a0c30980990a8a1a249a58337095214b40c286b3083a2d5c301924b0e0a08fc8d693771e420cb408e8eea96af1a0c359906518d22cae38282d3235a0ba458ec11d1e412c5605691f8962715046774917a6ba245c2f18abc8f1715046bf4745841a0a322ffc5411b0d030e30980990d124d2c5f980990d12184c9a581fb0a8a2fd447484a90a5a06140618bab208a0cdc309841d0b26492c30d8bad047e46d49bb832d0cd619d416f85d281871a343448613269607ec8669045066e0614359841d17da2e2c1a193990ed6164c9258bef0c3608fc4429377018507ee2a08bc6815f15045e440ad823a135204cc0ad03f60264057874502f61bdc6d542fba38e05dc77c40af85f6184405681fb17b602646d08db30a7602bc5b081f90c161a0c6d086b50bfd1d1605681fb0132368429d874505f7026421f82fb0f1625e630786c08f1702b40fd8d7105f62d843068bdb0132368429c86b51b6607e462b86238d063c922ffcf2518ad0bee04c80ad03f636846b88539087e0de41c3843d09161ad45ed91950c260bec2d08db285f7184c67e86830c120bec6de86f30c7a36fc62b82bb08a70d0c8ab42fb8d061c1441f8dbf171e10442f08d4083f702640fd878b0c2217fc31184530bfe1e2c30881fb015a02648ca9379088200cc1c382fb0d32421c2e7862f1dcd0bee30882fb0e121a0c20e82570c3625e24d4c2c122ad25e62c98db719f236c46298b5d0686456a12bc61104ad17fe3c5861103f61bcc34285ff1d95114e056878b0c2207ec04c8bd30a7602bc5eb867f232a10749bc8441070e114c7b0908688a702b404c8bd30a762f5c5ec867f083a114c5ef496f8c1e095a3c5c099087a036c0fd80d9087e0d6c8ca803312de094c9bc86df065a19ac3c5496f89161bcc309863691df18143018d6c8e031c0412948b38cd6173a442c79505fa08442e847098a763672351d3a122ad115638486a483f702640fd84550a9f183c37b854e88ab0264056888503f6115445986a31b5922ce30791950b024e442d0848b074a1102351c8b3015a02648ca841d11de1b0c6d49223104620fc5c785db0d4634ea477c60f0d061acc056841d015e2d6c303884d0f5a488c6d448b3815a36ba22ac60f173e10fa0fdc0ad013207ec67a853b11661bdc04c888508aa23bc3088683275923be37b843d01b603242458637102e18ea0fdc455013222cc37b80ad110a07ec6d188ef0a9614ec30886030d061acc056841d0ece1d143f693b716c523be6e08da30d06465420e843d087e35cc06d80d909160e1c29c91e90b2608fc30e8dbb1db24ce42e441fb910a115404c88b30dee02b40fd86f7083a10f424588ef0a6a15aa4a3c68d0c0617544b7922288ab026445986f7015a22143598db71b6a251c0fd868d1b3e1a0c8ca841d087e35b41bc853908224dd49d887750e0a34f43e8883f08aa101c5c74947815a180436186050c0e251c6b648b3815a221404c89791b5a367420e9195116614ec4d44a6f8686375a52fc09501b60364219803506b60b8419649a98d06164c30d89a38d3a42624bdc6031f0649824bcc0ad1b4d251e0578b5c91df180c34186b3109a1c143d6883f0c6e3b648e1861303f24eac5b248b39b52180c34785d50d4a20f441092231b5d221644286f7015a02644598bd70c1e153e2a7817a9167221465c80ad17be02641728bd3232a107421f8bc3070a14e42298dcd17b122160568bd49057488c8ff826a904f182c3b5417b8c1e05ea3e7c1f903ee297a3c5c38509d51d1630880ae8e5f45ec93040ad813202b436f86130c221cba2e9cee70ba51cbe21e80db01b210fc018803304a602aa380c58526411a8e1d584108c471b04220848b04ad17fe29a80ae8a9f1a1c37b83371d96152c21e843f01b603649a08031070e0de405582710b4d1326303877484d7187434986ea8333128448640c385a20cb2056c099015a066406186c1087e1104245825724d21b4c37b8bf11bda04a429f90db275e4da2061c0ad0132066413580c285f74de465c843c84d714fc094854f0d6209ac2a782fb19721ac434084c916d90bee65c8de084d704a429f8681083a404c1358705235a4e048fc82fb18e5153e3408ddb1bf62dfc35a84c983f2182c92b40c3883a030c65c8bf0833302b429f8099004e1aec19b80af087a10fc06d80d9006600c41c38379015606643a285a704e24d0437b854f17e24da4931419981320cdc29f80af087a036c06c80ad0d02465435d84c90332153c37b934105761cbc3588d971bf2348c304936722ad153e2a78f2b1bd9066620e8099015a14fc057843d091613243588199066e10fc01880db01b202ac11f8379232a07f434f8de1254210449b441998a7e1a045f38bcd17f2128430483970e0a21343b387e30fe61f3c2658ead03321162264c53f0d02376c6fd8c051b321ad425081290c120e5c9aa417b8d8249a422040ad8a7e05ec05780ad0d661a0404c9195083a13242ff86c10882122c9bc926927221bdc3118b6f0c0e21343d6867ba44637a2311c1290d6614fc3408b810c0e1c148d691f9190517fe264853f02f602bc0568099197214fc340841d0bfe20ac4028de28bff04a4359853f0d021b543798de30c0647a4382884d047e46b43f98b6f03f2)))) (q (q (ReplayFast.packedGroup 6 0x2ac11f8f0c882b02b42b8820f81321c0404c854f015a15342bd86030b1a19f4359841d0d823c342c9823f0c3610544d1863b05761fe448b868d041e2aca48bc67d122d1fe633e84d322ae0cec5b34415883a19f436085930c361acc3018705100215ec5ab8415094e1a8c1c583a90b2a2cdc2cd46a38a9a184423784d900a62cb405244158d1a107433e85930c361acc30187750ff215ec786823f232a10543518ed906761ba47ca833096cf19dc25584ad19960cd25abc41d0cfa164c30d86030d661d9c3fa8d1516e207e476c91c28d8315ec301853b1b961a341078ae6882b15343088b6703f2453c2f084151a8d153e05680990a9e10f421f8b570d812d962a486e696af184c1bc838509162cae83e84d2962714d429d85410dce35da360c54f0ae310fc019843d01b6094c01880d9019202ac36f85708a9f026434486110a9a1b0476586f70a9e201e9ab8807225e268e19b861106f2117c220828d01b603649a180aa900f18442a6936b066e009c04a83b508de406c1438201226e134a2a7d195083a1b0c29d854f1b860ed42fb8dc52446208c41f8b8f0bb610446a34415875211bc91a84148d83026438086c1232a10740bd8de5100e181c5b448078cfa1acc3b387f524461dac42f88071a1a0c6c63448078c36268c6ef47018a9a1b9a360c0990a9a14ec0bd86e71b8505ee2a6861102f60ed436086d508de110406d80c901b21c04052801b0155153e6e9854f1b951fde2a087f68cf7151425484d31e4217ee1bc85d380b60f020cfc11d23f102b604c8545266a02b42e988070dce17ec5f98b13033e1a0c20e86b30cf63612589c683208a183c359841d0d8210ec2459391272a19ee302884d0f5a19ea403c099129a02b22e9c0ad0132174c4a680990a8a4cd437390450c1e107458986c10876122c2ff9391100d2c4e20e819f0bfe201e3618545095215046c09223104620fc4038b8e8ba702b404c85d3129b0ed4496c4a90a8a134a2fbc60f24b1174e04c84a90a8a4cd429680ad02ee1acc2e985f70e891bee10086fa8e8b19f4307854509521c148d687450d8210ec2698f21077604748be82ed0b0a22c60f585a28e8b19f43ba87490e0a46b4307854509520cdc2698f2107760de408e843b05da06848be81eb012e1bee127828c8bef026425485450a5a183c30286070bee24b459c833709a60eec1bc90e30876080412780c90e8917de3038605013215143738b510c0a02642a293350952067c2fb8d871b021bec35288078bb6134c1d78d2c8df71874302883b227e0c6c62245f78d1a1a3c6ca45d3813212a42a293350a5a1b9c33e80ad02ee030c2e9419f8c1e067a2e9c6b3083a1dd442687490fa21eb44a6860f083a2fd49118bef033f4bdc100902082f3161410085a2818718145e340ad8132030c05685450ba605e42fb86e716de344c0fc819d033e0bb43c686fb24a62bd22fdc6e7128d17de2a290dc82f302640618545015a174c2fb85450dce2dbc0fc86030d06151425486b30e0a46b440081788bef02642a280ad21b9174e3738bf2815b02642a285f70dce030c05685fb013212a42a2852d0d86201c269838b1e42047444281f9203e0edc34486bb0ba62dac871858905be11722fbc0990a8a1b9c04c8545266a030c05685fb095214b440387991e42134c1db812f023a10dc5b48d4f0bee13b463488b102ca1a448fc8791108e1a94203840d1f9917de2fb88d983e22bba2fbc5f70c8e195496845f78d8610746f2868d0d4e20f4423882124aa4e8c2fb48078a8a1b9c4034885a75226520bcc99502f20bb2403c78b0a822d440fc8f21165604749d445fb8132151444286c30bf6026425485450f32134c1db86e709521514269838b0af614b499a86890d76025420e88d91772438c2f082df24c2201c3d685f7273a1a7499448858dce07ea056c0c301322c4c44284a90f3202b259bc5e103f22cda056c67d09521514359841d16ae1c1440080ad09a60e2c93089950bc207e42b68b46815b1514373867d095215142968177015a1acc3ba87490e0a46b40d082ed05d22da432a82631e192d5e2a286030c0e1b9c5b4488581862c4c04c85450dce22123fbc77501361d243e887f6910b3abc33e80990d661c143ba88010e921f444428b2b9d5e151425484d3071649844ca85e303f22992442c4a90a8a14b40bb841d1afe22145b44b13818602c404c84a90a8a14b4589867d0a8a1acc38288010bf61b9c2a284a909a61e649cd4b13816219f40bb86b3083a1b9c3ba87490fa2253658c8bc7110b026c3fbc459034205e61c5811d09b1030e06180990a8a12a42969335086a10dc309868926960cdc0c284a9012a174c8e28e650fee0b7c0bc832c8ba71e644a640c38c2602642a28689269612a435980c30d06174c8278947110a346438291ad10024dc44ca838b18561364169923c928f15046c24885a09e0cdc20e86830d6637c46f18c6f2496188c1a1823f03d64d4c8ab467b8cf637c22e9c0c301321a24309934b110a2c4c04c86b30a8a22149a38b2b095214b40c2841d066e184c9a389470d06411435987050b26492c8d6861b0c3a08fc8da9377065a19ac33a82df0ba62c546134b2b8d062cac61249478d061acc68d8c2d0e0a0b4c8d6935d05cd2216822861301321a249a5841d16ae17fc3c5894711092d7e245863a96bb) (q (ReplayFast.packedGroup 6 0x195c28947538f921d4a7c2c67f20853bce25082fb907a20ec3cd913f05f6144a49fc68d1f091e360fc860b0cfe24fc24f81f905a60b9c3c687ed1de6166a84cc35b05720ad42e8508985a61a54401508787ba104283fc61108dd41f6305860316f9410e0fc8644951f178c54748858baa178c57844c5898a12fc2608884a043265426182eca03b1f9c265493f85a624fa573cad10a722b9a16dc1f905b5406e1708b5685b70b6c5915013a5b21c6c73a4f9591963e0e8dc8fb09ecb18447954f618d0621243258b2a9e4f1aec89e8b568e5f1acc3974f258ef22042786d2b923d5373e35a86b31b9d23de3b3857b11ed16de10a85b6851301b41444eaf9d5e404a705c6b30d0245ec7054f0389de13c424685689df3014c09a4eeb856e4a0a745c5a100ba081239dc6bb0e75132635984c89cef1a9c8a086ec9c2719f48514ddb891210f26ebc7f30a25374e1d085a09b9701748ed83be9b8b4624793832e9b430b0495846eb8ed6217c3754d9f8d621acc7014d9d891210ea6ccc6b30ed5365634e92469ae30f7420c4d6b85a62caa69fc5810b4933d630792f6999707ac5e2c60f0b452d3e307938c963f2c7c306860516c12c7e6b88607169d1dde3bb8bc5163d31962509144985b007401983be8e8b1acc3a246458c8a1e4417386510c963aca5a8cc2d0c0a181c5a84c2d9b0618345b64c019802176c2ee8ac0980334fc2f38ade97f346542754be785a61a4417e4bdf85820d825edcbf3177213dc5ea4bd798a213dc61a487381a221ca5e9cb6706592f3634686910d1e31f25e5c6b50d662f9a5e2c60d17992eb6197833101262d9a5bfc09101260cc25b3c2df05c200d2595c68322f1191642386448e770cb439d8678962721343f9914494bf0ed41bc843a934746e417449578d0e1aec16f85850cf125364a686050c0e2d624a6cb7d0c1a365a470d2af0dd9201e0f882e68fef18549b247458d621ad46ed46fb83e23ec2351c6912365066635a81988ae31aec01a82df265109ce1bc843e82f71a343488c80815b453c41e8655259d02ae32592b8804f02645b280ad004e10f424580ab087e0de41c280990c262caa055c027015a15c2013c0ab17e2026405686fb0c224dac013817b015615346e3853b04e61a8a37dc17b015602b46f786b11b8e2db46f0853b03f2182c3118c6c8a9f0474784417b8c2202b404c854d076a05ec9b584d3004f009c04a854f049e44da056c0990a8a1b9c04c80ad0952201c056809909521e6439488e0815b02ac0568bf0841b184c76540ad813202b41068337208a151425493351e42134c02d83790876036c8be824f1ced083620e8099015612a42a2852d02ee02b43419335041a404c6f78d8316da1ac43fb420d8a8a0254307892d06f20ebc1dd843b12ae00d4064820d0e8a0cdc37d47459bda37bc6c18b6d0d6215043068744882b183c2d440ad8156026425485450a5a4cd44a680ac8643182c20a40ad895215143cc89570c2234446f78ded17e237846a985e109a61a34352883b0f2644fc41e8789101226b421a8437012a0e2c1db845f006a073c0568c6d05a63ec418d88cb2346071c0e581f7090a0a8c30f40ad8af2407c2cc860b03d62db419b91c5051902ae0558099015a46541909227087d0c8634486110a9a0c84220838524e502b604c84a9015602b4403d04521110c863798ecb26f1030e0db9310815b026405584a90a8a14b434486f30d76184437183210f324cd449683b7015902c60fc81f714c902b62548689012a4adc0568699265102b625488e0815702645b280ad018610f44038337087e00c406c80db0162107410780ab047e268c9258de2934702b4061843d0916201c06c843f0062036c19b80ab0c260de41c383850132169c138863d0da6134a403c0ad0ae2030e05880c317e517f66328d090686377220ac1f90c45030e04c854d0c2202c405686b3041e030c301841526ae153c2fe84d9023a083c34193b4882b083c3418611083a164c925861b047e105425584ad0882036c06480d901561b54167863c882b1074107924b047e1a0c2c9861b004e1c041db83790882036c06c8ed9082a297a380c54d09a51b060fc81f714d9030e05680b1041e0264308880701851a8e26985fd876a268a107c53b1b91030e04c80b1015a05ec6f140b181322d9410780ad016217f4061857b0c060cdc21f8031087a036406d867d083a2c4c36040c3813202b410780b1087a10fc018838506f217f4351833701b2036c05580c30c2610fc1bc803100661c048108bec8e0308fc33e841d24d608fc309841d26dd1a8e29a84d28bfb02b42b880b1815a17f401780330882036c06c80b1066e093c05540b1815a17f401984410916036406d802f0132083c380867d083a05ec58980b117da15ec76c86c08bfb026405686110d46083c3808b1326ae18442a68095004e4dac89b85fd1346134a2fec611004e4dac19b83b514be17f25abd189065e0ac412946a38132083c05687010cfa10740bd8b1317da164c925861b047e1a8c2558b6708822cde06d93608d47026401386a3076e0de42208ed914bd2c4e29d8be0955f0b4c90e49878dba18da4bec67d1d65245e19b80aa8ff31784557454f8cee12b45b3897d0665105616f8986841f19f4056841d0a9e180c2bd820f087a10fc06d80d9162600c420a83370d83) (ReplayFast.packedGroup 6 0x66c80b4c91a1ce16c485d421d85420872613cd2119220d24613541d81c201d2396c1a901e21cb2a0dc2b304b1506634b82151269438685790b521c208ac86450afa15e08e411790b8a15f42bc11990aaa6030e4c98054178d0214fc3b55171a2e2244a80bc193202d505657e8a8303f229b2a09c1f103e62feaa08d411171a07c4597541183ee07cc5865233a4660372a02c03d2809503e11e8076a12b00f40394faf9f5e058c0ac9094a81b00bc09748558212016c42a540ba2860942a04c4890a4e4a227aac50303150b0e7aa82c2a80f0a5c909508d83524232a02c23700e1500e33d8530a80300e403953f980364fe29ffc2d906314ff60de8188a7f71e044184f618d623d829fcc031078149ae019803124d5381e0d38e0702790b2614982c8a7ef013c105820527eb185c2d053f383c20abc7735193809a464a9f8c04d0269004e00680130c3d4fae1f784949a0b0e1c298852d0b4a0de46ce430180c2018c180464786024fac0308d04815b0adc11340ab815a191c05540ad815a1a92485c68f12154fbe094853f21b52d565aa8a60a7db11cc24b4b558d522d642ee85e30bce2d545a98b4325270f7434e85810bee33d41d992930b9d1bd637a880490bb21747d845878b0e0f7c2e743878ce614b429883871b394fae17e830103664a02829d05323754fa62448438a7cf19dc33584ee90c71fc443153e5896613c29f1d27906312fe68bb8bf8a7c301749b048f78cfe23da950c06f23d64a829efc069175a044401a530b8d2a4c2a9eec5b50b5e43f28d3c695234e20329edd04f1bf24f663048d968443017c11053d7a39208929eac093011e0a14443529b88ea4a6a9e9c47b06d60f329e8c1b502894f3e2618398a65b151499653cd81d601d29e5c71500e54f2677f8318a78f46e428c53c5860e43b29e1c33d1f5948ee09491f890fb4aac43e4fad85aa0c624dbc2d905f926c61d792c8934f14fc26649018a8a14aa44dc89b12021aa44d8493585b20cf417e49019f5a269c347923b136e1a9441d913f1eee154449a88cb12013eb69e185e31f594f0e036806b0ba2186c4db882d12020d0c49a52618c1e49661d79258a02b11d480a40ff82a603fa866c54d21991c2629f8708a0e718648394f018c064982072c6151e0102760e1809c8083039402050498a8641220bcc61702f133663588cd891d31a0c47452fba32a01f297cc68325f5063635a818ca37f19f48df46bd8cfe1af2921c0612485212e044884a88d3018497c446788d21b7423348518b6a214494b53c187fe00fc0394f7d82b240541f9917f104a00440018f7ca423022490848278cfe209a791c6811e454efe0948518a77b048490e4e6f9cde18da9ddc55d26d34da46d553b980a2020a236c08f012a11b29dbc091012a14c29dac3e1276718b43f553b18cd219ac08d40a981ea02a29d7c583074e16820ccc53703314eb659588eca757170c33c53a98942132a9d3c5510add281e19f8a06a74b070c1ac4bd797ae31ba9cec43f00f9172e88f939d0b952e765ce8258a73b18bc12c5325a64a349a9cdc58517894e660a4811aa5674adc31e50d5851a0a3c165825884d3090c13450498aba3b32131d0b5207a098c86a4fa7a0924acc7d3539585aa4de29c9d2e90a314c860f8932099b31adc3598cd8a723192c8dd50b1847e382282ac69d20a942b60488093231140a681490b104be42b29c6d2b70c754d8604a9360a71315a44e4938183860cba9bcc33f06314dde0b5830ca6eb030406682cea6e717d42975371861643b29b7c05d0b414dae6a885dd15854d9e95b8e1c9d1719d40ee8e8aa6cb06e4088814e9d4f00bc753536186f200d29aecc9f09ee32b29accadb042a36a29abd28100120d3a95cd2b916414d2e8f0807ca68f0e1421c5341891e13ca99cc1c102d90b9634182e4a65f0ad41115329857218c2993c48d07c53c3e34a8f0ea64b336c19e8c82a6432f7c7a98754a6234a3c31d530d9b3a14c2985cfb110ba3c3a952c66b254a2d9a8d2c68d234a3b5a972c2431a0d4b3e93492cea54f2f0446f8c3ea45b0cfc6044a9d953a48b45444fc59f8a3ee495390aaa5ab070c27952b99742090c6015109a57244227e5c3f108163f2a759c67d179a3aca95bc0c7019218c27e2d2b71f894b46318863a953b0d0c1a48a9ca39f473c03e4e778d1a39da967cc95069230aa95cd10d0dd243aa95bc23704563ef2957cfd12543438411890c8a4fb176c53a526d9be249b46d752739a2633dc27b8ce2a4db13dc6ab4a21867a28827e2d0b9254e3f12935c2e306f549a61a1833f183149763cb8860a4ab04340878678a3d747ac85c82351f89492e25883889a0f1d5419f8d06a47b0b541698c10a477226c2ee89a69f073e0c18d5227842a468a8ffcaf5042a37a28f5c233047a3ef2739ce7325cd3a7e2b1856c897f1a3433f897b097e1d1a219d16f1d3e10cc8bb478d8d221e326ebc4a10a6e375a8f4c69d0b95476e2788e2709d52fae5e8853917d5471606380c506b5470e155835aa36b1ac43598dbea2f30d0c1b0514f8716407a8a2c3972289375e6eb884ca28b0e5469a512185a6448289ec1f926e62652890d0dd09a92c4e35985391625437608e8b2a815702ac2cb50cf8d3a19e42c39326a19b18441d48464a043180c359867f03f21c148d688012041428e27c89e0a087))) (q (ReplayFast.packedGroup 6 0x183c73748b3867e475a42ec8ed0d6e1a0c0478093287647bc15d81eb050905560aa906880431aa401047c1a3ea412a0c6c08f0032024c01582850f82082a010c18d1156217449280cf019a032c01080c124660c1c9508fab059d2176455818d047608f449e88ed0eaa1e243d8885d11664c544ec48b386260d8242ecd0713b11a6692d93d28d2f112418a45cd83d647ba0c6c18d12061a5c42e85cd0d0e033c06680cb0042030400c808124661fdc95185d1289a1a64459890713a624946cf8973124e183c67a863505b2181408e82cf04fa1b8c29a93ac90bb21749ba8faba89a513a42ec0cf019a032c01080c106a648cc951869928a11a5e0c6890326ea185c06786970de639ba34bc08f0126241c4e588ab060e23b434b82151f560b4ca27833706760a3417e81eb10b93eae06680cb06a600ac1118907127a24944e5833d19213a6e9758faa8f83023c04986170f81240e0c686a90c1e3b1c4da418d831a240a3e0c3370515063635489c32896272c33f8907019e03340658021018202540478093012248cc45585d10c3627644e986950c0615ec74d835b066a24f44578925124e49a418d82d91842217c28590e7217642948198809045e06343e0859a9d3719ac74d48b38ba2024c04883351f6622ca493c907019a032c1ae88af124e24927d0cff10b223ff27cfd4491319240e84c8fa11f7616c44e78903019a032c047809106b624e41a18f9f032a3ed27ddc0cd019e18c4066802b044602547df80931f763f042d689c69f773eec2f98fc08f830dac23d83eb089a1f041e75099a8aa032c84c54558e525142a29d25b079d514618389d9120e24f41a18fc6a89f024c0488337066151360668fb781960d6a7d0c0911f6e023c0ca8fa0a89717644555449a08e267aa23c4af0a653b8e30a8ee2a8631b8436a86df075611bc2d4920b1d69419e2f181f720ce2e3a98cc6131e5503962a683b52632039291fc6b30c0a15043b548119e0225ec408864b247d4ff629f8caca78300c425a8ea527fa14aa8cbc5e3286141be29d8cb2a03314ec6814f75866e3c941278bd29e4b00d40c38bac9df7185c1dd906e9d630a3471bc0f7014d292e2c2820101c9047e16b811f05d127be71b89ef1f1128b6305826f1e4a166a502c40508160fe47af93c11ed927e6277848d09e127be1f98f7493bf0f64278498989ca104a485c69120323ec246cc3071e951af653d8bed03e62c62058c0b111b22da21b4c65505cd0bee17d811d06d205d425ec685060d0da617d81250db2196c367866106d2130c7a58f6702d215d425e840f09e112f6342868902522f6a1b4d44506d2049477d82fb02a2049425e83e51e9605a475880ff0e721f3427e44bd8d0e013c10581db040e1b6c36b87710e4e0a2a252c65b0cc213c217dc16105f50da634386891b4e2b6c0fb8bd485f70bec34286890623292c0948a0285f7049434386630db61a2425289f713fa27ec26184bd098213dc4f98a0506d21a342a8855d13f226244ff8b8f25fe1af441e82fb0f3627bc1888512894b049425281290d12277c0fb86d9288e0e2c4858a47131228b4a22919692171a2448586031491511e3448a4d0d1a25ec52444a58d0e1a2452243698db21b3c2b540ab8c1602aa00ac369094a00529e0c05d0ef9469e22f83c4a0f703b49e04db1804e14aa397c6030e5d295e0948dac8efb1a1c344877c94a313e452849a5829605b24c0c2d30686469a44ad0ad115d049644a8125130213dc44a8687134a04a453e89890baa29fa4d2c12914e9260609288950d0a04a45414125912a26042ec85e30bca36c44d281251313196c32f83dd0b921984275849109e207042e786cf0dae18bca248988824b1a1452b812517fd269644a85d90bc617946d8868520f61b3c36b86370cbe4c4c6b8862d00f6269283dc12917fd269632f865b0cc20f7427885c90b9e052c4d24db18d0a04a45df4adf8c5e18e24d2c62f2465260644a86870d0a260427b89a4930322543438685130226960948bfa93032254343868909f2260483d85dd0d0e0f74a228dde93031a1c344907b0cc2196c275898109e1262603492329303070403486d90d0e1b3c36b84190aea293c4d2807b22e52256343865f0cb61b3c34286890dae198444a8989130636d44c085dd0bce36c469e94472895262632f865b0d9e1a1434486d70cc217642f185e51b7626244c6944d1a852256343865f0cb61b3c34286890dae198444a8add112e2b8c2f085d515822b7ca26c3dd289713c42e484eb0382124431780dd2893190407c8418a88f1a1c3448d3d07ba36c2a22c6d90d9e15d2a21c6950d620d248eb45b78d2e16da39dc32b0ae61ceaa20c10b13754d4e19e913506c208fc9a9543f8a7e2caaa1ec6b30af64be2a1dc6b722ad50e615a9282870b0e142918440a86f3a94a16d32b0a5502ae0fc80aaa32f465c27b942ca86b093c1994cb7803a32daa10d4211e1150ce1ee85c8a86307dc055542f8c2e168aa16c4d31485465e27b84a7148526de1a486910bba26dc8cb8b8ea70306f49c0542b8a8e14aa4dbc215136d03ae02f80eb0526041a161d405046e0b0aa14c6890d72151437154278dba1b8414540a9809602a2a12d34b06f201f242ac4a71e12215426954238d1a25eaa10c05b09a5507e1a482d9062d405e30a85a8821f042c087852c9a43) (q (ReplayFast.packedGroup 6 0xb2c01782230d9e184c166801b077a18dc0a88687268603f401180290cb6198c36d8661094a046c7788ed50b623ba424780dd288a052c27781c31d2e4e0477080f105ea381c44c8c7082370b2c0178223094a184c166801b077a1cac08d8685060e3d0c2d88f04823700bc11186cf0c6e054401180290cb6198424780dd029613bc0e1811b037a30847508f051e7a3b040e8822f0cb9129616586cf0c260b3400d83bd0e5618dc04086872686008c014865b0cc21294247840f01ba51140a584ef0236308476e8f410b222332252c2cd00360ef439584a5092605a40888ec1032639e2466c6871bbd1cae34283071c3d0ef691488d48237008c01486630d9e19848b981c1037a046a092c2cd07ca1cac46c81251f123d7c7b683f90f5a38ba092c9090042049446c872b07ca1b6434386db0d9e1a2416682cb0c2618dc7178f5f140a0ef43be828d119a11aa484c72b1f11236646c8403080a3e42478c4851081236639581251c5d2356342830d1c3d232634288d8918f00cc00f8940917f1a140a8830d1e9104961f282cd0102013402888bf118e39fc0928f62918f0f941668081009a22fc2008081009a1dc4730819b1d1122fe74782fb1f211cae39583fd07f63e42395c3e50e561dc445f877d1ece102c712477d80ae1df245fc9ef07e2102c714472b8d9e184c31b83e50db21a1c33186db0d120b3416588c7077a22fc235828d0e560de42458703078600744648258919b197c32d86630db601b424783770efa0374947801d0b9623269c08026918f3d9c2038f62917f1b643438689077a01742358379078522ee0a88133061a057c73c48b99ed211a400883cc915b22b485a90c9045a3f42456c8ad046a08bc7dc48ada15608ec7de4333866606ec19648a7a3d64aba28ec1bd0a3a47ea450ca071411227e7458206912f225c4f04899867e0d0c608489783922aca449c3432459223e53987cf156922365dc8519193d22263048b42910f03e43d6c05101011dd609490751655173629f85411add0086015801901820334010869f0f5a173412d82cf0eea22841118205060e42ba3bac5cd112e096c357c0190056249a2e6c8970f5a1abc2e688a1110e223c67a81eb115a22247d588931119173601088970f5a1abc2f385cd11321dd47d589208eeb3eac45d86b50cfa243c48e89090bee24441c583af0c0a1dd43f288c69133006401582051171173601085e70f5a225c35785cd1132181446a88a7113e233448188c8914f2554481896c913f0b5467a81eb0eaa1e1c93c817d26f225744818974913324ec4e38cf511ce07ac4ea889382fa4c522e6c8970d5e008445d87ad0d6a19f444989c719ea17344734893861e1abc01088bb0f5a225c35a867d019a032c1ac8893139e33d40f591ef11e1224e35780210bce22ec35a867d109a49e43f9876b10be1eb444b868d02fa224c44c8939125649844984899812a024419f8f150dda17cc854489398ca3ab446a833f1e2a17cc37648918c0a2c4a3d6c0210bba225c45386af0bb622444818893084a181445d86b50cfa21343d6922311591176253845c912f008444c85e31112008444c85e30126229c06080cd113e0b3c01580190412221c2f0893d0d5e22ec45f8095011e3e140fc90212052225c21290cd12a522ee28188ba917f180c30588be913f227c49248c58cfa455a44fc0210c26096c44c85e30d5e140c33e808f0032024c015820b27aa0a3415d88bb066e229c44686031189226649b8021113e0064015820b0d5e1a7c06680cb0182023c04980911dce0c1c87082cf102e0a3419b891b06a622648264909921e1fdc48e48d5925e24e43fb892a918f244c8b893a8918b50ec44cc021067e22b42f189c48d5f00a400c86af026e00848238899208e1abc08e88d5118e258c45d80210cfa266c3598605118a07ac92b48c58c1e411c0108cf50b52265c1d788c4918f008404a846d219a264c2f089488d5f1abc01088c71133264c2f18898918f1abc46a88c71e162642463c0210cfa266c45d895b12ed23162ed89488d5f0084823896112d626bc47389090d5e17bc2f988f10d66231c33e870d1189256e094895a935f0084823869f0cfa26bc047809112c2256c1838d20935f26bc4c1c5431309231634686ed06760cfc4cf88c492d725ac3578909208e00842f785f3136a260c2f18896936b1acc04a8091282e217c25790490a66154497389b8933f0254049809106620cd437086770a6125fe094943e88db1854236496b804226f42f188a6924b249401049618a7e15044b091ed12fd22ee29d920d23da2642357c095011e02443578e231175256e45d8909019e033404780910d6617cc2f7905b0e0a46b417681eb19ea18c245dc095011e0244357905688db15341da846c9173008444385e30bba22e467a88ba92a700844b585e3112524f601089530bc62242493c20519e9249649b85e3111d245e1d78e4a9207025404783ab08cd2176308863680431aa401089b488af1ae406780cb012a02449b940218dea47b44b980210a7a14e47cf40219206217446191ed12e6274c010809107ba41244ad899f084a18144768683013613243e8845707fa116242ed1ed12e6274c048904913b224f430280cd019600a4049899f0a72217448b892490bb0cfc42e45938cfe164a481c0cf139622ac2ec86f71386) (ReplayFast.packedGroup 6 0x6ac4a0492ba00611d423b89411ffd08b607c8f9b2006037c063822d1fe6288449582229443037c07c8f9b200608b47f980c714523ffc5108222945303e47cd900301be3df2510c0df01f23e6c0198159034e017c06483e307ca425494289af141347147fd492b9c8238f423a84771ffe22ec803422d811605640d3829b045a2104979847708f23fec4959006940f05440ac814f1fd9156623b81ab0ab1281623b92d6938b01b44e249f981f23fdc4f79009046608e47f991e31fe127be07c807b200a056c4f089d58dee273e32089c78dba26124e2c48d03863dbc19490d6938716bc80449bd8fae1f4c92293569373019c07c80dc936b06a414b834e935f022c14e925e934b0f3c4cdc5b12011205e0f081d9050a03e4154881706e63b641464997805607647f8899103c20074040900903ca103c2d28fa11326456474f8aee93273fd47f88ff7050a09744c9499183c207ac07c8ff7050a26424c9c23914cd26460f08ff504ba390471e88bb0ada402411c8a6492ef03b403a47cd8f9a13fa4bac0f3093525b61f7900492d7120c1e9476f853e1dba4b3c4890709258e1b583671ffe3ff420787ac92c3022c982495b9fea3aac7f74955846640224a9c7bf201124c649887d68e6703bc399493d8042402249dc1a712751cce0d5825484ef11e480142558b5e08cc13b808b0112002c7fa8fef192e0ca4158825b04a909de14a80630c3e4a7c8f981cf03aa3fc412d8ff504ee3d64399832516ad19762d7893d0cb925267f6894189ca401a49ec00100163932383c08d08e61c1a49dc4e51fd924e67f68f791e3121464288ff88f7f03cc2d683f108ea1efc1e949378fae126a498d25b07a524be7cd83f7200921460d281ab03523fbc8038ffb09be139c7208e3d10a250e47f9485189ca3aac7fa8fff26ca05a47cd900507ee0544428892b917a402a428c8511ee2001c7434851890616d40ea808b054601a40318e411c7a21441e7822d24b64b7c7f8871901d2497c49581511d1a01cc7fe8037034a06ac0d48fef200e3fec048811109ce137c0ef832706f600d2495d365124f06947f74925a01208bc7f88e211ff124860b48ff886cb16d41b2848307a9247677f8fac900f2f7c7a988069237246c7ee83f3224d246e1f383ed1fcd244e690905092234c8c68c490f984e335419e8c7c921331dc68d833d199d231e4638c250692323a463c343067e304a45fcc2706860cfc60a48bb89ba138c8e448a18efa2884514477d914228623abd2cf26491cae44c8c2306923232388c4af09dd0cce19b83328db311dc1de465f8132381225ec1291751129667f81291761125e7bf907885f70bec840844d20050bee22884452001074e0768c0b11a9051e2b3915c8237491407f4099823602640a3868927e2074a0a3c4bd01320b3417d8493028e3d2218fc3db27650bee25e809902361a240b7804d026d026604c872a83a71a1418681d2857b11d41f7849a83ff007c1f14099897a0262092c01d014d026604c811b0d12049477c81d3894a0bec7a44125863e049411d8f4a824b0544074831f013209d478d81d3007a0b3412d80710e221c643ab87c903fe0af422181251e8222fc7a28f4708e6125c1f283f30efa3d0a15ecea31e8204962c88f4a8133026425e8e50813322ec0768125063e00f432f80730e221c7408d825b057a397c2218449097a0262330c1a70285026636c86890cc23d047a28379013122ee34286891176049408d868904b6242409b801f00b6397407082bd08861b6434486610132231a484ce8503363972466c0e10579231e7af844d1ef5026621d8d9d087e036404c81890a5922fe02b86870d12233232dc44511aa17cc21cc7d50e3610b218fc0e9024a10e408d86870d120b2c12d831f1de23d7c95a827100ba22fc72e88c725960af218fc43902361a2418f89090cb639540cd933b1cfd196e343805d041600943448271118e0f14221811b04b622fc99d82bd1c7a00ec03987190f92196c0c98e448cb720cc24b8e6308e206f432d49098d123b94724819b1ce2236602d8136863f10e4343868904fe3b9402b831f119b0de48d3431f887209fc7728057063e046c3448eed119a01cc01d81371ce1233623987190f92408c77a4439807e10e413f8ef107fe0c7c03992850e321f5c46688d51dd9233613f8ef102361a243e488331dee1224466843d014604dc4dd8e7103263ada466c527119a3ada18fc685063d233634481931ce223260298136887300fc1c5811b0db21a24309846f1192397472483ff04e222fc46380730e321f244198e63119a124446a8e590872149c7228193267638f246ac44527d9233673484791b3a125c2228e589193046c12d8125007e1a144648ef11cbe1c7c9428073063f054418f48c9807e1a2445f80730e22066c38e933b1cbe3a1245fc68902a2057c7b984a48cbf058c45f465d854608d4383465b8d0e1b6c16686131cca1c0c04791d882371a14183865b0d12046c0a881328237046c32d81090d0e4d0c76e810b1d8203a475080fd12ce049484a465b8cb61a14818465b823601bc01180290cb6198417d84a5134a05244fc8e64894b1a141868e78877b03b4716414785f639e208dc2cd00361cac04083bd004600a432f865b0d9e0b2c3098637023618b406e92470d9e18dc0a3865b0cc21714278411b9192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f418783291fde3e6439e925b12da2692605cf9b0812302c7fb900901e2308484a80771fe208d48af8ff2984311dc0788e2a98173e6c204847701e24024a0787a912e910e623c900105f61cc42f9836708712a8e0d58a04902f16bc151823504321d943e48816954303c4042c08500e5275623c82a524bd271611893cc879f0f3c4cbd25b13271f5c419493da5be3ff4452929b1ffd248624a84430cba4572452c3e501e2127422190448e6303c480082fb27d919862478025055a24f44dc465d8a061552234c2b904bb00941ad41b981d2058c039414788d20f32024d009028e0dfc80083771ffa0d8c801846705f611cc80183fd01e234b424a87d70f7a01247f8872713a9051e246932709ca40147f681471fe617148059009004208748018479037108760128291053209720dcc1a700c203c420389bd0935051e804821d200612340128021028e06e4148829504bb26e47fb41b9a64e16ac2728fed034e06e47fd80f112c248447fa89c51fdd087680184e51fda069c99385ab08f2402c8048147037222f47fd41b985ea4ccc10e4147845e08cc7f887271fed00960a38f9b004a0f9480180c5200a1eb41fd8ffc828f009405ad003010b102c8044025a00a00947f99003016a11dc80381c31ff607047f681bd1ed602147ff8473200203c40ad8e6d0e721f2424e8443028d02d680181a3016a3fec0df81bb03863fb47b5900705e24a0439c87c9106502d680180f104ba02d40128ff300c6068c15081b91fda07045029006837300947f9900301e20a8442b40b5a00603c40128ff3011202d47f781b903763fb442b8ffa858708d4804425d8b5600947f980d901ae40242d786312015021612e808483cb0f9c70a4085a00607947f681c1200a15b404283ef029628c212ed00303ca3fb40dc8fef0112068c0128ff300c603c40df8ffb0542070480383e5140902160f28fed0382401c0df80851ff50796802900301e2302c0ad80251fe619840f2825c84cb08d4151865c84bb0bd47fd41e5834606fc0dd82651fd9009601281e51f35009616282c304ba03a402f81c1200e06fc7fd8025034601c494293f31fea26bc1e8c47720050b0e06b803d1a0d09760128fed04ba402c0f28f9b058a0b0a12ec25d18410dbe7f682f182b6401212ec1e51f363fb40ac825c84cb3dac94041e5804a068c06c80c501ae390471d8e3f1c7a089c77393f312d216ac00e81cf03ca078c4cb8ff51fe248a40408fff02a20f940a58fed114a070c0de8ffb1fde3dac19a831325022a1c3988739032e11742b3926725be2a84551883907a21284132836f05e1229601280d71dce031400e922901b2265c0a584f2804b031406b80251fda2294773801d06e324849144025818a035c773801d03b200940a892290b863e6a012d3f31fea022c06b8ee7003a089c03080c5114a02041f289930b8a009480590031ff60a7c23c83709327035c773801d018a229404083e527e63fd404582270b56068c7ff900301e211d41e988b90f8a0a748bf8ffb250206ec7b548a5a01231947cd484188ea400a1b9c1bf25a909767cd81a303b23fc401e85c304ba3fec0df81bb1fda3dac07488a484bb07847fa829d06763e6c0ec85c301163fc401e805f034603a49188373200e40240e0825d1fd90dce24083731ffd170e7f8823b2011169639c92df07a5021606280d702a20b147cd9229003a02141c2cee71fe502161628f9b02a20314802815b1fda06e47f782a100c6022404283e50346400c0788a04858b058c80242c38c36031406b8ee727e6089c0ec8ff51fe2022c14f82c30b4a0b147cd42c381ae3b9c0f282270c36036416189970fd50b0e804825d9f36035c690825d1082402c7cd80e91ff6068c06c80d700be390471e92c51fe200f40568ee727e601c42d585c30b8a3fd494291c91ffe26bc74e848120020e14803425d81ae3fdc7cd8ffb06be0a5c07489691fe20b0c12d825d1fea078412948419f3603a47fd80d710823fdc11e88310efe25a494294051fe121067cd80e9184e3fbc0de899301ae2104690c23b1a0f25a47f84841a00e12149628ff11082325e9f9808b1fe9309e4c981a31f3602246138fff0b5a120c1fc86ff18cb308411d81d91fe1309e09d8177038a390471e88bb1843035c773499381ae0a7c7fa81e11dcd23c62059002902f11c4801840b01da126a012ce411c7a17142e3900b058a40248e48f9b004a13847f6402583b23fc401e823b03c23fd414f808b056a00ac01285a501ba11c42469007200606d4205822181da08822d2c1c311e2401a162c1e103b20ad42c4801d01020b147ff840f201216947d08817059e264a162c58907921faa116c29f20160a4c7fb82c5045930569f98ff498170af43e48738962725dc11d8a29a58a3fc2510c3e5080a0f8c1bb8ffc90af06cc03082f50012497c9209287001e087a004c0090016215a17cc5ab07ca0f747ff806505f1156e8058483090a11fc7ff9007200240141ee9045232a4bc42ae872924da18849dd8dec858b17147ff900901be032406280c70182156c7cd89b920063fdc149825d04720b143c187c9057a40122adc5c51ffe402406f803d07f208ec03a855b0e1d250612e82c48ab7400c2ad847508f23ffc2e2900a8ab7400c01e85ab1282156c7ff494181be017c04585c520160a7c420834f1fda) (q (ReplayFast.packedGroup 6 0x3bc1188960816701247cd8085000a04547f68061005e1d6c9f98ee720123fdc7fa82b501de08f47fd81b3020e424c19e87810591012603a83dd01660454018801b009202040649185096613ba042c1151fda05147fd82f10109051603a8005022a3fb417a83711fe502160428f9b08e201d408a8fed004600a4012814501ba0ae42ad414593f2012405ad00308ee401a059c11506dd021608a80b31ef20212059c471005200bc01280b3018e402411e82351fee45647f940b39dce05fa042c085016602d403b4085817604547f680fd10d101d680181151fda069c0188075022a05147cd8f7901e20f8c1f28fed01fa4a04042917f0e2a109c03b817f85863fca0a2c03100ea0f8c1f281151fda03f420782f11ffa069c94087390f9222943984085806201d41f183e5022a3fb405e80fd010a4a047b4917f00024f2a042c1151ef101d608a8fed017a03f4238848d090e401c8009003036a0234078836f1ed1001608a8fed017a03f40028471091a121c8039001200606d404680f124810016801803100ea0f8c2d581151fda02f40788145200e40142de8f9b035e05fc7bc84091fee1cdc8bf808524061c547f98073000a087a2dec15b009106be802811502fe45fc7bc84090e2a16f20a2c0f1006201d41f185ab096604547f680bd01fa390471e81b508ee490404480091fde3fcc08b85be80eb04541f2814522fe1c540d78f9b00ea3fcc0428ff71ef216f6077940f2011109e017847911a6402a042c02f010a0aa42de4075835e3e6c0a2917f0e2a1cdc90183e5017a109c03a8ff7016602120d7c1450e721f241f2840f20063ff4802893d0e6101d61f280bd058606bc03a4427846227140d7c005042d051608a8fed034e05120bfc1151fda03f47bc8140828b04547f680fd0289021608a8fed00c202f407e808505560a9c7fd8ff50366022c4298c2724bd04f6904863e810b04547f680bd01fa008c014802501ba26e406f90031f3605640d3813d248645fc00087150109041e0bf8ff7020e3fcc15489a4820f04547f681b30116018405e82f5035e11c4246848f020e401c80592c31d3106be08a8fed05ea07540bf8ff70366022c03080bd01fa00a442987690f4e497c12583510c42402c15686611f3640240ac8e21240d05fe0bf8fef0232045c0178e411c7a06bc6328ff286271cdc2f88e94835f04547f681b3017a03f40ea82f510a61da43d392c1069a0b04177876122fe49ea0bfc1151fda06cc07e81af02fe140c37f80fd022a3fb40d981af02fe02f4045850306263fcc17a81d52482213c2138e46862702f408a8fed0366018418990930f8600bc469900b0e7a16ac8ca90010be618a239ec02f04490c4e01788d3201611fc37f41af822a3fb40d9808b00c202f439f8107035e3fcc39e82b706251cf601785bd84460dc62e2831384ee402a0d7c7410be21db439e928703aa0bd441c821705821d8a08ac0bd01fa00c40888fef011206bc493811520160ab415c82b3056e3fdc7fd8ff51fe603bc189806306e23ffc27290071f2e40047cc847d24310dc60d7811520160adc7f985bd05663fd40ea80bd0036031c1568ff706e2266c10c437184620dc47cd45bd835e045480582b71fe6018c0888fef05723fec1598ff506260ab47fb80ef124e036c04480bd01fa00c43ae9287244a389492f4115835e04547fb82a705523fd47f985bd0eba21442d59265124a0b0c7cd48518b7a1d740d781151fee0aa47f9806302223fbc1538ff503aa249c04480bd10a24b644e18fff252e249466ac0e91f35270e0d781151fee0aa47f981111fde0aac7fd82a71fea0c4c08983352332401c80486e90b5e33522dec1111fde06bc08a8ff705563fec1538ff506260aa47f981d5124e036c05e80fd0062499c912824b02fe17cc7114115822a044c0178e411c7a270c7f985bd1ffe31962df82248b7b270c7f980ef18ca3e6c68381111fde044c08a80bd005e16f41124d07847a4022632c1af018e006c1b849c392aa249c0d781111fde022405e8c65200e12144e1806301de228c3c089611fea0ac46834c6590a2018c0778927035e04447f78089017a228c3c0920318ca341e4188ffa98cb0ac47fa81d5252e3192493c111124d06be01281af125f0d6c7fd43659c4240220d7c1111fde044c07e802f06760d94683873f035e12442458e07200d06be683873f06ca309c0888fef067626947f98115022600a40178e411c7a387c2d585c11ffe4024710892f035e02f407e803106262584712c17f08f6388e2818441200138860128233046a3fdc4dc8f9a9c3f18c41b24e07a0023e64189892e9a43110421d85470a59341e61381111fde06bc4d28ff300c6022405e892b020d31962728ffe86cb0d94613c0f1200524be2e38ff486cb402c0888fef035e26947f98063011202f4428810724be1eac92d8149184e3ffc1b28f711ffa0f949dc892e984f04447f781af09ca401c3748fc3200521460898111090a120c80391991ffd1bfe8ca90008b8f096494e82528b7f16fc2e386788b7b38f472085bd2016120c2d5808920120fe442886fe817b02f414889a5805e3b9a2dec5bd275502f61488023005200bc0128ff3052a0a6c7fb8ff5017a399412940bd9fe60a847fd8291004a0d64151900b091640042478fff06d61244803900305363fd41508ffb017a) (ReplayFast.packedGroup 6 0x16ac4988974815b02dc7ff9009004202b47f98145018e032407c8e211fee04f48014145816e3ffc80480ad1fe616c4004900b0042019c01281071fee0ab40a2900301ba400423a83f109220dac1e79006820f3fcc05b90090042019c012817f01ba041c801417fa01208cc05b8fff0b62002480582b305723fd47fd81af24c9051e0289228815b0024056900a816f4024004900b0cc23fdc0bf80b71fe208e40ff87db0f0220c450440b7816e4024004900b0cc23fdc0bf9003018e03bc0278fe51fe6018c14a823303fe1f6c3c08831028e3fec7f681a713f23cc4041900102a211cc4de41ff816e4024004900b0cc23fdc0bf900301de123c0ff83e307ca27bc4198948816f4024004900b0cc23fdc80180ef0042019c00285ab0b8a3fcc14a8233016e1dfc3c192870f9208640e781d11fe2013c01a81ff86ee0dfc7fe900107fa235205bc009201619847fb90090b8a3fcc1199003028e3fb405b900482ff0024805848f20120084033802502fe03720d7d2870efe20c20bfc00920160ae47fd81a905663fd404586611fee402415b8ff30466018c14880ef200620c43bf877b250e0d3c177847705ea2522004d0090042019c00280090b5616bc2d68ff31ffe45847fa900301e211e40d78ff1009e07647f28035018e0d8c1bb837f02fe3ff480083e50cb506be80480090b5a3ffc2d78ff30b5606bc0638991044506be80480090b5616b47ff900308f203c42d78ff322c23fd414f8021004a05fc1f2840f1ffa126c21c87db090e1e048ac8ff7047225020bfc0811eb607fa004d003200a00247ff900907e203c424189310579002680480090192121c801900127463fdc0bf83db0e4e1eb47fe84671efe34fc7d083fd1a5d05fe30d800920064e8c7fb817f091a401c24390011c7638fc0d7821b0c26183c3088b6b1bbe36046f381f30af60bec516421b8c3618dc369846b1a1e37ac6c086e90a82111c8ab417f891a05fc57881af8dce1bdc4c3417f890e400480180c920120f6c39387ad1f42119c7bf8d3f15a50026804802100ce0014004817f1fee08cc11c8ff31fe2013c0ec803506ee0e0c9fb417f80124024010821d00ce009407c8703137245647fa82ab1fe6022c0ea89251ff6018c7f681a905ea400c10f80f1250e2752004d009004200940048ff327463fdc07c915880134024010821d0012401c0d581af1ff6086c7fb80ef02fe20c210dc009200e06bc7fd86e9090a4024010821d00ce009407c87031fea49943b287df0c5506be2429009004200943998ff7055626e2004c93b2012008410e80091fee03bc0bf88311ff609dc12a417f80c640240108067000a1dfc3bd92871d52086494c9001039e3fc41bf804f006900268048021043a019c01280f90e0626e47fa82ab1ff605fc17a8ff91fda05a4004417fa4ca1d84961875d0e3603e40028025035e086c2ab817f06a1086e932875d24ce075419f824b0c42309c4b041af800a0094287834d02ff3fbc18791d30a06149c800847f12c610c20a3c00510623fec7fc8169251904f614a847507e216c44ba87d724b64a1c70640b7816e069c14a8063201203bc0108067080e281480385bd13de04f423c84732016400470c88a51ff64fec3ed413d852a018c96b40b7834e0a5403180ef201202dc802840702b626f44ba400d88ea069c0ad83ef027a003445c413d82b60fbc09e414589160ab44dc413d834e051a08cc47512da25d2083cfff1fe60a5403280f108e2254c805848b09224004803808d06d625b40834115a016122c8008491200e25b41b5808d00ca03c423881e11fea0a4c083c1ab243502f67fb80ef091e121c8059001044607640f08ff11fea08e41be40b39c8238f445d8224810b00f40dc4075846203bc0028025250a281c03b40499fda06cc49c401380de3352004c005004a053a002c0051ffe21040428009201601d461381151fda02f407e81a7020d00260049007010a309c0028fff022a3fb405e80fd003600a401280131fee400c0d38f7d1f3626e407c8489245240040a8808d1ed1004e0028fff00923fcc2da8c27022a3fb405e8955034e004a042c0491fe600147ff81151fda02f46138085201616d442b8ffb05563fdc4a99002810b01247f981151fda02f407e82b905663fec7fa81b305ea086a024c9a50e7a0abc7fa808b017a0aa47fb80ef022a3fb403082b51ff606cc92f924501fa006c7b4882502a23e6c17c8082801300247f98115000a15440248fef023200bc1338224801304547f6800905ea02147fd4009800a3ffc059900b0b6a04547f681b5017a03f46138009248102160428ff7000a3ffc059900b0b6a097408a8fed01fa0a9c1558ff51ff60bd409e93d0816702147fb82ad016601d60248fef006200bc045808d1fea01d480040b3984e04547f681b5017a03f492082f508d23fea042c1151fda06d405e80fd01de02cc8058085020f0bc47b44085805e022c7fa8085283502ce07781151fda06d40028fff017a16d44aa8012810b01247f781151fda03f418783291ff60bd418993d080eb122c12c81870881004e3e3801307a9012608a817727624f94002c1151fda069c0598ff300923e6c16180310052008c00d81151fda001417a8ffb017a01d42d5808500923e6c083802506a62d9c80180f112c23fd47558e42820f0aac1588ff71fea))) (q (ReplayFast.packedGroup 6 0x168a2e1c6a9060d16fe09683b109ad16f612791888b5b0e7c269459787ba1a7425384ea8b2b19f43a3455b8c323b2a2abc6872575147e33f85d70af218248bd93008a1f39f482284f2899b05dc8244487890e15b2125c6890495121e4e386f70c6e2614248861b0a6a152c2a18bcb0dea300c33e89c70aa21bdc47188e70ac63014973885f0c8239943bb876a88ff0ed42fb446990aa13c210dc21b2259111e09489a688731a74278443182523402137c09b0a82452c13744278cfe1a0469e43f18b1209621eac3ab25910f4e045928a87a33a9c99d43cf89e204248ed438588f24d7a0acd08f02b23ef21c1c69106fb19f48f3437183ee0dbe34187670d8a1fb43c883690b2d0d9642f87890f3a14640c9937886a70e2c08e913c86a3081c105861325c50d364028306862f11d47be43138c6a394a181c3ab202d0be62ea868f24e90bd68e3885f0f3a1e6c8218318845b1224116418f8312063c0de852a85e300bc0198c2d1dc60f0a177c2ef024604a44ff42ef948e04845ec42c988de151c2208466858b0cf41a48cea85871c143268594856b17e43d08316855f0bdc994832c851350b48c1427780a6029a133cacd0bc6357a041c04f0105097635b897c84ab184437b914884971bdc79d423d8c0623da11bc68322ad08d6346869118cd08b61bc8440843f00c440a421d94a236a210dc91b07fe3f8a10cc29b12c1085e16993bc8427129c4a841ff8a7e04a495484cc8367183448f41b18c1a026c2a0851e835f0ea498b417f8c2e169a0a2c6670cd23bba09ed1b910190466121941e822b3bf449f40bd86862f7a059c53f1b59021636986d108c901d635a86811bad01c60a881331f4d0126085818a8027422c0ca900e801f1df445083430692286a005c0f11c6900262338619232a151c237400580123fcc03a8fed000a004c02492c51fe208b460a4009800a0a847fd8013018e0972002c005017601d47f6801301be032406380c100123e6c13b9003201611dc0058159200e3fcc45e8ffb06ca4bca005c8411ffe11dc23c9007201617140594005800a002c7f9800f00123e6c8f185c2801f003c0a883051ff1002e03a80091f363de4005800f800a003c045808912b5003e03a8fed0026069c06f80091f36017c97e400b8026032406380c106c9001603a8fed0026037c0048f9b1ff606cc0ac80051fe60b0c9794005800a3fdc7fd80091f364b147f8803d002601d47f68159200606cc06f805f27e63fd44d79285154100160048f9b1a0e004c06f80091f36017c03a8fed1ff606cc005925f250e49140028ff305ea0454007927a800b00247cd8005007a3fc40ec8013004b031c773400580ea3fb47fd81b300123e6c02f801301be002c0028025140e48c2005cffb00ea3fb400980c7011600040058ff5010a3fc40ed80bd00e21c3c915811512d23fca08ac2f5042d02f600980c700123e6c118838480e3004c06f80091f3600140128a0700e1021603a8fed1ff600247cd8237192e3fcc17a888a80eb00247cd82c5009201d47f993450d3a021203ac013017a3ffc27290070356400c23b900500123e6c204856d00ea037c02f8115027a0f745618c35129e046209ecaf118d6219408cc213069d045680180bd1ffe40142729007001216ac60540bd80ea487c80180091f360fcc23a899b07a5021603a921f0026012480180c700123e6c7208e3d268a16ac94184e11ffe24ac76d4075a00a00247cd804900ea3fcc38790030812021451440758e1e00247cd82c30026400c06f80091f364014204816300ed0126009800901f5004e8018049017a3fcc00980091f36401420480750fae25d205ac03f07fe25da024d00307a2401c00980bd1fe60a5407780091f3608c405a80491ff604547ff806d08f211cc8059001012a386205ac1151ffe139405a4115a006004c05e8ff3052a00247cd823101de0fcc23a899b0df102f605e82b72742004a05ed00300d6004c15d80252012008406e8119017a3ffc3df8115044504668048013057604647ff85c50c7504662d580091f36102c00987bf2016124424590072002265c3f040139fee004c80441078be61dba069c2a7119d02de9f992c5051902b61f989768027004c2d581450026008401285af0b62402c7ff82ad0511004e056801301a60972009c0091f3601ac7f9823500d2004c7fd82a1009102b60048f9b015a08d411d8a291fe502b6056900b00123e6c01280b71fe6041c3818ff519aa4994915870f023200244788f9a816f02dc010802522b20f847ff900301e204f451440b7816e05169a28ff2827b00247cd83f9007a11c418140b7815a402c0048f9b004a0a8c08387031fea3354932922b0e1e04f47ff8483016d04f60048f9b144200247cd8119858a01da083c2a300123e6c2388c27016e3ffc24684872006401c800840b0e0e205c0d881b703aa3fbc7fd8ff506523e1c0e88ff0816f0fe437c40ad8042009415680dd200600247cd848b2002123c7ff87e125be1c6492d808d0922401c238840b01e20ab40568ff3162600247cd803d145102b60128f8f125d0026012806720120084004900b015a04f405b8ff7055a18b406e40b7a00604f405685ab016e3ffc004900b20120084033802508ea0fc408382b701ba122c08c90010fae0daca29413d815a402407c8ff7200602dc7ff83f108ea) (q (ReplayFast.packedGroup 6 0x331c91e8c710d6e146419e8b2b0f0e49e40cb93fe8f7f0b5435b90dd1e41063e37084af0f7e14b43548337031e344c2a88bf3198a0d94637418f831e2ea419b8c8d05aa1ac437087bf022a15944bf8cf68acb3234257852d0aa23c8408e8ba905aa308c174834910b61e1a0c7c6e1095e1efc2968551066e1b5436f818f102a2e6c433833f0f6a0d8415d8640831f1b8425787bf0a5a15440c792dd05aa213c42f878903260ba20c7c18f0dc212bc3df852d0aa20cdc9fe8541194e385c64f889920e2254465f418f8cfa1ac437084af0f7e14b42b385650aa204549db876b10be4b9c44d818e8f7f0cdc08a84af0dc24edc0bb87bf0aa215942b3932b0312008c3e3867d10821ac4428876b10be4b9c0c7c61b031d214619b853f10aa21447908cf690ab3c845ea4851909e3c849fe484fa5ba4af49ca4841866e331c5fa86b7022a0cdc16a87bf26563c844bf8dae8f8f1aa46f883370f7e4cac2a881770d5204543e34839a4f2192c9bc47c79e421ac417280b30ed61c14426885f235a49e466287c7067e4e449bc47c7894a14645d847bf866e39f4388467b8d6e19ea3bfc33d27fd063e36a86df031d1cf616a81f70e7913b625784ec8cf714fc0948cb48c5714fc67b42478bda091a18ecda70c0636aa0c7ce650c7104f667693ef174504560c787c7066e1b8436a825b0c5619ec08a813d063a2344653431d8dc21b5446886a928622e6c1698cad063a1e443bf884719b649b489c443190aa121a09ec6e10d861b546438c89172a234409486a92862459c93990da822b19ec31583370dc20d540c787c70daa1b7c08a8431069204f446886a9286220e209ec34919da2e8c3df81290aa204f428c44ed89da14aa41cc30724e643b2218c6e10d861b5467988d1176610c468086a92862349c93690da822b19ec31583370dc20d540c787c70dbe0cf408a87bf0aa215741b2884128621aa493693c49037052497a436585b20d9446547bf9d9a05dc73e881b22da22c208ac67b067a1f1c08a8bc70aba1efa08ac7c70dc220e431586a90cf6063c25786d511a250c44298bf317b6045241ccbf50fc22f4233dc62b031e1f1c37086d5109e1b8436a88d117161aa462881290d8631bc86d943117ad18ae33d862b0fc231a43018c6c8fc3157465c462b8fc2214433d825b1072180c42b85510aba232c42f88610f121e5c3158bec90af1b8419b8ecd1972214c65f4839831e12bc19b86e104b6121c169877f05d2215442988390a5921560948cae8fc32ebc42886e1066e063c25788550a5a154442b82d30fc2180c67e8c9302520d2443247e185a61f7c3f088659346203242ac8510cf6215442bcc250c0630a242ac33710a6323c3018c9290a71a540bb86d5069220643d288670dda186c42e485190a2346c3018d2490a30cdc0c788510c0636dc6678bfd18ee04a48fc878724f24f0c0bb90491bc9214633d88510aba37ba428ccb91bdd19ee19b87c7031e19ec67988419aea2f446558c4d02520b4c174878724f24f0c0bb90491b0d19ee3e3818f066e1b8433d8c1d19da2e8c64382d302520d241748787227e49e440688190aa24d3a33dc6d50f8e1b8433d8841109f234462248418c06121c12d877f0f7e20e62a888cb10c21e5c315477f86861a5436a86df0f0e1e2489f87b1270a1bb233dc8d11afd18ae1698fb11e1e4ac48d182e901fe03bc1158469852a395a0c7c4af0dc20cdc36a818f1c2e18ac784846905121ca4798462b860e063c37083370c561b5433d83550efe385c2578f0909a62344276811d08be4cac8b287df0c06121c6f78af320ce37b23a6c0a3025d19ee257943725e1063e25783370dc2063c7908289023a1b544688e4b073e201431587c7066e361465387c7178e35fc28c8791108e1f1c2578603232236749cf8d90831f18ac19b86e10cf612bc144818f27f21362234c69b08d21d32315c6e10daa24b41d3862b02f220e214ec2a1053a42da315c6e1066e24b41da83a7095e3c8431582891b3a043a41cc4af276e3c24468889b0f4d20c6751828489db12bc7668e7d09d91f1e3e384430f7e159425786e1276e157444d85671cca1b547964817a78e4b723acc2930eb11f9e3f382ea902b2e6c5d492dd17e91f860948cf88fbf231c48447c78f8e157430486051bc11f1e22187bf895e1b8419b850f9d9a143c295439b8cd6198c33886770735172e33a866b0ce219dc8a185ca831f063c29847a7825604b401a47a196fe46ba3c1c5490add0036078800c857b03c415e445d8d1211723bfc437278109a6303826881d7022c07546ff8d621bfa3bec53f1d9108c61188f928ef711ec969423b881608ea0f2c47503c91db63088e4e8ed30384a00476582ca464a3b1c0392839161e34e85868ec31514767475d8cda1994a1947479e9e1ae497d44bf8c0612fa3a0c48927111cfe30990d48e7b180c78646ab8de61aaa322c6830c891cce3048e0a8c9f1a0432747318a7e26aa383c53f1e5d1bfe34190888df3152c2ba46e98bc22be2373c09f26051986103820b03b6509a326c4a71202062a31fc059238118ae097813300b624b211dc03d047625da310c52722ed0ace1598eb88437086c48d83f707de0fa47ed421b8436188420183fb1fc1188689184091fb1086e10d91248bf34b3487c45f18a9618541d58464890f121c5f845c58b0a) (ReplayFast.packedGroup 6 0x175c58142dd8cea19ac33886770b9e3bac16e439b85620e6a327c64f05d2194432b93548fcf1a1c35d895720bd133e3449255099e18fa35ec04d010102c605886bc8f831f9c3e04005832a064c00247e78336064c80846158d963c221e0c2b71e124bc436e92f707810ade1e183bf0c2a4bda012c04f03b20adc0124447888e04a43f345238a4612249a345a58b4a4a0247bc337065923c633f86811b69239e3098ec691af152426d48d3a26e136215bc2b703b21044469863b11ae457a471c7a709ad236e88f828a896b12dc25a803491af013c105858127ed235630c9168856f235415b896891ab076499f840f009e082c2ce87ea919f11e424d446388c63a8a463c055041522ee35886b719b522e60ae8c0e834b069c0d2908c82ab05547e348b78d0614fc0949256916b384c20385949163122c21d48a5a2da47a2450c093116908d62bc81f7046922663448e1a911744e48a0831a8f9b1f348b6486b89ee2d1a434c6b10c450096012808090b7504c55548578306159c76642db85b62a140f981f7164521462a08d2e8a3f1ac428f481786aa2d9c6e247f3a30224523e3c08b0526497a397c6f70a96190423580f70d41149630b87c702f20e8228ec5252656147426a46a188d64c7c23245998b3236343068b748b33182c3048b58897b41f45ba86071bf1113e10f88b6868f1b5436f8cf504fa190211ac5d90b3104562b28043022a1aa435084bd066e33143708347089e047411a444f9b9205f42278c6e868f37240be93bf0f0e49e41a346a18086159436a88051a25145e3bf91a9283112f635484bc8a2719fc39744bd808615945f9444fa3f246dc3bf4347a72a37c211acf091b59010e11a804310ae214425e8565068e179c5594347a13a345211ac85110ae0b5435b84bd0aca045428c87870fe649e41a3909d260e192411a853b02fa2cac75d85170bde37ba1a3c115097a214442b80430a321e1c93c86330f121ec489f825b0aca179c1a386a115ee205c9ca833f257e1bb40d581cb02fa38241498485131e47ca1a3c115097a214442b85190f0e49e43f982d50d6e15948988649046a14ec0be8b2b1d76145c2f788688087214442b82d5097a159408a86e104b6216c227901919c6340c499891702fa33dc2508c230a321e1c3c787f324f21d243f28ead0a260c640d084cb08fa06dc1a380e3008521062ee8ab2889f1594428885705aa12f408a825b089e05f411a921d10823172227c44f10a212f442b85190f0e49e43bf8565022a3172227c851097a215c28c878724f20b549ca878f0e921fcc42d86b70aca1b8429d8b2b0342025c6ab891710d6113c7568dae90d7214425e88570a321e1c93c93950aca361c37086df1da5216e4288857097a159408a885b1a1a370c0be85190f0e49e49ca8de490b7214425e856510b62acc8338d1490b7214425e88570a321e1c93c885b0c06159408a886902fa371a434d3951bdd216e428885705aa1adc25e8565022a216c66893070a7608d242dc5e316561c2442d853b1a8d216e70b8ae690af21442b28115066e1b848378cb30d6a216c25388572242304242bc3370aca215c65f86031985215e42d84a7066e15944a8885690cb19f4842485b8aca0cdc25e8851022a41bc65690db26ba32cc35a86df10b6219465f943110af215c6534865866e2a948338cc690b719f43b58705107a46b43f182ed0eea4e1c0f5838b0b5232fa42bc605198521564498ca490a3159419b8b9b0aca04545f0817d1752214442a87950f6220f45c582d9237e29ea42ac79d27fe2e2a428c33d1715213e4278bbd0bce29fa25ec56510a212f45c548538d1e1774352485182521594370811d1e1212f4628418f81ce063a25ec851066e12f42b28129173521463708337097a04742b28f09195912f62b28851023a1b8478484bd19ed214612d833d10a203fa234c30702dd03fe19e82d90d221e543d8883d237e0bf417f836101fe03bc23448518f3a064c9ff484f8bba49f2420c33d05b245d417487870f221e243c99279108e1ec45f393ff237e0d8414a81a50206056c0778e5725010d661ac82ab10d51f1e3e385a0902b00c400f81368623005c011806706211fe63fc85e30bce33923fcc7f915691f3699392f48f8f3b4410185a88f7f05e46e9467b8f9a1ce22ffc69f060d0bd60be853b05e9159637086d50ae90d965c1812918190c4609b8170831f1124239824482470c44091812117b9045636a86e111a217fc19b81150d52063c33d83650d3a1b8440a87c7191a308c3df85410aca214c67748158bfe0cdc354818f0cf60d9434e8bef17362e2c4db8a7a8f8f1b8491e88990d6212bc3e38cc1182244842a08ca709a625441c5901f197d1f1e3df819d0a321e1c0cb93e28bff0cdc08a86a9031e19ec1b2869d0d162fd46638deb247a1efc2ff8e171aae176c0ce930686cb37c437092cf17e633146898c6f247a0d942a88ecd1e1205dc08e93c88cf70cdc08a86a9031e1a2c34e867b0d620b9412d87c717e62ea45ea8bef1736235c46d8b8b113214fc4db88492886455c24282990356072c8f947c7866e045433d86b1247a1f1c4bf8cac8f8f0cdc91e81150cf61ac44bf818f0d520cdc08a869d0cf636b46d48c51136e2b6a0c7c337022a063c3e3867b97ea331c33d8dae8f8f0454370818f1e12047468a8bf5066e)))) (q (q (ReplayFast.packedGroup 6 0x2b0a40cceaf0ed51f7637b83610576273a3d1c5e70bc213dc56e479f8dba1b4c31c44d98c7e13623bfca49247e28ea3a4c62d07b61742386c54123651be6306826e8b6b0e7c3d3451d8eaa3d4c95f44b18762392a17fc6b123ad0bd635886b31bf509862a08c2e84bb12c449c4131821604c2123c91b08b903fe07f8d5501fe328c61e82d91aba19fc6b486f7177e097412386031ac909762ff8d4312fe18242768d34848f152461e83490d2a17fc4b0821112ee352a108d3a7109106862a88782832f0e2c97641038a7e34ea07fc2c501fe040c0d08197193e338c3488d4f0422154417a91bb1a8e217c7908789023a2232108c24710321e74108424782ee05f49968d46832f040c34882c50cfa1bdc2a48247032e2d942a882f511a233820cbc2d90a921bdc34885ff04ba15bc2a892ff237617542f1885f10c21e743cb941f27fe0bf40cb8261104e180c40e425d8a921bdc2b784ed0aa2147417a85b51a91091e2a486f70bfe32842b784ed0aa232648dd86090a821c320d0cd5f1aae1a442ff84ed1a6e18242a0898f06f9040e1628c3f186e30d4346867d0dee1524276856f185e15443048541109103fe1628103048e097407f935d24e6353c69d853f0342180c6a941a18cfa46c44178551042103fe16282ff05b203fc0d08cdf0a7e1be43048cdd19721f842a882f519c11be633e85ff0b2a17544ac8ce6834317fc27681a11a5218242a08260834313b40e581c705b21a442ff853f04c2182430589451286068440c879f0f4a1e7441f879710ce1ec48df893506364b741b08295090a47ca0d0c17702fa412469540ff85b21a442ff8d3d19ca14fc0e384ed04c234bc30686f910321e7c3d187a50f3a20fc3cb874910ce1ec407f8893237e24d418d92dd06c206842d785e9090a1f747d446f982ee41244a744ed8dee1be217fc6f70bfe328464d8c850a7e098430486f91931098637b867d0ed6455c417885f0576154418d856f0c361b7431c425d848e040c33e85ff194a357c6a28ceb24da14fc12e877f0f4a1b143018d6684bb05dc0be90491a99091e08182c5187e30dc6048c31186a14fc2768c3305ea154465c8c2f0c1216542f18a8a82070b14452869102061a9c41e883b0f3a1e4c17f81511aae39dc64f82d91032507c8d2830105fa06b40ea829b04c2212c34886a7107a17fc315825d104e091c554891485ff0b141aa937082072294162810302a20bfc76b893f107a15443ce89871032212c4cd42619dae211c3da893f1cee121441e85ff1a7a3394a0b83610bda09840e583d2930f17fc6508c9b282e18244c342ff8dee1a446528d5f1a8a14fc12e86090df234da081c691058a264476b893f1cee20f441d8847090a1e743c987b5132e0b6440c941f05fe0bf404481030536266c95f81c910f5266e0bb817d209233824cbcc85039228724c8cceb039228e2452c2c5187e30dc6048c310d1a24fc29f855104ba18244528c34931f178c56648a5997230ba108c2d90d221e5441e885f126a0bfc8c886ed042204ec4528d5090970b6489c8f511116467441e8847090a1e743da941f26f24afc149884a930f32e464c4977987a25b43c382d9033a0ba45df496d869244fc93c880d0aa24ffc0bb932c909703bc425496182fa14ec4b0496382524c1a276cbd70a8641242ae8e6b09da39f41bf84f284330d2416c868d111644e441e883b108e3d440d5879d0f261ed4242941f05fa4afc077821892c3213493c881892b730c427c8a0a92b31a543b588490f2a217c2a882fd05fe1bb4108813b114b186c45248938d4a2e3c3488c3e90ab14fc29d8d38858b215460d8855058a321242ac855067a224c61f444f889e36724aac28b03be231a17cc2d305f1254e1c5811d1399253e0be8d48929317746ac478d8af61e324a0c53b0a8234aa49ec5411a5923367e388cd206524ee49d893d0892111481a493da1ea114481b493ba072440422690f6846b480411a44cf895e36c200bc017099d234e00b88d29143005c45044b5802e12d2471c01711c51f9e00b87e68c7f005c31f47a7802e1e9a292c0170a49205e00b88168f7f005c3df42f1802e0bc249cc017219d24ce00b93e09263005c7ba492f802e3c92495c0171da1249e00b905e924b005c5e9491f802e4d8248dc01716cd242600b8bac8ae3005c2b84901802e3b8a44dc01721c50e8600b83a08e07005c3814899802e3dba444c0171cc9220e00b8e189103005c8b940dd802e037201ac017006921fe00b913690fb005c89d48778c1607e445b48758c162222439c6090c0634ca324c90d0c9225f2437c48724c63592328c5e30baa2b1a2ffc6b10d66359a2dac4a9280514466a191451ab90c460c38386826b18448b440d18d6a1442036c32923f501ae308889880d3048498340678a8a3c5a011c4750799005e0688023002e1aa44ac402380da019c20c40178bfe19443568873002e008c44088771136152470b92ed1f9e245c43a838b10fa21fa011c06700d205ca00bc06900ce005c08e8171097221ba00bc6ad10e612e403480170622220200bcf770aa201b403492f509720c44036806b0046005c09a888320d6418c989887f0b6a16c4739487380d2019c7d7465180d2019c0b98faf10e5177e2a489848baf19e4195940a8b9f173c2eb8df50bca358a2ebc5df0bb235722e7cacb15fa) (q (ReplayFast.packedGroup 6 0x160434e84a71e160f8400b87e706aa50920ccc5410a76310a057c0af020617dc1dd860f275e160467a80210d3a129c1f087e714be0d5403e8e8b08b902be0818199042e178417a86f70cfa13b475780af0802101c2238b1b204a2f22223c5e10cfa111c5bb90251b1d111e16986910bc219f4223854108b6066c59544478a9233c41a187830aba084429d8d78815f3abc34882f50a9225f426380ae842f178463b84ed0bc22cbc63986070cfa311c2a08e13116a100422341998bc231a40cc821709f6293a10bcbed0d22085c52741998bc20bd4634869116d2157c757878b12fa10045f681991afd157e081854d0bc231a417a868900422fb46f08de50d3a129c78482d30c0e44843809421023a04ac29d83a305d2370c2b8878712da32fa263c54f155d113e2a484a9265a14c42af844e888f2cbc6398c470d6640920ccc67d204a150420386a282071e8c67a81eb0332040c2638cdf1a8a30c45db8ac113860b4c2238a6e898f179c2c38ada82071e8c0cc8cf503d6040c27b85870d3e2f5c939926d17b62b0c1698a6f1f62111e11982058f0e1e4c8d141038f46066467a81eb0bee0e2c2c382050bce040c953868d1dae131c41e86570f120b9c5dc4205840a111a2c3c17919ea17dc02e860f0dee0a044868586888f2a6c46f8a84840b14fc3468ed7098e20f432b878905ce29ea0ccc1990f4633d40f5869d040a17fc66f8d45186235045a28bb71f2a4c2c30386230aa204ec3888854840b1e8c67a81990b02179c8ee8adb09da271a0ffc6bb19ea17dc02e85810d0e1a7422341998f4633d40f585f700ba066442284f70bfe1a7c9b48b4717b6181c45b419983321aec01087a319ea17dc02e860f0b021a1c1e88ea725b63a2c8ee8205138e07648f4862d03fe1cbc1b2c4af127107fe31680210f461a7c1838cf50bee01741c586870d3a24e495184af09c21d14220870902de41b486991030c9217bc500419983321bdc3d1835519ea07ac2fb838b0d3e0c1c0ff82c510d643b20ffc5e709ee22740ff8a971512297454392e514e106663d18a05058a1a7c19c835519b233d40f585f700ba0e2c2c086870cfa47741028307138e076479f825523d20f1c081886b0c36151c437819906c928163d185e709ee33d42fb805d0716160410281d903fe47a430d8a9d1ced270e6188fb1176d21ae2ff869f17b621ac9b4810313864d722c3c587077d270e303924e921b4b1456f8ee6888f0dec49341998332181c46f8b18833319f4223890d0d46066458b44478d4606645cc4365888e181c1b24447888e2c921b2c365121a111e58682d5088d2436121890d0ca646f21b2c3651e451cbe30783a508821cba44ec8df14f5222e4e18286904f1bdc75a47a384ce222c50286b114121e8c4138d3d113a2eea504cc3709ee314a502c6b10bc2178c4138a7515162b0444ec82f05a625fa445c5ab140a1fe476b883d108e1e243da8a070686222c2f38bbb1f6208e41b0488b9dae20ec89f88cb111612141a188470f6a1e4c41e878914fa22747d88f0f17ce0d840d38b5c940f2a4c2f38c36940b1ac42f085e314ea2a2c5608ac905a6180c4bf482789da209a111d161044527fe29f8bd493ab183c1ea83ab0b0627524dbc4b50a5510461d585f1232a10423dfc541159d0aa630b87be8447088c154828683ff2a1457281ff1559212e3d3918e8ad71524248856a8aeb15242ba435980360eec1ac89b689b314ec2a08d7a871f2afc2ee8d3086b34ebc34380210b4219cc336866709b10d1e359876b247e181c5aa42818dee183c343884b1d6a0d1c1c7916f239e0a0412a434790961a1c2fb8cf50c5a0d1c1d2825506b24d2a4fcc67d0bce176c534902515a921168ee84ed077d0a9e7258545108a13ba129c253054e427a4f7cdeb0bba2bda4d2c21d0d3e26924f2c60f004216a49cd83a0843b08742ee90a313c926e61d789b8908b070c78143118766183c01085a30ce624ac73788450da60c4478149e59b52177456d484581ae381496844c7908a131a4eec40f004a4a8a398cd010e622eca4eac46705923ce45af49cf814a482c9c649c78c1e4b2470885a2938b367401349c3a7060a2a4dcd3af00421684339858511c526de01085a90b460eec49549ab935617742f38a32935727742ed89e4934f0e9496449a5861a0bbe099906d05de177444b47cd8b061f324d1c5e70bb62bc21acc60f0d761b1c36591e106b23cb4235827f1c0902a692880a90835266e30284252715265e37b884b0c220e3c39745b59e4216d449649918a861b8a4c7c0210c26261e4448640910b19f44a28885130e177468b943b1991261e553943b15691ba644286e892ef345c2ee8ab492c317542f1860915a9253e2a08d6c90c321844a746e98dd22bba4acd32d09120a224a7caff0bba37da4a4cd890bba2b4a4a2c78b0baa178c2a08ad490c317542f18b048dd317746ef46518dd219443748949158917264308a9e851312a42a2828887c318b41f085c89287180c535493582fa2242463c11505191b5e36b86cf0c81229655e85e31a35226e53985e3175521cea10889a89b7153425584d509a60e8c3d344ab8a9a12ac43f87a7076e136a417c82f10e6356a449c7ad02d9223614388c7051521862f08aa684cf099c2f385e115fd212e37b885c905f21cc3028d2e904f1e8c40ecd4f0bc6) (ReplayFast.packedGroup 6 0x7fe50984f918a1040e1d092c8816331ac2ee8a90815302c408180a90dee3cb4307936703f902a605888610206177c05886b10206265c041869f0cfa0c1c10b80a903fe0d0c3ee87b10f661ebc40c8797227e0bd42e64103820602c404183110dd1085e4bb85d50bc62ada0ffc1ff042d0c464d883af1e221614409841485eb0d0c18d861d0b5e2f9c24341038206108c0588083043a1ba422d937b062207ac4f786b1098a177454882f514f513164f786b103d61312188c415178a279433986670292277c1884103816227bc0588bcd020602c4041845b0dd1131663582f517dd127e0c38b568363061c80d4103a6f6384c08185dd03622b5c3068a6a8847336405880830dd227bc22d937b16a2108c4208d0e88b727541818055139d040e08181b11b211166257850e889f1a741ee84a7079e3c22223cbd50a7a2f1a211c67d109a44fc346872b118a4e8c37642498d3a0f74124441f8a8231121fac53f26fd0f8629f8a0e878b14fc628438fa2f20d8419e8cc6868b0d14597860316610d16303860b18e50c863ef83450bc62294190833d15350d6602c8034868f19f434691d7068b2a742f187de86432ab42f18cce85eb3ec43c8867d16a21b12123c6b10d663202058c083252602c2120c53f0a82310208cc69d249102c605881190482178c2a08b6909da2d4a120c54114ca13b453041198a6a020c08c85e3048226143c542419c2e13b4093c53f1b4d04660418119024e14fc29d854115ba2ba47998ad2824f020c0938241048e150453b42478d2214d435f81f90f1a13143df42418a822b5a093c4ed1c2e048629f8ada8233020c29f8541024e385c54640b181623abc08c81210bc613b45b441219286299a08cc6070c1613b46f040b18232085c33e80b116aa04842f18b1b16e62cfc91f82d30f2a1ec441e91bf06862dda090c2170d22020c5338a5b14d650f416986b3093e25fc5958a630242276c89086cb048102c608c80830cfa060c382880109da421c1c58b6916da02c44ca4217965e178c52e41198d3e0c1c10380830cfa046405481ff042e178c123848711361acc16088c506862ff2123c6fb03e21e4476f86c4842f1a7c1838119010602a40ff821714fa2bec16986b3165625fc0908add048e278a10bc69f060e046404180a903fe081c33e8217090e29dc264809b0fa2409c2c88459083a109453c8e6b0161085e19081f91dbd07fe10382170bc650440ff8c46842f29c45498a8d03f207fe04d90268233020c33e81830e0a46b40ff84ed1c2e046410b85e30df62fb210bca7b06420b4c595812915b9046608c8217024d07fe709897d0d2207fc54d426f9d7e0b74843837b0789091e169867d0e0a46b4174811d0c2a09063448021094e0f742df822905ba052449c42178d66085c2f19411116e2e3210bca7120422a4a0ffc5e3282219145c641838d621acc58482f4824f2a3c629411998e6178c54b41038c1a18145bc40838106213c0c185ff0232020c093821702060e3c2a082410c0a4dac2a481fe8483020c56485dd1ac1085e10b936a83ff19f43829121235a19cc6658fb08307020c42785db0bce046404180210306184c0ff8549024e05e49d7821706b221fc5808a9515aa212c35986910c0a15044d584fb12f9060e08c8083024e07fc10b8183080e10042ed85e716021acc4fc41838106046409381ff0306085c34885db0bce020c5808a6915aa1acc303870c842f1bdc30783b51d6a45a4905841483ff020c4d141b18cfa1a9c1a3883c8307176c2f38a9482ab05243e641198106055408c8c0082ab020c4274119823217fc0418155030617740818ac905a613b44bf8605157d060e08c81550bfe020c61c8d6105a613b44bf86051a61055608c808326d5049e04186508233020c42780831802020c2f385db09ee488454a41039516177461c40af8c0a2ed2041c119015e040c01081ff0b0211fc30b81791df64ebc43f8035010624f44a0884b089e060c2238139231d020e08c81ff0206008430b93af0106160477d81b0810702bc08c81ff0b0250bc0f5810308fe049c08c81ff0d3e0c1c05782c506aa3cfc08185811df605e40108617275e00d4a1781eb10fe168423f86890d3a010c22e8017022605bc848855f0106055430d8a2314723e0c4f941b18d76091a093c5ff18762e146178c090c0a493a08cc0af020607fc23f8cf503d617dc1dd838b0c1e4ebc0108127042e086449e8118824f08642ff867d18762c9c47c88fb183630fc5c28261185e0d1c34686c5204a06cc0d8826f10be1e440798423083e17cc12086ed05da047c1a289af024e1bf2133c2891e41086610c8b430c0a2d2a10cc6070c1a34ca08cc5810bfe19f442686c524f21e447d8848716222f0408c869d094e1f9c5cb41ff8206177c40e80af820607fc10b8103015e07fc2d585e10d12152437b820d0fbe0d5430985e7140e099c2e487f904320fd43a38043049507fe05786130206008422d858102f24ebc77d83e1254a07fa2b8c3370c26249414582cb06b50f86057845b0d3e0c1c0bc81030b023bec0108613275e00d443f85e706aa4ebc67a85f70b021a24010869d07c2509400b8679022605bc44b455f8d3a47a4962928311b6031c9c143f99f963f341fc90f8898f1e9c784445b8bc2179c5774447830e113a10bc5f70776183c9d78cf50042))) (q (ReplayFast.packedGroup 6 0x184c083818300e201e415d806b0dee07f42b5842280f32184473863b128a186c1a34071806e02a400486130d760cdc12586e880d7041c190888480c70ebc20a4043837623d201bc0a90d3e0c1c0048613010649642d583e5004201c4190835521d63cfc01b80430c5a18bc03c863504fa4ad413892c5111201aca14903321a242ec0d1843d010e039c031829b21d211cc34b4079a1d6184c12d8c9d21be034c05880f32176073c14a8216808743ac1f280210c764e3c87882cb059a4ad413892c507b611e406e903321a242ec0d1808701ce0a7c0318265062a3f1c22184510892103c8229118806f02a402180c30c5e18b4054807106aa0024309808324b20c8434f830721663cfc87585ab0d120494166863500d650a421e90e9006e029c14685cb07e2117201bd0eb07ca007401b83b100f21d6c39f90e50ebe22b40e98fc6824b096c86f80d3016203cc11c90bb039e078a061c0a900e20d54004861301064964190869f060e42cc31d8ed9034a385c054807106aa1a7c18380090c26020c92c832121d643c423c863b059a16ac01081250186029c44490bb2066068c151822f03a2021c073861e834b0b2c87890b30c26496400e821d0eb61cfc87485d10146411203cc3b100f2106a038c0090106385c05481a5059a0cdc0418021024a01c20d2c0a90012184c0419259034a385c9a186130c821b4c19b8021096207541a88033049e4e0c8e28924834b02a430983370c821b4c0048083050e093c01084b110fe0694227421d803a0ec412c875b21ca434485d85910be608bc57d42178466322a0f1c2951915075643f81a5025e00d41cf88d2834b13542d687a6827b1884124410792c225243028afb0bba37ca038c0711111034e9f98ee703b20a1a061c63b004202a444482cb0b56096c9f98ee703c600cc0e7833308760c841aa90eb21d243c48688479020d02c6a0d888c80e30f7418884c8801302a430980830042002406380c501920b344c78c9d0c761b4c1ad80710dce0284147828b08de11ac0ed941b073a24c422040718012032406380a9010603144c782cd0c7618c436386d700e21a741ee826e80e305e47738118801301c405480830012008405884ed134a1ba429283d507b2206a058c00901b6020c3a48ee70b120c7a038c00901b202a430980830042049422d852502f201c41d0869f060e006c06d822701b20d6c238825b0106087405889ef00860f64259814909e213cc234866b09121244850850b1b8a171c0d282ef217643ac86890f101e2018c15181d50be60f4a038c0830152008422d85250036029c00480db024a089c06c861306b611c434f830700e21bdc0fe8881091e122c81d910721f6440c862910f21da021c073844900ca0a8406140718152020c00484830576008422d85250036029c018817901b604941138bcd01b20d6c1f286a7108e1ed409e84bb00e21cfc26281eb0a1d01c6914869f060e00842b893df01a601c445689e0827b02a40418bcd0d4e211c3da937b01b6089c06c835b07ca0cdc66c84c51d66085c1c7813c897702a40418bcd0d3e1a9c42387b5060e0aec01085250062006c06d822701b20d6c1f284bb03d609c449284c50a1f085c1c78730898b1a7c18382ef1cee24fc81990bb21d603c4043806305462a8a25dc0210a4a00c400d81790e7e24c448493df009205ba241c0830152008422d85250036029c01881790012036c30980d906b6327431d828b0922123c5ce93df09e5116e05486130106002409280d900421ba41d0c6f7110215b2092c0db0c2618b43a4863b1db23b9c09280b685e7091c8da923b205d06160c282f30a5e19dc9c042f3830a14c209ec13d0c0a2ae42ee8d1c83030cdc018801b124a2424126818101b90bbe26285dd153909269c08dc4801302a4021861301060084124852500360e8421180090d3e0c2430980430042149400d83a1043a0bba004c0830152008412485250292010c309801b07421a7c00482e105e63714085846885e70b840a480d703024e04318916d0c764cdc5e24009810602a4309804304920084292801b07421a7c183814902a205e41128bcd01fa16341f2867d19b20d54004888908d205cc85081a508b6424485d90df016227bc94082330e6e0bcc64887b90bd10bce84882f321da103c964857722da154487293590976414a22dc4c50bba2a744f74009810602a402183550d3e0c1c01082490a4a05240a881790c26006c1d0822501fa0f9406b81a30c6227bc39590f1212242ec2d7800921ce120c2d240098d3e020c0548043060e092430980210a4a006c1d0835501ae18c44f7872b00620024053843b08b606f48b244c5917e243a22dc0a901060d5434f8307004214940a4815102f2089412d83e522da4b2420780b113de142c884872b20661124466400986060eac31d92b500110e860bc81190fee4fcc3ad8f4c849302a430980830492116c02183dd07423a7c26284c989920b7633182dc89931a749c08333049e21f427a81bf26ca0cba262c69f061204cc190835520d2225c2f18a44849302a4021861301061a7c183824908b71ba4211c6f71cdd09261ee83a10492052c259887d09e6007409b91548743184c010888901ba18bc1d0431187ba092433b831087431fac2e8858927e62232188c14b270213ca17ac53f129d085e63e85dd1535) (q (ReplayFast.packedGroup 6 0x8e42dc836d0c8d108e34f8307084510463c486910cfa3c84496811d071647e44bd83d2871f1acc1c743e19e4224b4823812b025a0e9c0bc803487ab002458f837c873707ac9a9438f8c0a14f41c14301868608aa130cd6f042a2b3a058c337215a02c43d3421988da292c255895083ff2eac91d8cf8833f0cdc05840af8d221a9441e87890d6619f405791f90c0625ec3b5838b0a7624b45d340b185be093c8c48333009101a6254930d265900de22d803700d2285c27d84f91876315c6368e170a924bb40588c49122e0e2c63c92ab18e501a601b80090d2201a451386a5107644fc5298a59119615442b640d39e16067c2434069806e1a44004838f0d4900de22d8009006e01a40698301142a0f841308a0f09ee282c0ff860504322832180c069006e116c0698a0f001212fc50c40d3806e01a400480d304262834302854104c3165450c40d3806e01a40048a1501a61a3450c40d38c061acc4bd837d071614ec1cd4069806e116c00484fb09f201a460f81ff12b6034c301860518a6310410cc7e10821034e06981a50aba12bc62d939f04323152069c59518b501a622d84fb006e0024034821301a6152448b8c3f04c215c461740d384261acc61a841f188a0ebc30280d306fa1a3c635406988b613ec01b800900d24bb41c58301186e508c61f4301a5da0e2c33e8e1701622f34352897b107a48fc62340698d6631a461a80690c0614d4289837d07161a3c0698c6a84332e3c41d913f107a208430e922304d620b420e85051cd63692035c97b10221a345c9406998d230d4301844f1c96453c63540378d66002433e869100d200dc03582190d4a20f441d913f0602181c1be853f0efe290c52688cb06cb154465c43018d220024352883d0f1227b491d89e6843301ac01b8a250a7e01a44f48607001207be34886b306f901ae0e4845b09f200dc034869100122cec352883d0f1212b45d2403780d21a4435980090cfa01ac01b86a5107a084c10c838303de260c91f8a3e8433181c30289ea806f01ac034869100121a9441e88090f12129c01b92f10e0204741c591f90abd00de34886b300123abc1c186a5107a19f401b897b071624b40f7d23f0a7628f2035c0690d221acc22d800909f601ac0f785490426245c10c898312820df20f7c69100121a9441e86b30cfa084c5a881ef247e34b20f7c9170a6a0e0a035c691001201ac352883b227e20f43c4880908b613ec0f792ed1e160e2c08e8f0123f22eec5fe80b1063618745fb41ef8012142a035c0690d220024352883d00d61a44352883d0f1220249768f0b0716047478080afa3f22eaa035c78907aa3432034c6910d66002433e806900d602bc2a786a5107a07bc241923f0c0627d414089fc83df1a4435288470f6a20f43ce8789121647e40f58015148a1a1c30b8365247628ec2a5811526a6075450f40158d221a9441e878923f2242c022883b0f260b4c18088210d6619f4301857b1e3a25ec0f79417070620d408f853b0029153e34889f1144a143e1698962815f1a44004867d0d4a20f440480af247e27d497682130ad502be348800905a64ba4983406b80d21a4400486a5107a1e240358a43247627ea035c6b30a1e14d42a683830c0a28fa034c45b001201ac0e484f90d2201a45d2406b8a9e116c27d86910d6600242a486a5107a1e240358f0b122e084c4c1811d128247e4057838280d71a4400486a5107a1e24404867d25da3c2c1c5811d1e0247e45dd806b07a5153e22d84f90d2200242a7806917a9153e22d86910d660024352883d0f12142c2a785350a9a0e0c30291fd178d142e359850b0a6a1534832838280d30b4c03445718c0a1652287c50f13f515ae1c5855f9e0227f2287c6910d4a20f43c4850e8a9f13ec48b8bb90a1f153c8fc450b8d221a9441e87891012129c78484d3023a0e2c8fc8f0117d9132691d8486898b093c0f1438f907a1e241c744bb9b662b84258c1f71f6111562c0845c84571a447d8845504562f9a256c6fb1561120ea0b89f688e345dc013445b8d3e0c2c211c0092221106e2929105006227121f8c7cf111e07cc58741a3a5da0e2c780898303450f6e303860516710f565d4939716790f4e91f8bc88753181c3028b288743171c19a439b925a28421c7d1fd090d06060148180870b16043e643658d0648fa1a8c6510b9d03ce07988ce84df00ac137422f81e208ba18bc0e9062d0d1e18f89008643411c2da406d837601b218fc583134d0c5633e88f086230c941cd42f18a7e1dd2177c3290e750b0e35991bc854719fc16142a188e6196a14dc6bb124d06ce2a081b2852b01844de427f85320e1211ec6b3047909be00e82f084cb03bc4da400b8356002a124c99f125d08e63418658845f11d49f5422796fe4f7a10ec6b7249d085e29e8732841b513c49841e396fe24920eac6f70419074e309824a82730a2421d80d9027225620e8c00906f906be35c918b06c9069629f853b189d068e29d8c5e8307505c62941258a7e315a083c5411b05034e1ee869d094e0f3c4e640c3875e4bb2058c549089d02a636886d5050d029e0e19214810709fc7ab40798a7e15045e140718a7e4df2035c3a90a9a18643cc81af095a1d3423740378a822902004c0090106385c05480090c26020c01b83af1372018c0358507083501ae32086d3122d00de05480370012) (ReplayFast.packedGroup 6 0x1fdc6358a9110a620f43c4830303d649fa057c0150d6600246348b8b0c060dc454840ab80e2084c0388015001231a4289838b225d01c600a841f002a311430280150012165463840458c0618146234015802a121c004890b008a07c434882d3260e01c40948ae080e3005424382d300121a44983811d1e1601c2022c015090e0b4c0048691008a4c1c08e8071025202ba038c015090e1a4400486a5107a1e247d881eb05a64c1c08e80710156034c08340ab802a011403884870d22002435282d3260e047441e87891f6207ac0558b5101a7039409340ab802a0114243869100121a9441e878916da1bec055923b15c102ae348801500121a9441e8789090e01141c18b6d0df61ad45758015090e0b4c0048691163a4c1a038c69100121a9441e8789008a005424382d3260e047403880ab24763c2c6d940ab85a600243489307023a1a9441e8789015648ec057cf0b16c101c600a8045090e0b4c0048691260e0474352883d0f1201c4057923b25e236ca057c00901562db2022c0af04b6005434880370012121c169811f0b1a1a1c10c80d3260e06742a5804503aa10c2022c6910d4a211c3da883b0f2620f43ce878912160b4c9838045067a44d41b0822b0eb1067634880150012121c1699307006e02bc08f8219025236aa069c037002a02bc243811f04320b4c348800901a5047e00a848705a602bc34880090d4a4c1c41e8789023e04a425d411f8d22002424382d3260e047497840d392c633f2057c691015e0024352883b0f2620f43c48015090e0b4c48581eb01a6047c91d8cf515c236e49138dbe823f1a4400486a5107a1e24243923b0975034e08f869100121a9441e8789002a034a08fc009002a121c34886a5107a1e2408f8127a47636aa08fc0151b0601c401b80150012121c48581eb0d221a9441e878923f2047430b8127139a0e2c1f0804505a620ec3c98151023e26b46a98dc719ea2bcc6f381ed042a191c2bf83cb094610841ba4127875e169c33984d680e300540388127002a002424386910d4a20f43c48d8b09622b5a093c6091bc101c634880090d4a20f43c4848723f20474093807105e60e0a093c69100121a9441e8789101220fc2538f21139a07ec1c583830546373a057c0af002a1a44004848705a64c1c08e81291e1633f2057c0151a2101e632984ca802b1a4405780090d4a20ec89f883d0f3a01e43598015042606740ff84ed051a2d6c5b88b35024e505a146c6910d4a20f43ce86b30c0e4c3c9fe838283ff01e4057869100121a9441e8015033a07fc41d913f0f3a1e24359941724760a045cd812717e907fe10981150c2213b434886a5108e1ed441e879d17aa32b41cd890a833b005403c81ff033a13b400483010c0e0a3458c430184261acc1c1828d13fd067610984ed0d220024352883d0f121acc0ce837d0c0e2d6a0cec9ff033a47e20ffc079002a1aec3438691015e0024352883b227e045412a81ff051a23745fa831b0c3a2fbc34e85f719ea16041d283b904020a6a17ac027095e50aa146c6910a1d08e6049808f051907fe34386bb022a095410986910d4a20ec89f8bd5121607ac67a8da9210636ba0f7c7711f79049e0ff9134802b01e4276800900f21a44352883d0f1208e400a812703de180c91d8bec83df08e400a81ee824f0024359831d070500564ff8015024d08e634886a5107a1e24253854d09aa44bc08e838b23f225ec5f641ff8bda0c6a057c07909da02bc03c82130d220024352883d0f1233dc91d8ba8815f01e427680af001218ac35986910d4a0df441e86030f1207fa057c00900f2153425380af09a901e618082390d661a44004867d0dee11641ed86a5107a20ec89f82f507a60f5429f807908222d3c48543d58d220024352883d0f121acc1c183d524761dda1e9c69100121a9441d913f107a1e247858783023a15448fc88cb0eee2fac1c142f58d220024352883d0d6619f440c83d305e90f6e00483f5001208e418083db0d663c2c08e8691088e0e0a057c11d015d104691f8d75210635ba1c7c57d0c3a16da180c4110c2e1a4422780090d4a211c3da883b227e20f43c482390dee11642118301071e11b418d8a8122f111b691d8bd086031a44352883b0f2620f43c4867d247e35d45e18301159d108e21192ec87a71e2440492ed1e160e2c08e8f0123f20f4a208c69100121a9441e87890d66104417a846d071e0e0c301923b179111b635988ef07050bd600482f5002a01e222dc6131d251046309869100121a9441e823925da1044211c273084511662a18e6b0aba009c22c444f889e00241fac3f50d661a441be86051746143c676444f84723c2c08e92ed001202bc30b83a7130610fc21144478a82483c5d144238a921a2408a824b06db0754130c35500f908e63598009047209845a8937b0705098634880090d4a20f43c484a716a207ec1c1423988461acc348803702a20024352883d108620ec3c487f104724dec1b683830c0a2f1c48591f903d6011467a923b04c108e634880090d4a20ec3c9883d0f121acc01b8151094e07ec1c186030c0a2f1c6bf896505a6242c8fc811f07c207ac0228d7715a233d40f68d810afa08e410a84a30c8d0db634886a5107a1e2435990650706111c00a91f90982369a0fdc535162a07ea130c2d30f261acc4af8acf1ade098408f81ed0afa))))) (q (q (q (ReplayFast.packedGroup 6 0x16a41d982491d46435479c400f8c1e00dc2d18037001e1b54370851b1d9900de3078b9f0ce6367420282cc801f00dc31a860f091650a4794851b012a003c1548889029a071202ac40f09e5003e01b86350c1e2e7ca1482ad00aa4b2402e8909059e381407c8ea711b2003c0a7834d02e9003e46c816d060a3e9c00788f2806f183c5cf92c9012a18dc21d86d301b6032424480370a5a3ca425b82a9059d146e29385230a36341435c860f0c6e0f1c13e82b30b6d0cd648d83348b6f09f430785b68b73183c37b863724de4b241bc88b08b6f0ce444f83348b6b19e40ef8117126516c6074807686f704241bd863e87e30fc44478bab03e22cfa055cb07160602ac415437d80121a341be4539a51e18da178c39705e10c8e29c83228b5b129c1d383bb0fcd08d611a8fa48b4b07cc54c45958d06495a2c8c4df09ce077a2c3c4e309ba077a2bfc473088a20da2bed2f11d450fce01f80e900e505ee00d817a800b3e7400283f31d35120685f8481218d15c616086f88ad7028c83f4005800a458c82c455fa2c24cbc196455b82f200d410183468a9f185c2c282010b4d14ce0ef84fa8a5f0ebc79b451787160f82288c12915c5143e0948b628a1714fc5ad450582fa2fa2123c6b1048d13ee8a182fa88cb1534232425d8a8209721f8c58d07e113e6049808f051513de06b80d90c61135e9d2856e89ab077c01a44cb897e18fa260c665269112fe019934c89771edc72d44ad907a1e243ce80ae8957045419c441188224352251c397099509b60f9826c892f026c92944839d063a8c209439b8b1a0e6a01bc545006d0c8e359899a854f129c15342ef86460bba237d1d50bad11b60788aa285430d9c15041558b02055222cc75310650be60fb82f881f701ec07d444f81220254297444b8a862342223c91f136d1046029841084cf129c471413984ce3c844968379027110c61c28bc4884704a480e923a884324ac5e2441f8d3a0a6a20dc2af111218ea208c2fb04ee031c12c440b8dee0a32202c6d3070d0ffe6548425197508f630d823c87fb183c76343339b1a37442128df881070ccc0c5405580aa020a1fcc613059618f21fac5410a7635f2081c92b02050fb60be851687cf14fc6de42f385e614421f0c67f11fd0f6e5be851316e902b601e80ac87ab025406086a087a714fc6d743cb9502475a1d4c6090d890cf6395833c8737413c9ec43958d621ad46ee4389865a0d6c19681bb23110e0e0b984e9082508661c4838304310e2688b8fd307ee446a1c1c40307d23f521bac6690cce0e2219eccc71a2a0cf463843458d621baa18ec6f723ae212430d85510f3e15ba180c8751a5e18345a442fb9d620a1a179c2f31b6a0e441ca8d8c85e70e4c1ca8d72859b14b429986dd26da34820e4c1c91a250a8e3ab90ec851b1ae44c8425d8a7635da123c67f11c909060c58dc484574d94970832e84333f5c1f6911c83ff187415a41fb9342202a072c6cb0d721b2403e942501c9060e0c184ee83a30f7c16e41b381562c1a0cec3772309047e0ce811f081a10042038fda834b415412e803483470bec24b9076833b047c0ce840307f63fa20cecfdf081244a20c1c0d9123105ee01883c282bb134c36e85a6827b05bc94a411f823e04f41fe83ff1fd504f67f384052265049e03880fe824b43140ae908e823f44ac893840b1fb9041e02d83c281c7038c90940e588de10f2069c0e9039902fe1fc80be80e317e403892ef1f9902fe7e8910b07e643f2055cad9084a2bb2038d0f307ce3f22035c0db239901a687f90cb0b62445201bc4a900d20de4298401580e2005401b806b024a15041098c4880d7005401b8c29015632042438009171e20f43c4879d015e305c377807102f62414035821318ae04a49f7930726120bb427b82d1071607ac61d8a97017e07c459840bf8be2152c19b817f11aa19cc33385850b06028c01a8bf9027a4cd2035c0ab00d6180400a8037185232042438009171e20f43c4879d015e305c35d86ef00e2241434f8c490c1a2cc419b824b060e315c09493ef261213dc225841b187502be9ca81930a3101c600a803718e602ac03884ed189101c62a08070815700dc00a8c6c80e31824035c037002a05ec12381d0806f01c40358015006e03941204045871606ca01bc07100d60054004803709da0ea40694037808a01c41408009002a01c4022868700d61a7c18380ab0d6600dc0578605170e30bc27b93ee806f01c401b80450c1e1bdc03586b3002a002447381fd1f163a7c16680af0c0a23f4292888101ba05249a040ab822a1bdc35980af0c0a31042a587e104aa156c62780bf1d8605f4606406b802a011403886b30012084c785811d13060664035860108460ea2035c8650b2a2e4a022c0450d8601c43598015001201ac63b8b8f107a20240d1818280d7002400a8071008a01ac05580e58fc20692055c009002a01c4022824100d73c2c976811d071601aa022c009002a01c405580450d6602bc3018345171a314c63b81150fc232e4094868d213a2e3c62f8551260e304c1688ef2808b0114069c6b3015f16541be864b172625fc62d40ab802a002403884ed008a1acc33e8d99107a2e3c5c992e910c901c605780ab00e200541e283b5125a14ec62e40af81561b0c00a8c691716465c54840ab815e02ac03880151716314434f93ef17ae) (q (ReplayFast.packedGroup 6 0x2c815808700ca430c211846d015a430c23b842301723ef407c90b9052e0a4c85d90b707a61f5c3ea925b0e3a01049e990c08083430c08780412156076ca0d832903ad043e221845111620de485e40b98356430c23b842301be032405a87d70ffe1254221844908a2430485e865d251102d601c8423250a08c2056d0cb00ca108c86180ad10661f5c3e980b50ffa189c2ac40b58846496c4b540ad810e430c211846c801701b485f90c70016431c860836b035603dc85c8065218611dc21180df015a42dc98d87c6815b430407b80f52186031c05a80ad04f23ae2056cfbd1f8a02b485540b586d6430c23b8423258d002e07b90b9218611dc21180df00161c3c38c921f0f9202d424a80f306c6110c45890ca8017430c23b842301be002c24d40b58846430c23b83cc80170194861847708461f5c3e9925b016a4cf400540b581ee42e407a8fbd2186032414c8293219642dc05a843b050600cc1b1827b2836207c2d582ae816b03dc85c8293216e0a6486580f51f7a02d4861406da186431c23b81b500da43041bf80b9205603d407b8fbd21720a6414983d3219642dc3eb88b1250a02d6050845f056642f47e280b48173431c861847701721c843e483d28173431c0da806d21820dfc06080b91f7a03e485c82990526432c85b88b108864654020819b0a8e42ac831810f03b60d6205cc06d218202e486184770846037c11d870f0e321ff43e48920847700e4211823080db430c23b8423085e1f5c3ea92850e361c7403690b901ee03e48158fbd007208c60dc90c480db108c8618f051e0e0a5c14c82932176432c85b823b2056112402090ab03b601b485e805d04623ef4229815e80db39d4281850d00da426a229c0c901820ddc207803507c646142dd9254846308c43b1423ba16e430c07a8fbd219208ec8558279233510be21190c301be1254224902b01ee25d485c41b5a186431c23b81b5205603d41e98fbd2186108c06f825700e7017c3eb87d3250a002c000807287a7108c86180df093506d686190c708ee108c06f8087085e423c03081b507a510be86381ab010e430c23b842301be114c1e9c34f085e1f4c2818495088611241e944538846017c7de845300f643142b6887902c21d9483144538ada252a211d0c3218a101e20390c8881b418c202c39121810f4e8ae90c0878b10348644391832a426c085902c851b06544dd909a84d3426c07e89ba84af058c86241d7832a426a0afc19b20c504fe7de815902be246483141218fa6408a05ec26923ee1dca059c015016602f430d825726f502f631583d3078a0c6c05e850b022a4dec00a813f016502f643387b507a60f1405e8120827f14d438486b91ec9041e33690730c2e0c7ca1785a10756041c9058f2c820f1b340838081110e031c09f828a820f1ae47488724818737a40618b031c02347c5bd82c117fe07c45378c7a8187347c0618e01068631ea061c1071b76030c22981d68187030c2b6828189224ca210cc6810c9d075e5ff81d719a5041e06186f70c261a242a48ecb09160ae426b40c38dee184c24580c31b761a242a48ecb17fe334c30d81070f0e4e4a083d13f24f23eb40bb817d1baa4cb42a886f11c01030e0618d63091612e45ff812903ae334c14086871e7a39ec40a813302d6041c947821885030cdc35d853f0dee184c14682551baa364c2508391084631ea0ebd3bf0f0e49e47d6817702fa41246ea40c38bbe36ec29f80c31bea19fc68f86f70c263b1c15d8099022a0a346ea86b522ae180c6ff40c3822a030c6dd853f0d020ff415d86870dee184c1468dd50d6a075c2a58d931a3e10148ab41d78c261bdc343828d1baa096c68f8ecb1c020a0466981d71b25122e30986f70c72114c66980991a3e380415d92bf0f62122c6ea879d02fa4e545ff448b8dee184c08a828c83af4afc3d7913f0f621e6c3ce833f02fa3c549bc86430cae192c0eb923f11c2451c3b744538dee184c35d8337049636ec340863d0576026412a86e31b2614d470084051a3e0fac63d44058c0a37fa1a9c24d05150bae785835325d901e6175880f0f1e166c3f2807887d71ac422943498d0e169c36486788247005409141fb83f6047a19ec12918b1068e00c802912e623b44c681370252068a189c03b07790c1629393e885fb0074a0642cd832a40f215ad4150402504c3608b2084032bf4a098b74820b055c8b7918681cb007c35d80e50402098400f80310066107448f81050e460fac3894201803e039435d8357058a1c5a072c6bb0ee2020406491e501c9074601681d1034907fe34a82fd24ba20320e2c3490569053e33f8683177502be3c887a5015d003e3078b9f087e183c5cf800f116218ea01bc203040200d2007c14f006e003c29085b913921ae43078b9f0d0e0714101820d04fa428473e8f2b06260c1c00a816f02463cd46f841c5806e003c0e28e051d4e06220e2c00f0b722724013414f806e183c5cf843b029e080479c414f801e14842948872806f16e415d860f173e10745e285a919ea00542bb858524de10ec4b78ed9019200dc1dd82491d46251c86a894d029e190c3418bb1090e2e445d08c0717fe4ae41a181fe829f367c3b587670f621fd40a78d231a4e488c68f414f867a0d8201bc60f178a49bc5cf843b01b23b642c285a9001e16e44e480372342009c0c440378192) (ReplayFast.packedGroup 6 0x117c860808d08e612543eb87d5250a1c6c0dc9095000e42ac216920b04f2493485c8883024242ea006d0c30aa2043c85e805b01760f94006803d01e201cc8478055026213cc84d840f01c6245202ac55100aa05ca069c00d0262075a039d0c301760f9400084931f7a20cc0d580f1007a1f5c3ec8073250a1d443b48077212a034c81582bf2156482c85c410fa18602ec1f2803d0002043c8638477022e423c2498fbd20f61c643e480e7106d045e0d580f108ee00f409285590aaa140c09f909b122a1ce43e48116827f00f408580e7031612540dd87d7052a42ec922834b0285049607887ab0fb2045e0738494821f0e2c05d8001021e423c2498988821f430c07880bb07ca039c087909b021606f44dd81b50315043e86180e7017603c41f280fb807a245439c87c9093903ae3f981e481cf0004221845104ee40aa071cfbd007a45fc38a876900ee40ac45380dfa41622b205dd0c5001a1ab4936811d24e62f5c5ed82d3040a47e2056c769119240aa006c03d21864314056800d016a02ec0b98a30817702b400086bc816b00041fd8409217a3ef402d8080801b43148618407218a430c00690bf097200f427290c709fa1f2c4c9400d816a431486183ef079202b484784f30aa200345dc8d57186a0d2c16981fe816b431486183ef015a12e401e8a3109fa05943c290151f7902b61f290c5097200f400090c91c2e1ab413b902b016a02ec3c287150ed23ef4207892d015902ee01e84fc816b430c0008e1704ee40ac07383e5218a12e401e90bf08ea13f43e58936815b3a0c8ae893b00123612036c915213501068e884ca807b054400082571f7a00f4847815310b2418a01ec2571f7a000486281610926418a005c12f00a601b2001c44909290006062800b205603d401e800b205603d47de80f72172000486390c30846010485b800304f23f1461085b08083017c045829308d9000e005902b01ea3ef402f80f72172000486381ab218611dc00186750cd619dc06f80c71e0a079c128846f064a426c85d808906be501a005c19b20c6002c0628195021d002e005909b008201b60ca902a80830004001800b265a426c0c99063021a2322005d0c30002431c23b8003018a045c193818921760cac0db90b7001640ac07a80f71f7a42e4075835f0ea2034c01ec151027d002e00183272176045c0628189065642dc00090c7036e430c23b80df001642e407c8fbd00be02d44d7400b8006045c0628189065642dc045832721760a7400090c7036e037c15d825f007a3ef4005835f033607348318151009a318a01ed0c30002431c23b80030cea19ac33b842301be3c14783806f00be00e4110818f048a3f1486084510b6a42f2005c001218e430c21184588003000c8618001217a002c01e8fbd20f61c3c38c921f246e1f240f290bf09ca423c48a909b022e15fc4dd90c0807b002c00090bd0846430c07c80f5007a42e481590bf010e114427290c5211e01840d3819b04fe418c865804d00821c7c92287cb122a13f484d84b921410106001866b21863c1472f819504b6097c84d90b705de4caa005c00b007a42fc27290c502b6423a01ec001217a03d4056902a8017054400181590226389a000d0c3000211d423990bf21821394847800b00823ef4092803c808342ec1bb800308460304028840f12360b1201ecfbd007a1c3c91b8825122a09a201ecfbd08461da42d8902b01ee229a005d0c3000211e445e90ca80034314000803d1f7a058c005403d800619ac33b80c100a200f427883771236479201ec0f52056000c3358677022613948ed816502bd002e00080030846430c7de800b211e044c2728e67217e016c80a878509fa12e409b400ba186002c39c87c92045002e0018915064e426a000d0bb218a002c7de80f921720d7c14b81a9000240ac21180c5007a05440b0815b20c62464847403d810e038c49480fb10e1002e0d480012056021c001842301be017c01c90c5001606e43879237069e0a741a081951f1a426c847832b1cf9000621190c301be03d407b8fbd21720d7c0d490c500160004090400b82c61d3c0dc4003a186002c036902b017642f40018f051e0e11e423a8473219642fc86084dd09c6117c9384003a18a01047de816321860ef405d90bd00823ef400590c301823c147838003007600f483190ab046242fc18b908f09ce137c1bd423180da40ac07b80411f7a4314005842301be139484788a7034e22e2090c05f04ca048205dd0c500823ef4036902b02c603dc85c842307e61c5438c87510f920f4c05d80d306be471485d422f88e64302036c0411f7a00e4862800b0846430c0dc87190f92065484d822f217a08c4221844900d908c621190c301be03140cd849520c611cc202422f80823ef48628039084606e438c87c92186002c062857f03361032020c00b0846430c06f80c501ea40ac02090bd08a2066c0ca906321360e4402481b5a182140c23984bb1ce902e6272908e8083010485f80f900163c147838377081e4c9c26e85c10c75010607a902b218a002c86180b9217a0104221844921820de418281d68083430c862800b045e1f5438d80f52056066c83180c500820654281810f8092426a05cc0f520564c7486140ada18611d4228842301be12543eb925b03c901b6a0490c0808303140cd877b0819002e863806d217e))) (q (ReplayFast.packedGroup 6 0x1fbc3f487cb0f7248dc3eb85eb093a085422181412706004a01cd111212e069c33d92808047009400680310232013c354875f245203247538617059210ec3af80150023030c000893b15b20854625400d8d5200340a48308801b1aa4185937708d1001e2d485a30766051c060892a80070f5c34384e1115e052401a81df0b890006000806d2056001c85e800308863a8a001c06d20560044001805f03dd000e00690c301e2002c860847d0356023400190630072497c96c92670326426c0118007217a430c078800b2182003423e81ab011a000c831803d06ee00ec956908e80770004036902b000e42f402b80a504b6023c08893631cfa00d4106830f0652073c96090b6807301b48158007217a015c008808f000600047828f07052200e4847803b004600fc8658299053e42e44cc90b68047430c85f802307de4312011c00b21820dac92d8023218500fe1bb89a1091e1a742dd80dd09c219e40a683c112360774171403ba18603c400590c10fae45aa01cc00320c6003486180f10016430423e849902361f5a003c01100da40ac861800b218200f400381ee8023003486180f10016430423e800320c60f9400890bd008e0d9c22284950fae1ef49e790c48023004485f806d2056430c00080bb1d4500461f2806d2056430c078800b218200041b58039217a008c92d80108073002c860836b001a430c078847d088a21b2008c7d700a9003600590c1001a11cc861400da18a00341e28fbd016a01da006c00d2196027485d81a9218a431c00590c1011a000c831800100223ef401d80e9007e0a7401c88a080230034865809d2176431c0019063000201fc030804b053a00444504061a18e019485f80610171012e863800d2196124404e90bb0352002c860808d0006418c00088a30f0201b4815808f0096064c052909b04b606f406e82ad21720d7c163403f80be00fa006c077218a431c00683c51f7a01bc861400d813a42ec15281a9218a002c860808d0006418c0068fbd00be00ec074803fa3e206e2006c00d217a027485d82a5218e000c01f90bf00ca430c00590c1011a0004078872d0f92015602a8ea2807f103c272813c801b027485d82a50352431400590c1011a000c83184c3007e3ef40068061211e066c81580b5015a002c86083670006418c02383990f761edc215850303264d8c84d400d8016430404690c5013a42ec0d482a5007e3ef40019063001a01cc05ac3e50ee10036862809d217601fc00590c1011a06a4152803f1f7a0d9c00190630986011c92f87bd001a0e6201fc05f080603a48f8803e815b110c741409da18a000c831803d218602741898fbc813b43148618001218e01b4815808f1106432c03780f1013a42fc00590c106d643247ae925b0fae0af204ec001011e220c86581c300164304246809d01ba226414882ab216e42e407987db05421f0c85e862906ee103c707406fa18a000c1f283ef252a01bc85f409d8016000404e81c31132493203bc06d2055002e0019063001601dc86389bb0062188203bc06d2056430c03b90c508ee000c831803d1d06110c22f90bd09860fec03f84950fae1f2c00a850080ff03c48614077a18a000c8318fbd007600f436c90c280e7066c815406f89ca05ba036c00302bd01367968727178900e60019063002306f4005c1932135001e83d87a90afd000e003800300224bb4005908f0212001c85e90c526623ef4201806c8023002c8478007217a4314001803d0e2a1e1497693311f7a100c01c400b8016001c86180f1217a039c008810b01f6426a008c007217a431420090c8801704ec00380030022426c0058fbd009a4bb409b400b80de05cc005406d807a02b2008c0110ada000a008c09100c2004485f8007217a000424681bd1376012406e90c10a060a4404681a7218611cc0789012807f00fc0dc40118006004400392ec802301b481580730022423a039c13b0792001c85e8003007a13cc2ae85630092426c07590c280db01b40018007012e04d2036c073218211ec0364073800209dc81583c900da12040ca9441213501b68628007217a0fa401e8e150f8a1e1401cc01509fd001e8618039217e431401e800108ea0fbc03987d70fa64a1403690c100ee40ac3b48fbd0926423c0d3800680ef117c13b4073807242fc15e90c480db43141f786988073016c8628003007a000403980391f7a103c03f88d902ca12e484790c30ada02d427e87e91d3e157491b804900d900e68618077205600e403990c5000600f40698443089243048ae83bd08ee157486340d3807a431420487690e321f24070849508ee11cc863828d218101de862803d2186037c7de80ed0812034c3eb9285212a01dc855920b114d037e02d8001081e0202039c03d000203f4084810b211e426c0d68073205609dc86180bb25021ce43e480d30f5a3ef2069d0c3000209dc86280ed0812015205dc03d07ca103c7de90c901da01543eb928500ee037c8f540738216075a02ac44308be08bc24a401182122322006c443089a3a0c8154003821e42f486290c301760f9401e80010006103c24990bf211e11d40d380070fa60af2003d21f246e0f3400892808007430c078800d218e043c85e805b218a02ec1f2803d1f7a001c81580d30ed205cc38c81c10f920e4486084730005001e078803d0002023c91c82770886) (q (ReplayFast.packedGroup 6 0x217c15a82e7013a37c44658bb080b7027c83f400b8c2217dc00585a680ab00cc02f805b010901462a3803300ce0144029907e80a300cc308805b08c900ce2a3805f0dee115c01983b70746013c36a84a90172246c367805b035e02d2019c05f0dee02cc1c5804f0de61b5402883c9015a0c54019801d003e0eb402b8055004e094c3108b5706620b7419d801506a202aa019c077006619cc2c4805b016b013c2a386110d4214ac95b80b4806702b403b80330786016c16f804f00be1b54308854702ae1a8407b80c7019218ec1c482af03c2365203bc04f00be1b5405c80ad00a20f242a386f708ae1bcc01a891f04120e7405d82dd00ed02ee2a3805f0daa013c30886a104a6031c1c440b9805e06c2056c04f00be1bdc2a384570daa0eac1d283b9123602b4137849f068d02b602f83b9074a013c36a92db03c6016c02786110a8e4714350405b80be1bdc36a80ac80a3017c37b804f0a8e1b54308805b246a014423580ad804e151c22b80ac80b7013c02f86f305ea02e400f83b900ba016c1d6805701a6037418380ba81bb12bc027805f0daa1b3c308869d1e4e149c0ab40d3860e02ec16e801509ca0ad40b8812320b902ee993835121f902e6308804f00be1bcc37b854708ae1b3c35c80b90cea0b7c48d889f060e074411288ad00fd02e62a3805f0dee115c308804f0daa0bd425786cf015a3a940c381af24ee0abc05a80a508d502d63088b2d020902b62b384370c42246c6e240ab897a0f6c6cf8d1313522bd202fc547099e151c02f804f0c22081c0558f2d241611aa055c6b900be013c308843512ce02aa005c015267e01fc18380c3013a085400540ab840e227c73780a98d0e1182050c1db1d79027600a8c6e80ff005457a40138026000202fc05f24ee33d43088e6e80d350445388a5d03f22a4a02fc04f00be005403f406185b62bfc5bb81f117f9017e034854700c2017c01384370c42013c04e907f10ba22f419a805b0f8101a6027861100be0284013809d00d203dc44040698c22018402f85470d72009c21b862100d2327437140a180be159c013409d8c22151c1ea407f900a0ad203bc30706a2005415a90b480e7184423586a100df03dc959406d8b4a31d2034c6db0cc64622030c04f00be184421b80271d7a07a439a84350c8239bc6ca81e903ce00742a386b90ace1c0c07b845d056e41fa02fc61102ae013c2a386111e3e1a82027c6110a8e1ae419b82f5009e061402f86e30132018414782870142228431e4061809e18442a383370d72017c37183c705ea018413c815680c30264331833708b6184414588f70142220c31e405f8a8e0cdc02781850dee115c02a80a300be061c030806911121b94036831f006d01b619b80610d9e013c2a386f708ae01540c282f500d2222437280a300be15cc30886b900da1a744aa406d8d72151c19b8f650dee0184367804f08ae01540c282f500d2005406188890dca028c183820b267e00040ee8587055e004a034c547009e3a02030c04f0a8e1bdc22b8055066e0614050824d1d02037202fc3371d4a19dc2de84b4809f0bd419b86110a8e1ae4293843500be013c03086e2809f0cdc331809927024a748c488990142013a030c43505ea025403085671111019600080130185018602f843705ea149c04a8547066e1844030919f006a24cc2b54061866e0a3c05480a3049e00d202fc2f5086e149c04a8337005e006c17082492702205a02ac61102ad013e19b861105160a3c83f824f1265012e1918486808f10741c5876c80870854000403f8bee33d42c086650e4a2774026403d8a96463201dc03b0de6201401dc0151b590096303824305b20712003c003000e2f142c28cf5044a170c456400d82520862003c0150d522c2c3548303002a000c20a8cf50c1e0ecc0038a6d178a22ac495811515b22c1c30288ab08320f6473786d3001a18ec444814d10ae45b42a880aa801b18d417b8286800f0c0c00a86a915b2018c571853d0d0210541d98bc5115624ac5838cf5018615dc585861d0d262b64302832322b60d141618aed06761544121800f288e061c5554003800600543548687082a2f1467a840f076619cc336866725ea001c495814927ae0c2491480f921c20ff457a4007800610545e2840f25ea183c00a86a9012600a40478021118e001c461816904c5000e01281190006003401cc0cd019e18c2006c003004a046495b800d009e24ac964840f02060aa4001802502321aa470e8c9d03b607741838039233e010c196403986aa00c600a8022800700340128119009e1aa4001892b0552040c964803303b6103c31d8ed901f238c40f18015060e008a001c60f03fa013c04880c10196240c914900d022a00c420792c90c6e19cc33686750cce1b4c856838700063c0a018c60f03fa18dc06780cd0196025404886c70da617d427988af0b1e2dfa011c0c30eae008a009d3dd00d100360128119009e0034914850727190036006840f0756009408c86a9029201ec00984f28047324487740138b3e00540618307004a00049ee8069092218c417b8e6f055a1b544458ea6801b12cc0188029005e009408c86a90b1a0f94006802302a2099c0a4807b002a030c964866722da277c0b7810b07a2009407e8001007216bc01d8013221a22f40c0875721d500ee88988bd03020a8a009c0f109fe) (ReplayFast.packedGroup 6 0x32dc02b80c5238a461c01a818b06ee13ac335832f101603fa037cf0b1d0605d400e405f8afa2732020c5051741004608a811103a6010400a801102150106008869b0d5500be976801d802a042a008c1111c2e045425386890b7e00bc72589cd125a1b74369812b00be004427c807304ce153c0cf8041051e007413b869d00dd01062e1866100823a0c1c140738dba04541eb8107097e0a3c07a8482808722ac02189068023129c2df8e171c6e00bc72586dd022a02dc03983dd139a24b402f80150d520c1c0084073805e27340398165082d01ce25385bf1c2e38dc0178e4b0dba045405b89cd125a017c369822909e613c4335869b06ea02c4053834d0061017e8ae8ddb087a104c27980c9092500be017839f094e16fc08a807b098a03c470b85df04e601ec039802f075e0e2c25385bf02220454344805f2286184c17d405f84ba0054345869b0d3a017a03dc39f075e045403d845b098d01ee039839f075e129c2df8e17022a1a2436e84d104720bec0878149045201ec082869b08d101ee36e90d504b2031c2314073805e0e7c1d784a70b7e04540398ec503c501ce08883af094e16fc3448d0b0d3a1a6c3458e1701e209cc01783af071600541fa805f81864f6c4748757060e01cc87481b3066608d402f406b806a246ca1a402f9c2e00bc1b9807b022e01ac08d4117873e00bc1b9807b022e0ebc08a845b06e60e7c70b87a7049e47148e18830822f129c2df8e17022a3c2436e823905f63aac18882b106ba093c9cc803480f700bc1b9839f075e129c2df81110d1201ec34e82290b2e077c0a48321006a45f445785691e16067c105407b805e0dcc1d784a70b7e385c08a807b1e123c8436e811709e64d8c1058e3903b6479490a888a822f3c847858373094e16fc08a856900d6082c9a1808280f7045c356802f23be046403d849309e60a04032c01500c904660178418822f00bc08b8373073e0ebc25385bf022a3c2c790811909e64d8c8e5881682332cdc2b44117805e05ac20c402f873e385c822840f022e046420783af1c2e129c2df9045073e044408a86892396048401785870c9a205a090c4a70b7e1e9c01a814902d9046608c8121019a0d6a090ce1707b2046408d83d907ba129c2df8115073e246c20d411ba3ca485475188990509046670b840f208a0e7c08bc1c3037e1d849f3816d01620d52088c6bb1c2e1ae43658e4b04e60982087c1151e12273436e83b1047200d200ec411003a13ea025cb2b0095042e0e48a54820f160c92540f581ea104a041c1dd03b6020c8cf40fb81f6087c09983e3264e129c0c140fb81f604ca03cc609072e01e2082c02f0036162c14d402980524fe207ec53509a602ca07dc4a7079d03e636283e10f220da207bc31f097d00a6017802909b605ea079c579096207dc2ec920481e312a43cc81388013002451a40778d0608dc10e86c5057607ac3d290b1050d00263548077146e28e4511867d00122e3c41e923f145617fc2568a1d001628bc29d837d0c0600f400b8a30813f027c4e240ed8a7a128a075c2b907f103a697682a681cf113c22340e58d761604343861702f2007c0e8841e81c31ae4072939c809f1aa400a8aca807b339461b80e10aa2357c1a1804f084e34f401e8b490bfe14fc073830113522b12073ccb91a9d03866af803d16923684562404f809e1a240708ca10d76353c071c56504a9013e6af8ce5186e0d0c34a803d10a2013c6ae86f31a9e0c042a4814f0421013e428803d0602357c6728c3706861a542ff867d118a0aec18e8d4e807b339401e80151ab900f601e882f01c2328419b86bb263214d43798d5f186e0d0c34a86130bfe353c1258427009d00f60708ca1066e184c35d803d1a9d03865dd8c371abe3394057886701c2232c2a88ac50de6353c2b787290a8635641f68d4881c30c3c07f40df84e2190206ed1ff18dd034e35480bb802a2fca05cc605235502d619b82cb06a502b618f855a81571aa4052c015198901b60368b32813f002c23840778d52005450140739b3e301c0338bb111662e8202ac0af0d89005e4c18016807318741c788630635005e00b856c803f4dbc2d140178ac200e402a860f0dee007c6ed80171cdd00fe3ab88f2802f1a742fb858119ea158c00f860f0dee220432080f9007e35c46e58f0b275e005a02ac5610ac6183c37b8986807301cc00f8ddb0aa2183c0158019005200b404780c100421bd401c808100aa0454392824b077e17dc0d192911ce6086c4ae4055803e1bd490687450d5e00544e589d912e6274c476868300a900e630781fd000635c401c40738c36183c0fe4067890e1874603401f9972152c30786870dee019c67a801f08161b8c260866f0cda19c40838349045a01ca00fccb900ce33d437b854b022a01cc307807700de1224052801f08961102042c33d172101de37b8cb90c1e112c21940679972152c30786f7010a01dc219800b104e019c19c40778c1e1bdc03b40859972183c34386f7081610cc03bd20b0c81019e13e81070aad017e1ff8cd680b7160c2d3404b979e301c0258be880ab18743498605064617f48eb40518d060c8a027c3cb22ad00ce16690a68017013c01985470c22015402d86a100be1bdc0198055003e007437980151b3e013c36a805105ca02cc01385510c422d5c1688675001612f4382876b235a)))) (q (q (ReplayFast.packedGroup 6 0x546e4404f8006012430783b508c9011e36b80990cbe1a141838687040e3b741f88069238601841a18f3c808707cc025403d8ed61b1442f8086804f19fc36287910ed6217c3ca86930af24be418d91f91e1e0fac08086270c4a054c040401f8d52005400f40238a7e003200fcbbf0d06007c6a585ff1aaa005c01e8023169a182c0fc853b10ee1b142ca8d430f22047417386550a2e235a011c01f1a96355401183370d76074c6a18537002e00f45df80270aa23594301800d19720bca013cd5500460cdc35d81d31a86359400f8d4b0a6e12846aa8017007a2efc341860322a6003406880471a69007e5df8ce9003e2d3402781f11ad21a0c160804b0a3a34d40058ca2803f2efc00f8043004e34d42a08ca30bfe00f46b4803f015e33a2021cd65000600f40138d350c0a1a0c2ff85410e0a1f8c17880051a85009e005802381fe007e00b8d548037005c57a4007867e045403b4001800605e430b800706aa0c1c1128001002a030c02181150eae008c87780270b5e43c4a0d848f11120a1c86f81eb046602f2003c307002a001c00181790c2e1a1c2c085f719ea1a749da801f06aa1d5ca1290ef24d6008401b81a50966044c2774007800605e430b86870036001c06580d701b2070c2b38be300fa1aa400a8757060e3b9c00090ef004e160400f81a4804f13dc06185af21e1001e00d8017000e16049da85690d7201ea003c6a9004e50bc2c18115000605e430b801506aa001c1118307264e008a013c6a9002e0054058401b8d520c1c00d800302f20b8c0a4810d02dd006e3548019802e0072001c1790c2e1a1c19b80190006006c33b866b0cea0b849fa801f015a14942d68cbd23b5006e0bc83370d0e006c00c80e52702009c248896f003612442468179066e1a1c00c80e50abe000c1868064805b00540614027866e106a001c0030d0e05e419b8019004e19d42c0855e804f185c2d180e5267d00660498019005a033405f400380360cdc30b802700061dc40448057031a0a2c24680e505ee18ea02bc06f0d520cdc30b80030ee202241478015060e064406192b70025009e01386a9066e05e430b8307115a229c0b9817504060b2c05b93af1029009e354801b0aa20c1c0b98015153204ec5418abb13022c2a00dc33702f2006c917822516fe039200dc015004e0cdc0bc8617016a33d4003942f0b5219cc33a86670b06015c16580a700364d6c29c83e30da603647408240814f160c3338673002e02dc27a80a70a71015e19b8287051e4c44126805709ea02de2c78226816b185c062818d01ca02dc06380db016a03742c180f71d464fd206ec18d04060cdc48d82af0c7502de00a80c5031a039400b8617016e037c053c6f3014d02de0c68203066e05e430b8687071202fc33b866b0cea0b849d780f727ea149465e935109ea02dc2c7936306610316101833702f21a1c1658271071219dc335867527ea02fc1bb84ea817f0e2433a866b05363edc0f140bd95322a0c55d8f83161502de99a80e681634cfc053c30701ba0002047c00b0e82009a043c31b119612141a182d30f6a1e4438583611f62468c07781ab010d01ce0fc8072811b00ec5588c1f0dea33fc00b8cf9011a33ec17c8ba4811b1ca400a8cfe8117034c6f68b6f017a02aa044c727110e16a2017c02f242d021e017929e810300bc43d407b895e02a2039c60b06dd01c635480151bb901be34e92a280bf14445414053802e4f6a025c6b10ae100be00a802e809325e404f403f8cfe0ea2017c02f0de62014017c9b3002e2704024899d0a8600bc4c5868913a2012c78e88c1105207543d2803e805f01244ce89d70d6200bc47540498dee022404380530ff61d2c2ba80491315014e29d8089011a3ab428a81a11315012e78e88290ef2180c4548087011609b2024c77d11d500fe491863311d500be04480870efa1c1c3a192790c66248c00589710c0a2742004c01725da15240028983197208b401f4005860e0014008800909a217ec017803f822a1a241b681d2805f004400284a7003a00fc0178015128e37c46f18d850a3e030a017c02f0872059405f4009800a002400892ed003a04b4496803f0092005449d8d8480934574038816509e6461c040403f802a3552017c3770ba5001618389cd0022129c0048005005e00444e693f91e42062c489402f81b200a40a593650616244a014c4f3033a13ba002cf21139a3c2c0048011230e00140e081bd1226224c185400580223c2c79084a7139a4fe40048115031615a459b80051e0619ac6e28015007d00167908f0b0ad2123400889cd27f2062c0048e27002a244c0b480051aa900267418011005209dc062805f0092246401785d31f5e0ddc05f8008809300a402f811d1d06004402485d306ee02fc2ff803d002a0e6c61e8bbf1a6a15046b540498052017c7418173025610a413b91c501920314029811d011e004408a84a70d124bb4269892d01fa1b74024918700de13ac299803507be00541ca88e901860f8c1c082d127b6012a037c66b09d20cbc093405f84ee47140628e8300220454185816700be4bb44968049230e4f9c197811f01fd017e18588e902ce09dc8e280c9002204542e9942506ee074c2798551094e10e400a93db128e030c6cf876b1bda217c1358df080533a0c0478011022a129c785806f06163c844e6805f0052) (q (ReplayFast.packedGroup 6 0x312079c0df01e60412085c6ff026103e60718135004e027202ec68300ba38ca07ac00b19a103ae09480c281b3411428440d5801a15ec30188e907c245340af40d18cfe03e2039c125024e0394358807280371aa400d403f8012034409280d3017a002c00b80c3001a1ac401f8779092e02c2068ccb901a502ee35880c2803f0fdc00f40b98bca007a05ac5030ad10296281843e807314c401c409f8aba00e203dc5450071012e2a1803880031aa4000404980060122020d1830ad1002603d811b0082184c01e8067005a002c0048039013e034a004c0af01861ac405288e90ece1fb406981150082186c05288e9001a002408b84a1009601a449a812480971d7400f8f810bca02c2020c11f014a23a4061804b00f6046c19f86b1015e002c42682ff008220e2025c03d023e0294474800d01861ac4057807b02360cfc005876b109a164c17f885f24f21074378864b0aa2012c18c40af807a180c00680a5802e02ea03dc03d0d660cdc35d8003001a23a4301857b00161d9c3fa80a5047e01ec01c80b9024a01a4069407b8c260cdc03d40a591d21acc006860300161c142bd80c30c2600d419b832d05a2046434a8803014a00e403dc07b01a5029619b86bb0942034c0e98116814735ac098400b8016260c29d8038813f045403d400b813e04fc09e80b3007a12a4789811d01c61b0c005847f014a0a24016841d2446208c8d685190175027e09e813f0016003409e80b3014a01fc05d8e17003e179439e803c811f144c01e40898726007a041c1fb003d017616a82d301a1014e09281f9024d012e0bb9446806b00d4044804b006a000c0024035866e184c029805d050e0aec01a8089067600f40018157015d017604481eb006a00f4001800d0242085c01d4035811e0cdc001845b00164d0c25f8083013e00d4051805d08cd023e01e8003001a15ec301833705ca002c01c86b5011202cc029833b0dca0aec01d84a1011e0b448ab915101ce1a54085408f85960cdc1c44053816a184c19b805304ea0224192808f08d61b4c01e8003001a002c09f823f047a18da05ac00302ae014c15d803d01120cec057c6b311d204f4090800d0e0a455c3f1811f05e20014046409983ee02ba029c03d047e0224001800d11d2180c2bd8099001604fc0294099807a000c006857b0c0623a411f8089027a014c01e40898112070c2b640898dee03ac1ad40878c5a18da029c0d50585012e000803d001a1534725800b027e385c00f838b0a26179403f403d809600f4004810c8097012c276810c809703d4091810d0a82044c0a18017001a00fc3bc8497009500f6086808900a600f401c808700160362043c487016a044c19f803d00720444266808681130444340814302a61b143c884c9021d00f6086803d0112005c0a84089890e00f407a8017001a07e404c403d8222128429b8681022602d40a1816101b2043c1a1869502c6121c97c803d01120b4c17f85b320c1058e19b86bb00d2014a0b0c111016a044c19f817d010e121a00ac01514ad003600a800c82bf005442d408b802a022a00dc0150035014e00a8052810b0054042405f802a017a020c015008101b600a806c80cf0054033415b802a0ad20acc0150a1d055e00a93da82a700541f34151802a12f20a7c0151175053600a8598828f00542524143802a367a0a0c015129904fe00a820e827b00544a3413b802a25ca09cc01511d904de00a8c94826b00546894133802a35ca098c0151895049e00a8b58824b00545e74123802a365a090c0151b09047e00a8bb0823700545d04119802a2e4208bc01517b9044e00a8d22822300546de410f802a31fa086c0151bd9042e00a8c2a820f005462c4105802a2c2a080c01516c503fe00a8b6e81ef00545a040f5802a2df2078c015170103be00a88c281cf005469340e5802a366a071c0151be1037e00a8c8281bb00546e040d9802a335a068c0151831031600a8cb08187005460340bf802a2aaa05ec015164102de00a8a6c816b005470140b1802a2a0a057c015157502b600a8a98814f00545714099802a36f46cf88b680970054583402fa65a00e2006cd191bc600340258dfc801b378c04c80391bfa00bc0068d8c813337f404c8de281131a0c426402f8a06022466683370d7601a2006c5030112333419b86bb15fa2fec47489bf0886029c3d880ad06c2071c0e582bf03a636d402981290a761ac445b897f001a3d840f681f505ae0e3401740ad868631d2053d23f1bf1012e57e88e916ea080402584ed1b19026657e88e90a860264038800b16ea08040258d8c81332fec666891126422dd430984ab00f5022601c8d19067e05f40048db517f6021e094891c808f011c05f4081808e164203ec0470b0d01ee023840a80e3011c0ea4069808e0952032c04703bd01862ca8d6b00d1015e023814909d21352017c553005d009e3588683004d00e602b8017002a00e43548dd08073019400a806117d229e45c4872900e22f942ec8039090d01de02380e280c3005403086a915d9018600a807703ee018402b807109da1ac46ec83f5116e15ec6d1819707c101de0fb867f00ca018402b872900e21ac403b8c61007a3e541b284d880ef01c4358805700c203cc2ec837109da0662032c0150d523422030c0150d5201846e886031bb1018600b8056804f009c01e40578d52) (ReplayFast.packedGroup 5 0x44bc1c5808e80271aa40078011000a0034005807301121aa4007808f0019003e00789cd0776183c9d7800f1e1600443548f090da601ec00e80130b3a013400c869d276a006c99c80b4803700440078f0b0c1e4ebc78486d300f6004c36584a700ca1b8427784eb00ae024c0668047115d00660078f090da60044785860f275e0eec03d86a9003a004c2ce804d02da00440078f0b0c1e4ebc1dd8f090da601ec354801d002605240a580190da639ba00cc07b1eaa1b4c30793af03d61b841dd80cf22fa00dc320919f0576022a009c60f19ea2f1429c858502aa0e149ad917d029602d2007c6a90032007c0128e4b074e04ac00886a9060e003c06780db019200dc4b482cf0f5a229c00d400f8d520c1c00f80251c960e9c10980590022129c014816500ba003c9c1802100ae1e9c04080128043024401080328027004435484a71b9a00b499f80830025003e008814b04261aa4183805d003e009472583a70256016425380c1018e471402b87a712d2003c03780310102076c326833480531aa41838017003e009472583a7042600442538029008200bc3d380c7238a07740ec80e1005601f40168631002500be3d68172803f007c00884308057129c21c80d908a9007e02d8061025a013c08480250d5200f400f85851256024401c401f804a016c0308e4b074e052c0968109094e007c04887e709ce0124326401f8d5200f4012805b00c2392c1d3812d02ca002c02786bb0212047400884a7007200ac16f895700d602a427384e924a20504016802f014a011400f86b30146049200fc425013641047d1801f207d011635480bd01e2014409340398d66392c1d386a9094e131c48f8093027600e4212804501de185c08a82fa808b04e4341804480c304249b292e11232035c17e812f07760e8433a85a702fe1b7c3d0404f809e016a02ec35701c1016e02d88af02120eec210405b9c96009600884a70dba1b84268802500ba057402d86750cce16142c08061115e1e9c07d4061845642b4133405d804a042426886e10dba01642d08675112a24aa012c011070a134436e85a080231aa42538e170022018429783af1e22245c4d880630c1e498407e811d0da61b840a285770cea160c2c281eb00b2028401681410286019c07481e300ba0092033c109112a040a030c4a700c208a42cb81c100ce3c2c78486dd0da601ec04380b480cf018425382290eca35c2030c6a9005a385c008814d001a056c005806701e61ac4068895300c1019e0ad800d0af2385c0a680b1018617641234025807a046405e80c30236019c012404181220254065804081ab02bc05e88490c96035401e41058252))) (q (ReplayFast.packedGroup 4 0x4a400081430b29004e069800b00020054668800f01550046003803b014e037400b800d05ca13b400940078006053c17280090c26002c000801901ea001c0084019829e002c000810501561c1400b91ad001a0bb40fb80be802704cc080804301190006000800d0c0600f2000c001002e004a001c003001a00f4301800b0032006c07c80088037012c0384019803a05dc001800d007a180c0a1800b066e1aec00480050036006403480f8803315ec301867f0d8a1c1400c879121b22244085401d800a002c001800d007a180c01a8009066e0cbc168867f02861b143c882e90037002c0428147004e004200ccd6b01bd003e35d801900ee006400b800d001e002c002814d00360074042810701be01b41cb86b100f219541f0401d80160b4c00f802701e20374008801c803f002c07b8147011a00760fc8078803704c4072805310d1006604e800f000a0b4c00c8159028e00441a1880700bd006600780e301fe002c3588d6b0c0e00f2009c03d0c0e03fa008c0eb01b9003e00282e5023e02bc00580c30d621c143f18005007e154408b80af01a6005c04f800d09da01d42508125032603b2002c0050d52003c0068011002602e405b80ad007a02c416982eb00fd0016354800f001a004400980b9000a13b403f401380261aa4005800f001a) (q (ReplayFast.packedGroup 3 0x37408b86b1001a040400180c500160152006c00901ba1ac408b8017001a001c00081f900160342004c011000e0b94009800f0016030c08d833f001202ec00b80d50aa200fa007c009001d004e003800100450046005801301ce1ac417280010d8a1e4400b800d002204dc08f80990ea9004e17280110002039c35880b30d8a1e4409b811f277e0232008c003001d001e003811f0002004407b8003026e051c07a4011800e047c12d80e70d620234172800100161b143c893bf001e04da003c00700260044003800b07160b940008017001a0e5c00a8125017a02c405d861122d21b1404b877924a5005600b815b0016) (ReplayFast.packedGroup 0 0xd52001400180d3000e0004011803b0007004417280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40659 : (runProg 6 (evenMask 217) (s40659,get4 s40659 0) p40659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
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
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h48 h64 h78 h84 h90 h91 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40659 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,Z6895,(R u1 Z4 1)⟩,⟨Z897,(R (R Z4795 u90 90) u117 117),Z897,Z897⟩,⟨Z1832,(R (R Z5411 u90 90) u127 127),Z1832,Z1832⟩,⟨Z2772,(R Z5868 u127 127),Z2772,Z2772⟩⟩,⟨⟨(R Z190 u84 84),Z4042,(R Z7158 u104 104),(R Z190 u84 84)⟩,⟨Z1116,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1116,Z1116⟩,⟨(R u7 Z1995 7),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6144,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4342 u48 48) u91 91),(R (R Z7754 u28 28) u104 104),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),(R (R Z5183 u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2268 u48 48),(R (R Z5616 u96 96) u127 127),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3323,Z6404,Z3323,Z3323⟩⟩,⟨⟨Z637,Z4566,Z637,Z637⟩,⟨(R u65 Z1700 65),(R Z5312 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z5733 u48 48),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,Z6664,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3803,(R Z6927 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4825 u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1876,(R (R Z5435 u91 91) u96 96),Z1876,Z1876⟩,⟨Z2839,(R Z5992 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z289,(R Z4172 u84 84),Z7336,Z289⟩,⟨(R u7 Z1146 7),(R Z5105 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5526,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3079,(R Z6194 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u14 Z452 14),(R Z4408 u117 117),Z7795,(R u14 Z452 14)⟩,⟨Z1479,(R Z5206 u90 90),Z1479,Z1479⟩,⟨Z2330,(R (R Z5646 u96 96) u127 127),Z2330,Z2330⟩,⟨Z3380,Z6468,Z3380,Z3380⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4646 u127 127),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1741,(R Z5338 u90 90),Z1741,Z1741⟩,⟨(R Z2607 u116 116),(R Z5764 u117 117),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3594,Z6724,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7023 u108 108),(R u1 Z41 1)⟩,⟨Z1030,Z4853,Z1030,Z1030⟩,⟨(R Z1923 u117 117),(R Z5454 u91 91),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),Z6032,(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4247,(R Z7591 u28 28),(R u71 Z318 71)⟩,⟨Z1193,(R Z5128 u84 84),Z1193,Z1193⟩,⟨Z2149,(R Z5567 u48 48),Z2149,Z2149⟩,⟨(R u62 Z3189 62),(R Z6254 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4468 u96 96) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1558,(R Z5245 u96 96),Z1558,Z1558⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z5668 u117 117),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3447,(R Z6538 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z749 71),Z4687,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1761,(R (R Z5362 u90 90) u127 127),Z1761,Z1761⟩,⟨Z2656,(R Z5788 u127 127),Z2656,Z2656⟩,⟨Z3644,Z6817,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,Z7094,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,(R Z5062 u84 84),Z1080,Z1080⟩,⟨Z1959,(R Z5483 u91 91),Z1959,Z1959⟩,⟨(R u121 Z2952 121),(R Z6086 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4294 u90 90),(R (R Z7695 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R (R Z5153 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2230 107),(R Z5590 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3209 126),Z6366,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 Z559 16),Z4516,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5273 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),(R Z5698 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3503,(R Z6612 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4761 u48 48) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),(R (R Z5390 u48 48) u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2680,(R (R Z5839 u48 48) u117 117),Z2680,Z2680⟩,⟨Z3708,(R Z6864 u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R Z6899 u116 116),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R (R Z4800 u91 91) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1836,(R Z5419 u91 91),Z1836,Z1836⟩,⟨(R u62 Z2789 62),Z5918,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4128 u84 84) u90 90),(R Z7172 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R (R Z5089 u84 84) u91 91) u96 96),Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R Z5511 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6154 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4368 u91 91) u127 127),(R (R Z7760 u28 28) u104 104),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2304,(R Z5630 u96 96),Z2304,Z2304⟩,⟨Z3333,Z6416,Z3333,Z3333⟩⟩,⟨⟨(R Z646 u78 78),Z4582,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1706,(R (R Z5319 u90 90) u91 91),Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z5738,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R (R Z6682 u104 104) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,Z6953,(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R (R Z4837 u96 96) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1888,(R (R (R Z5439 u91 91) u96 96) u117 117),Z1888,Z1888⟩,⟨(R Z2848 u56 56),Z6002,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z296,(R Z4183 u84 84),Z7364,Z296⟩,⟨(R u71 Z1161 71),(R (R Z5111 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5540,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6212,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4421 u96 96),(R (R Z7810 u104 104) u116 116),(R u14 Z459 14)⟩,⟨Z1487,(R Z5211 u91 91),Z1487,Z1487⟩,⟨Z2339,Z5653,Z2339,Z2339⟩,⟨Z3386,Z6484,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4655 u48 48),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1749,(R (R (R Z5345 u48 48) u90 90) u96 96),Z1749,Z1749⟩,⟨(R Z2612 u116 116),(R Z5769 u48 48),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3610,Z6741,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7043 u28 28),(R u1 Z45 1)⟩,⟨Z1047,(R Z4864 u117 117),Z1047,Z1047⟩,⟨Z1928,(R (R Z5460 u91 91) u117 117),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6046,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4268 u90 90),(R (R Z7595 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R (R Z5134 u84 84) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2159,Z5572,Z2159,Z2159⟩,⟨(R u126 Z3197 126),Z6268,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4484,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1566,Z5252,Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z5681,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,(R (R Z6554 u28 28) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4703,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1765,(R Z5367 u90 90),Z1765,Z1765⟩,⟨(R Z2660 u116 116),(R Z5821 u48 48),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3651,(R Z6840 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3918,(R Z7128 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5068 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1973 u104 104),(R (R Z5488 u48 48) u91 91),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2956 121),Z6098,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4306 u90 90),(R Z7735 u28 28),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5166 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2235 107),(R Z5596 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3231,Z6374,Z3231,Z3231⟩⟩,⟨⟨Z580,Z4531,Z580,Z580⟩,⟨(R u1 Z1668 1),(R Z5292 u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2451 u127 127),(R Z5707 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3521,Z6628,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),(R Z4771 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z5395 u90 90),Z1820,Z1820⟩,⟨(R Z2689 u56 56),(R Z5845 u48 48),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3725,(R (R Z6876 u104 104) u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,Z6918,(R u1 Z16 1)⟩,⟨Z917,(R Z4805 u91 91),Z917,Z917⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z5424 u48 48) u91 91),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z5956,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4144 u84 84),(R Z7248 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R (R Z5095 u48 48) u84 84) u91 91),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z5516 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6166,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4380,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u65 Z424 65)⟩,⟨Z1459,(R Z5196 u90 90),Z1459,Z1459⟩,⟨Z2316,(R (R (R Z5634 u48 48) u96 96) u117 117),Z2316,Z2316⟩,⟨Z3352,(R Z6436 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z651,(R Z4624 u48 48),Z651,Z651⟩,⟨Z1723,(R (R Z5325 u90 90) u91 91),Z1723,Z1723⟩,⟨Z2576,(R Z5743 u117 117),Z2576,Z2576⟩,⟨Z3570,(R (R Z6694 u108 108) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z6986,(R u65 Z32 65)⟩,⟨Z976,(R Z4842 u48 48),Z976,Z976⟩,⟨Z1897,(R Z5444 u91 91),Z1897,Z1897⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6012 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4211,Z7516,(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R (R Z5117 u84 84) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5549,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6226 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4432 u96 96),(R (R Z7828 u108 108) u116 116),(R Z488 u78 78)⟩,⟨Z1497,(R (R Z5218 u91 91) u117 117),Z1497,Z1497⟩,⟨Z2346,Z5658,Z2346,Z2346⟩,⟨Z3424,Z6508,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),(R Z4666 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R (R Z5350 u90 90) u96 96),Z1753,Z1753⟩,⟨Z2623,Z5774,Z2623,Z2623⟩,⟨Z3615,Z6757,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R Z7058 u28 28),(R u65 Z65 65)⟩,⟨Z1070,(R Z4884 u48 48),Z1070,Z1070⟩,⟨Z1937,(R (R Z5466 u48 48) u91 91),Z1937,Z1937⟩,⟨(R u57 Z2944 57),(R Z6062 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4275 u90 90),(R Z7643 u28 28),(R u71 Z327 71)⟩,⟨Z1235,(R (R Z5141 u48 48) u84 84),Z1235,Z1235⟩,⟨Z2180,(R Z5577 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3201 126),(R Z6288 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z546,Z4490,Z546,Z546⟩,⟨Z1579,(R Z5261 u48 48),Z1579,Z1579⟩,⟨Z2401,(R Z5688 u48 48),Z2401,Z2401⟩,⟨Z3472,Z6580,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),(R Z4715 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1789 u43 43),(R (R Z5372 u90 90) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2664 u116 116),Z5826,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3677,(R (R Z6846 u28 28) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z162,(R Z3997 u96 96),(R (R Z7135 u28 28) u116 116),Z162⟩,⟨Z1103,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1103,Z1103⟩,⟨Z1977,(R (R (R Z5493 u48 48) u91 91) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z6114,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4312 u90 90) u127 127),(R Z7740 u28 28),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1353,(R (R Z5173 u48 48) u84 84),Z1353,Z1353⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5602 u96 96),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R Z3235 u64 64),(R Z6382 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z596 u108 108),Z4547,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1677 1),(R (R Z5297 u48 48) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5713 u117 117),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3527,(R Z6640 u108 108),Z3527,Z3527⟩⟩,⟨⟨Z875,(R (R Z4786 u90 90) u96 96),Z875,Z875⟩,⟨Z1824,(R (R (R Z5399 u48 48) u90 90) u117 117),Z1824,Z1824⟩,⟨Z2732,(R (R Z5852 u48 48) u127 127),Z2732,Z2732⟩,⟨Z3732,Z6887,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,Z6923,(R u65 Z20 65)⟩,⟨Z940,(R (R Z4812 u91 91) u127 127),Z940,Z940⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5429 u91 91),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u126 Z2818 126),Z5976,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4160 u84 84),Z7308,(R u14 Z265 14)⟩,⟨(R u7 Z1139 7),(R (R Z5100 u84 84) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5521,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z3046 121),Z6180,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4396 u48 48),Z7770,(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R (R Z5201 u48 48) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2321,(R Z5641 u96 96),Z2321,Z2321⟩,⟨Z3359,Z6452,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z657 14),(R Z4635 u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1734,(R Z5332 u90 90),Z1734,Z1734⟩,⟨Z2584,(R (R Z5749 u117 117) u127 127),Z2584,Z2584⟩,⟨Z3579,(R Z6712 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R (R Z6996 u28 28) u104 104),(R u1 Z36 1)⟩,⟨Z983,(R Z4848 u127 127),Z983,Z983⟩,⟨Z1919,(R Z5449 u91 91),Z1919,Z1919⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6024 u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4232,(R Z7578 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z5562 u117 117),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6240,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4452 u96 96),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5236 u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u62 Z2356 62),Z5664,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3430,(R Z6528 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4672 u48 48) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,(R (R Z5356 u48 48) u90 90),Z1757,Z1757⟩,⟨Z2637,(R Z5779 u117 117),Z2637,Z2637⟩,⟨Z3623,(R Z6796 u28 28),Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R Z7063 u104 104),(R u65 Z69 65)⟩,⟨(R Z1075 u117 117),(R (R Z4900 u117 117) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1949,(R Z5471 u91 91),Z1949,Z1949⟩,⟨(R u57 Z2948 57),Z6078,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4286 u48 48) u90 90),(R Z7673 u104 104),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5146 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,(R (R Z5583 u117 117) u127 127),Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z6356,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 Z551 16),Z4506,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5266,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2426 u43 43) u48 48),Z5693,(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,⟨Z3491,(R Z6596 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),(R Z4732 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1796 107),(R Z5377 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2670,(R Z5833 u117 117),Z2670,Z2670⟩,⟨Z3692,Z6856,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z182,(R Z4021 u48 48),(R Z7147 u104 104),Z182⟩,⟨Z1108,(R (R Z5080 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R (R Z5499 u91 91) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),(R Z6130 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4321 u91 91),(R (R Z7749 u28 28) u104 104),(R u71 Z366 71)⟩,⟨Z1360,(R Z5178 u84 84),Z1360,Z1360⟩,⟨Z2258,(R Z5611 u96 96),Z2258,Z2258⟩,⟨Z3318,Z6392,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z603 14),(R Z4561 u48 48),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u65 Z1692 65),(R Z5303 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z5726,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z6652,Z3534,Z3534⟩⟩,⟨⟨Z882,(R Z4791 u90 90),Z882,Z882⟩,⟨Z1828,(R (R Z5404 u90 90) u117 117),Z1828,Z1828⟩,⟨Z2741,(R Z5858 u117 117),Z2741,Z2741⟩,⟨Z3739,(R Z6891 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z6896 u104 104),(R u1 Z5 1)⟩,⟨Z909,(R Z4797 u90 90),Z909,Z909⟩,⟨Z1833,(R (R Z5413 u90 90) u117 117),Z1833,Z1833⟩,⟨(R u62 Z2777 62),(R (R Z5871 u117 117) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4046 u127 127),(R Z7166 u104 104),(R Z191 u84 84)⟩,⟨Z1118,(R (R Z5086 u84 84) u90 90),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R (R Z5508 u91 91) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6148,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4352 u91 91),(R (R Z7755 u28 28) u108 108),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R Z5185 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,(R (R Z5625 u48 48) u96 96),Z2295,Z2295⟩,⟨Z3326,Z6408,Z3326,Z3326⟩⟩,⟨⟨Z638,Z4568,Z638,Z638⟩,⟨(R u65 Z1701 65),(R (R Z5313 u90 90) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R (R Z5734 u48 48) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3551,(R Z6668 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3805,Z6931,(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z4826 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1877,(R (R (R Z5436 u48 48) u91 91) u96 96),Z1877,Z1877⟩,⟨Z2840,Z5996,Z2840,Z2840⟩⟩,⟨⟨Z292,(R (R Z4173 u84 84) u117 117),(R Z7338 u104 104),Z292⟩,⟨(R u7 Z1148 7),(R Z5107 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),Z5530,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3092 u64 64),Z6200,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4415,(R Z7798 u104 104),(R u14 Z453 14)⟩,⟨Z1481,(R (R Z5207 u90 90) u127 127),Z1481,Z1481⟩,⟨Z2332,(R (R Z5648 u96 96) u117 117),Z2332,Z2332⟩,⟨Z3382,Z6472,Z3382,Z3382⟩⟩,⟨⟨Z705,(R Z4650 u48 48),Z705,Z705⟩,⟨Z1743,(R (R Z5341 u90 90) u96 96),Z1743,Z1743⟩,⟨(R Z2608 u116 116),Z5766,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3595,Z6725,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R Z7025 u116 116),(R u1 Z42 1)⟩,⟨Z1032,(R Z4861 u48 48),Z1032,Z1032⟩,⟨Z1924,(R Z5456 u91 91),Z1924,Z1924⟩,⟨(R u57 Z2937 57),Z6036,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R (R Z7592 u28 28) u104 104),(R u71 Z319 71)⟩,⟨Z1203,(R (R Z5131 u48 48) u84 84),Z1203,Z1203⟩,⟨Z2151,(R (R Z5568 u48 48) u117 117),Z2151,Z2151⟩,⟨(R u62 Z3191 62),(R Z6256 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4469,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1560,Z5247,Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z5670,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,(R Z6542 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z751 71),Z4688,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,(R Z5363 u90 90),Z1762,Z1762⟩,⟨Z2657,(R Z5817 u48 48),Z2657,Z2657⟩,⟨Z3645,Z6823,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R Z7097 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5063 u84 84),Z1082,Z1082⟩,⟨Z1968,(R (R Z5484 u91 91) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2953 121),Z6090,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4298 u90 90) u117 117),Z7704,(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5155 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u107 Z2232 107),(R (R Z5591 u48 48) u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3210 126),Z6368,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u16 Z564 16),Z4524,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨(R u107 Z2434 107),Z5700,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3505,(R Z6614 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R Z4762 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z5391 u90 90),Z1814,Z1814⟩,⟨Z2681,(R Z5841 u48 48),Z2681,Z2681⟩,⟨Z3710,(R Z6865 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,Z6900,(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4801 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1837,(R Z5420 u91 91),Z1837,Z1837⟩,⟨(R u62 Z2790 62),Z5930,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4131 u84 84) u91 91),(R Z7178 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R Z5090 u84 84) u91 91),Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R Z5513 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z6158,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u96 96),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z418 65)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R Z5192 u84 84) u127 127),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨Z2308,(R (R Z5631 u96 96) u127 127),Z2308,Z2308⟩,⟨Z3339,Z6424,Z3339,Z3339⟩⟩,⟨⟨(R Z647 u78 78),Z4583,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1712,(R (R (R Z5320 u48 48) u90 90) u91 91),Z1712,Z1712⟩,⟨(R Z2556 u117 117),(R Z5739 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3566,(R (R Z6684 u104 104) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z6961 u28 28),(R u65 Z29 65)⟩,⟨Z971,Z4838,Z971,Z971⟩,⟨Z1893,(R (R Z5441 u91 91) u96 96),Z1893,Z1893⟩,⟨(R Z2850 u56 56),Z6004,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4184 u84 84),(R Z7491 u28 28),(R Z297 u78 78)⟩,⟨(R u71 Z1163 71),(R Z5113 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z5541 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u108 108),(R Z6216 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z470,(R Z4424 u96 96),(R (R Z7813 u108 108) u116 116),Z470⟩,⟨Z1490,(R Z5212 u91 91),Z1490,Z1490⟩,⟨Z2342,Z5655,Z2342,Z2342⟩,⟨Z3388,(R Z6488 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4658 u48 48) u117 117),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1750,(R (R Z5346 u90 90) u96 96),Z1750,Z1750⟩,⟨Z2613,(R (R Z5770 u48 48) u117 117),Z2613,Z2613⟩,⟨Z3611,(R Z6743 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7054,(R u65 Z62 65)⟩,⟨Z1049,Z4866,Z1049,Z1049⟩,⟨Z1930,(R Z5462 u91 91),Z1930,Z1930⟩,⟨(R u57 Z2941 57),Z6052,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4271 u90 90),(R Z7596 u28 28),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),(R Z5136 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2161,(R Z5573 u117 117),Z2161,Z2161⟩,⟨(R u126 Z3198 126),Z6272,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4485 u48 48),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1571,(R Z5254 u117 117),Z1571,Z1571⟩,⟨(R u126 Z2388 126),Z5685,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,(R (R Z6562 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4704,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1768,(R Z5368 u90 90),Z1768,Z1768⟩,⟨(R Z2661 u116 116),(R (R Z5822 u48 48) u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3661,(R Z6841 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3951,(R Z7130 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5069 u84 84) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1974 u104 104),(R (R Z5489 u48 48) u91 91),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2957 121),Z6100,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4307 u90 90),(R (R Z7736 u28 28) u104 104),(R u7 Z340 7)⟩,⟨(R Z1312 u28 28),(R (R Z5168 u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5597 u96 96) u127 127),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3232 u64 64),Z6376,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z586,Z4532,Z586,Z586⟩,⟨(R u1 Z1672 1),(R Z5293 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5710 u48 48),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3522,Z6632,Z3522,Z3522⟩⟩,⟨⟨Z864,Z4773,Z864,Z864⟩,⟨Z1821,(R (R Z5396 u90 90) u127 127),Z1821,Z1821⟩,⟨(R Z2692 u56 56),(R (R Z5846 u48 48) u127 127),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3727,(R (R Z6879 u108 108) u116 116),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,Z6919,(R u1 Z17 1)⟩,⟨Z922,(R (R Z4806 u48 48) u91 91),Z922,Z922⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5425 u91 91),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z5958,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4148 u84 84),(R Z7251 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5096 u84 84) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u104 104),(R (R Z5517 u96 96) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3029 57),Z6168,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4384,(R (R Z7765 u28 28) u108 108),(R u65 Z427 65)⟩,⟨Z1461,(R Z5197 u90 90),Z1461,Z1461⟩,⟨Z2318,(R (R Z5636 u48 48) u96 96),Z2318,Z2318⟩,⟨Z3353,Z6440,Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4628,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1724,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1724,Z1724⟩,⟨Z2579,Z5745,Z2579,Z2579⟩,⟨Z3572,(R Z6700 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R Z6992 u28 28),(R u65 Z33 65)⟩,⟨Z977,Z4844,Z977,Z977⟩,⟨Z1898,(R Z5446 u91 91),Z1898,Z1898⟩,⟨(R u120 Z2908 120),(R Z6016 u108 108),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4215,(R Z7522 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5120 u48 48) u84 84) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5559 u48 48),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6228 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4441 u48 48) u96 96),(R (R (R Z7844 u104 104) u108 108) u116 116),(R (R Z489 u78 78) u90 90)⟩,⟨Z1498,(R Z5220 u91 91),Z1498,Z1498⟩,⟨Z2347,(R Z5659 u117 117),Z2347,Z2347⟩,⟨Z3425,Z6512,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R Z4667 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,(R (R (R Z5351 u90 90) u96 96) u127 127),Z1754,Z1754⟩,⟨Z2626,(R Z5775 u117 117),Z2626,Z2626⟩,⟨Z3616,Z6767,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,Z7059,(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),(R (R Z4885 u48 48) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1943,(R Z5467 u91 91),Z1943,Z1943⟩,⟨(R u57 Z2945 57),Z6068,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4283 u90 90),(R (R Z7648 u28 28) u108 108),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z5142 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u108 108),Z5579,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3202 126),Z6292,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u16 Z547 16),Z4492,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5262,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2415,(R (R Z5689 u48 48) u117 117),Z2415,Z2415⟩,⟨Z3475,(R Z6584 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z817 1),(R Z4716 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),(R Z5374 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2665,(R Z5827 u127 127),Z2665,Z2665⟩,⟨Z3689,Z6848,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z163,Z4002,(R Z7136 u28 28),Z163⟩,⟨Z1104,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1104,Z1104⟩,⟨(R u7 Z1981 7),(R (R Z5495 u91 91) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6118,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4316 u91 91),(R Z7741 u28 28),(R u7 Z344 7)⟩,⟨Z1355,(R (R (R Z5174 u48 48) u84 84) u117 117),Z1355,Z1355⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z5607 u96 96) u127 127),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6384 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4548,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u1 Z1678 1),(R Z5299 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),Z5715,(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨Z3530,Z6644,Z3530,Z3530⟩⟩,⟨⟨Z877,(R Z4787 u90 90),Z877,Z877⟩,⟨Z1825,(R (R Z5401 u48 48) u90 90),Z1825,Z1825⟩,⟨Z2735,(R Z5853 u117 117),Z2735,Z2735⟩,⟨Z3733,Z6888,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z6924,(R u65 Z21 65)⟩,⟨Z941,(R Z4813 u96 96),Z941,Z941⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z5431 u91 91) u96 96),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2825,Z5980,Z2825,Z2825⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4162 u48 48) u84 84),(R Z7322 u28 28),(R u14 Z267 14)⟩,⟨(R u7 Z1141 7),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5522,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6184,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z436,Z4400,(R Z7772 u108 108),Z436⟩,⟨(R Z1471 u30 30),(R Z5202 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2323,(R (R Z5642 u96 96) u127 127),Z2323,Z2323⟩,⟨Z3372,(R Z6454 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4636 u117 117),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1735,(R (R Z5333 u48 48) u90 90),Z1735,Z1735⟩,⟨Z2585,(R Z5752 u127 127),Z2585,Z2585⟩,⟨Z3589,Z6713,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R (R Z6997 u28 28) u108 108),(R u1 Z37 1)⟩,⟨Z986,Z4849,Z986,Z986⟩,⟨(R Z1920 u117 117),(R (R Z5450 u91 91) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),Z6029,(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4236,(R Z7588 u28 28),(R u7 Z315 7)⟩,⟨Z1182,(R (R Z5125 u84 84) u96 96),Z1182,Z1182⟩,⟨Z2138,Z5564,Z2138,Z2138⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6244,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4456 u96 96) u117 117),Z493,Z493⟩,⟨Z1553,(R Z5237 u96 96),Z1553,Z1553⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5665 u48 48),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3443,Z6532,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),(R Z4679 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,(R Z5357 u90 90),Z1758,Z1758⟩,⟨Z2651,Z5781,Z2651,Z2651⟩,⟨Z3632,Z6806,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,Z7067,(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5057 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1950,(R (R Z5472 u91 91) u127 127),Z1950,Z1950⟩,⟨(R u121 Z2949 121),Z6080,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4287 u48 48) u90 90),Z7675,(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),(R (R Z5150 u48 48) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2188 u108 108),(R Z5586 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3206 126),Z6360,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 Z553 16),Z4508,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z5270 u48 48),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R Z2427 u43 43),(R Z5694 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,Z6600,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R Z4751 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R (R Z5378 u90 90) u117 117),Z1797,Z1797⟩,⟨Z2674,(R (R Z5834 u117 117) u127 127),Z2674,Z2674⟩,⟨Z3694,(R Z6858 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z185,(R Z4022 u48 48),(R Z7154 u108 108),Z185⟩,⟨Z1110,(R (R (R Z5081 u48 48) u84 84) u90 90),Z1110,Z1110⟩,⟨(R u7 Z1990 7),(R Z5501 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2965,Z6134,Z2965,Z2965⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4323 u91 91),(R (R Z7750 u28 28) u108 108),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1362 u28 28),(R (R Z5179 u84 84) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2262,(R Z5612 u96 96),Z2262,Z2262⟩,⟨Z3319,(R Z6394 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z606 14),(R Z4562 u48 48),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u65 Z1694 65),Z5305,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z5727,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z6654 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z883,(R (R Z4792 u48 48) u90 90),Z883,Z883⟩,⟨Z1829,(R Z5406 u90 90),Z1829,Z1829⟩,⟨Z2743,(R (R Z5859 u117 117) u127 127),Z2743,Z2743⟩,⟨Z3741,Z6892,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R Z6897 u108 108),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4798 u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1834,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1834,Z1834⟩,⟨(R u62 Z2780 62),Z5886,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4123 u84 84),(R (R Z7168 u108 108) u116 116),(R Z192 u84 84)⟩,⟨Z1123,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1997 7),(R Z5509 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6150 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4356 u91 91) u117 117),(R (R Z7757 u28 28) u116 116),(R u1 Z404 1)⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R Z5186 u84 84) u127 127),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2297,(R Z5627 u96 96),Z2297,Z2297⟩,⟨Z3327,(R Z6410 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z641,Z4571,Z641,Z641⟩,⟨(R u65 Z1703 65),(R (R Z5315 u90 90) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z5736 u48 48),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3559,Z6672,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,Z6947,(R u65 Z26 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4828 u96 96),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1879,(R (R Z5437 u91 91) u96 96),Z1879,Z1879⟩,⟨Z2842,Z5998,Z2842,Z2842⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4175 u84 84) u117 117),(R Z7353 u28 28),(R Z294 u78 78)⟩,⟨(R u7 Z1149 7),(R (R Z5108 u48 48) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2105 u43 43),(R Z5531 u127 127),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6204,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z456,Z4416,(R Z7799 u108 108),Z456⟩,⟨Z1484,(R Z5208 u91 91),Z1484,Z1484⟩,⟨Z2334,(R (R (R Z5649 u96 96) u117 117) u127 127),Z2334,Z2334⟩,⟨Z3384,(R Z6476 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4652 u48 48),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1744,(R (R Z5342 u90 90) u96 96),Z1744,Z1744⟩,⟨(R Z2610 u116 116),(R Z5767 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3596,Z6732,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,Z7026,(R u1 Z43 1)⟩,⟨Z1044,Z4862,Z1044,Z1044⟩,⟨Z1925,(R (R Z5457 u48 48) u91 91),Z1925,Z1925⟩,⟨(R u57 Z2938 57),Z6038,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4260 u90 90),(R (R Z7593 u28 28) u108 108),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R Z5132 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2154,(R Z5570 u48 48),Z2154,Z2154⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6260,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4471,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1563,Z5248,Z1563,Z1563⟩,⟨(R u126 Z2380 126),(R Z5671 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,(R Z6546 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z754 u80 80),(R Z4692 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1763,(R Z5365 u90 90),Z1763,Z1763⟩,⟨Z2658,(R Z5818 u48 48),Z2658,Z2658⟩,⟨Z3647,(R Z6829 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,Z7106,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1083,(R (R Z5066 u48 48) u84 84),Z1083,Z1083⟩,⟨(R Z1971 u104 104),(R Z5486 u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2954 121),Z6092,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4299 u90 90) u117 117),(R Z7733 u28 28),(R u7 Z337 7)⟩,⟨Z1296,(R (R Z5156 u84 84) u127 127),Z1296,Z1296⟩,⟨(R u107 Z2233 107),(R Z5592 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3228,Z6370,Z3228,Z3228⟩⟩,⟨⟨Z574,(R Z4527 u48 48),Z574,Z574⟩,⟨(R u1 Z1663 1),(R Z5276 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2438 107),(R Z5703 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3506,Z6620,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R Z4763 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5392 u90 90),Z1818,Z1818⟩,⟨Z2682,(R (R Z5842 u48 48) u127 127),Z2682,Z2682⟩,⟨Z3713,(R Z6867 u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z6901,(R u1 Z14 1)⟩,⟨(R Z915 u90 90),(R Z4802 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1838,(R Z5421 u91 91),Z1838,Z1838⟩,⟨(R u62 Z2792 62),(R Z5934 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4136 u84 84),Z7179,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R Z5091 u84 84) u91 91),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R (R Z5514 u48 48) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),Z6160,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4372 u96 96),(R (R Z7762 u28 28) u104 104),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5193 u90 90) u91 91),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2310,(R (R Z5632 u48 48) u96 96),Z2310,Z2310⟩,⟨Z3341,Z6428,Z3341,Z3341⟩⟩,⟨⟨(R Z649 u78 78),Z4584,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1717,(R (R Z5321 u90 90) u91 91),Z1717,Z1717⟩,⟨Z2560,Z5741,Z2560,Z2560⟩,⟨Z3568,(R Z6688 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,Z6965,(R u65 Z30 65)⟩,⟨Z973,Z4839,Z973,Z973⟩,⟨Z1894,(R (R (R Z5442 u91 91) u96 96) u127 127),Z1894,Z1894⟩,⟨(R u120 Z2857 120),Z6008,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4188 u84 84) u127 127),Z7506,(R Z298 u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z5114 u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R Z5544 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6220 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z481,(R Z4426 u96 96),(R (R Z7823 u104 104) u108 108),Z481⟩,⟨Z1495,(R (R Z5215 u48 48) u91 91),Z1495,Z1495⟩,⟨Z2344,(R Z5656 u48 48),Z2344,Z2344⟩,⟨Z3390,Z6492,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4659 u48 48) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,(R (R Z5347 u90 90) u96 96),Z1751,Z1751⟩,⟨Z2619,(R Z5772 u48 48),Z2619,Z2619⟩,⟨Z3613,(R Z6744 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,Z7055,(R u65 Z63 65)⟩,⟨Z1051,(R Z4867 u127 127),Z1051,Z1051⟩,⟨Z1931,(R (R Z5463 u91 91) u127 127),Z1931,Z1931⟩,⟨(R u57 Z2942 57),Z6056,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4272 u90 90),Z7604,(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R (R Z5137 u84 84) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2162,Z5575,Z2162,Z2162⟩,⟨(R u126 Z3199 126),(R Z6276 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4486 u48 48),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1574,Z5256,Z1574,Z1574⟩,⟨(R u126 Z2391 126),(R Z5686 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,Z6572,Z3469,Z3469⟩⟩,⟨⟨(R (R u16 Z783 16) u48 48),(R Z4707 u127 127),(R (R u16 Z783 16) u48 48),(R (R u16 Z783 16) u48 48)⟩,⟨(R Z1787 u43 43),(R (R Z5369 u90 90) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2662 u116 116),Z5823,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3663,(R (R Z6843 u28 28) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3959 u117 117),(R (R Z7133 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5071 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1975,(R (R (R Z5490 u48 48) u91 91) u117 117),Z1975,Z1975⟩,⟨(R u121 Z2958 121),Z6104,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4308 u90 90),(R (R Z7737 u28 28) u108 108),(R u7 Z341 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5170 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5598 u96 96),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R Z3233 u64 64),Z6378,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4536,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u1 Z1674 1),(R (R Z5294 u48 48) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),Z5711,(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨Z3524,(R Z6634 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z866,Z4774,Z866,Z866⟩,⟨Z1822,(R (R Z5397 u48 48) u90 90),Z1822,Z1822⟩,⟨Z2723,(R (R Z5848 u48 48) u117 117),Z2723,Z2723⟩,⟨Z3729,Z6884,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,Z6920,(R u1 Z18 1)⟩,⟨Z926,(R Z4807 u91 91),Z926,Z926⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5426 u91 91),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z2815 126),Z5964,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4150 u84 84),(R (R Z7253 u28 28) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5097 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u48 48),(R Z5519 u96 96),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3031 57),Z6172,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4392,(R (R Z7768 u28 28) u116 116),(R u65 Z428 65)⟩,⟨Z1464,(R Z5198 u90 90),Z1464,Z1464⟩,⟨Z2319,(R (R (R Z5637 u48 48) u96 96) u127 127),Z2319,Z2319⟩,⟨Z3355,(R Z6444 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4631,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1726,(R (R Z5327 u90 90) u96 96),Z1726,Z1726⟩,⟨Z2581,(R Z5746 u127 127),Z2581,Z2581⟩,⟨Z3574,(R Z6704 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R Z6993 u28 28),(R u65 Z34 65)⟩,⟨Z980,(R Z4845 u117 117),Z980,Z980⟩,⟨Z1899,(R (R Z5447 u48 48) u91 91),Z1899,Z1899⟩,⟨(R u120 Z2913 120),Z6020,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4223,(R (R Z7529 u28 28) u116 116),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R Z5121 u84 84) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5560,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6232,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4442 u48 48) u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1499,(R Z5228 u48 48),Z1499,Z1499⟩,⟨Z2348,Z5661,Z2348,Z2348⟩,⟨Z3427,(R Z6516 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),(R Z4668 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R Z5352 u90 90),Z1755,Z1755⟩,⟨Z2632,Z5777,Z2632,Z2632⟩,⟨Z3619,Z6770,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,Z7061,(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),(R Z4887 u48 48),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1945,(R Z5468 u91 91),Z1945,Z1945⟩,⟨(R u57 Z2946 57),Z6070,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4284 u90 90),(R (R Z7650 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R Z5143 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u108 108),(R Z5580 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3203 126),Z6350,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z548,Z4496,Z548,Z548⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z5263,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R (R Z2423 u43 43) u48 48),(R Z5691 u48 48),(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,⟨Z3488,(R Z6588 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4720 u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R (R Z5375 u48 48) u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2668,Z5830,Z2668,Z2668⟩,⟨Z3690,Z6849,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z164,Z4006,(R Z7143 u116 116),Z164⟩,⟨Z1105,(R (R Z5076 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5497 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6120,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4319 u91 91) u96 96),(R Z7742 u28 28),(R u71 Z361 71)⟩,⟨Z1358,(R (R Z5176 u48 48) u84 84),Z1358,Z1358⟩,⟨(R u107 Z2241 107),(R Z5609 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3302 126),(R Z6386 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4552 u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1680,Z5301,Z1680,Z1680⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),(R Z5716 u127 127),(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,⟨Z3531,(R Z6646 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z878,(R Z4788 u90 90),Z878,Z878⟩,⟨Z1826,(R (R (R Z5402 u48 48) u90 90) u127 127),Z1826,Z1826⟩,⟨Z2738,Z5855,Z2738,Z2738⟩,⟨Z3735,Z6889,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,Z6925,(R u65 Z22 65)⟩,⟨Z942,Z4814,Z942,Z942⟩,⟨Z1871,(R (R Z5432 u91 91) u96 96),Z1871,Z1871⟩,⟨Z2836,Z5984,Z2836,Z2836⟩⟩,⟨⟨Z270,(R Z4167 u84 84),Z7332,Z270⟩,⟨(R u7 Z1143 7),(R (R Z5102 u84 84) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5524,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6188,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z440,Z4404,(R Z7778 u108 108),Z440⟩,⟨(R Z1472 u30 30),(R Z5203 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2325,(R (R Z5643 u96 96) u117 117),Z2325,Z2325⟩,⟨Z3373,Z6460,Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4643,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1739,(R Z5334 u90 90),Z1739,Z1739⟩,⟨Z2596,(R Z5761 u48 48),Z2596,Z2596⟩,⟨Z3591,Z6715,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R (R Z6999 u28 28) u116 116),(R u1 Z38 1)⟩,⟨Z989,Z4851,Z989,Z989⟩,⟨(R Z1921 u117 117),(R Z5452 u91 91),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6030,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4239 u117 117),(R Z7589 u28 28),(R u7 Z316 7)⟩,⟨Z1184,(R (R (R Z5126 u84 84) u96 96) u127 127),Z1184,Z1184⟩,⟨Z2140,(R Z5565 u127 127),Z2140,Z2140⟩,⟨(R u62 Z3181 62),Z6248,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z514,(R Z4464 u96 96),Z514,Z514⟩,⟨Z1554,(R (R Z5240 u48 48) u96 96),Z1554,Z1554⟩,⟨(R u62 Z2365 62),Z5666,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3445,(R Z6534 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),(R Z4680 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1759,(R Z5358 u90 90),Z1759,Z1759⟩,⟨Z2652,(R Z5784 u117 117),Z2652,Z2652⟩,⟨Z3635,(R Z6808 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R Z7085 u28 28),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5058 u84 84) u91 91),Z1077,Z1077⟩,⟨Z1955,(R (R Z5481 u48 48) u91 91),Z1955,Z1955⟩,⟨(R u121 Z2950 121),(R Z6082 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4288 u48 48) u90 90),(R Z7676 u116 116),(R u71 Z333 71)⟩,⟨Z1256,(R Z5151 u84 84),Z1256,Z1256⟩,⟨(R u107 Z2226 107),(R Z5587 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3207 126),(R Z6362 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z555,(R Z4512 u127 127),Z555,Z555⟩,⟨(R (R Z1605 u91 91) u127 127),Z5271,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u107 Z2428 107),Z5696,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3500,Z6604,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R Z4756 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),(R Z5380 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2675,(R Z5837 u127 127),Z2675,Z2675⟩,⟨Z3696,(R Z6859 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4026,(R Z7156 u116 116),(R Z188 u84 84)⟩,⟨Z1113,(R (R Z5082 u84 84) u90 90),Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R (R Z5502 u91 91) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6136,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R Z4328 u91 91),(R (R Z7752 u28 28) u116 116),Z387⟩,⟨(R Z1363 u28 28),(R Z5181 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2264 u43 43) u48 48),(R (R Z5613 u96 96) u117 117),(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨Z3321,(R Z6396 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z609 14),(R Z4563 u48 48),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1695 65),(R Z5308 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z5730,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,(R Z6656 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z885,(R Z4793 u90 90),Z885,Z885⟩,⟨Z1830,(R (R Z5407 u90 90) u127 127),Z1830,Z1830⟩,⟨Z2744,(R Z5862 u127 127),Z2744,Z2744⟩,⟨Z3750,Z6893,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,Z6898,(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4799 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1835,(R (R Z5417 u90 90) u127 127),Z1835,Z1835⟩,⟨(R u62 Z2781 62),Z5902,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4124 u84 84),(R Z7170 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R Z5088 u84 84) u91 91),Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R Z5510 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6152 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4364 u91 91),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u1 Z405 1)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R Z5188 u84 84) u117 117),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2299,(R (R Z5628 u96 96) u117 117),Z2299,Z2299⟩,⟨Z3328,(R Z6412 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z644,(R Z4575 u117 117),Z644,Z644⟩,⟨(R u65 Z1704 65),(R (R Z5316 u90 90) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R (R Z5737 u48 48) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,(R Z6680 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3808,(R Z6949 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4834 u96 96) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1885,(R (R Z5438 u91 91) u96 96),Z1885,Z1885⟩,⟨Z2843,Z6000,Z2843,Z2843⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4176 u84 84) u117 117),(R (R Z7360 u28 28) u116 116),(R Z295 u78 78)⟩,⟨(R u71 Z1158 71),(R Z5109 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5535 u48 48),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6208,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z457 14),(R Z4420 u127 127),(R (R Z7808 u104 104) u108 108),(R u14 Z457 14)⟩,⟨Z1485,(R Z5210 u91 91),Z1485,Z1485⟩,⟨Z2336,(R (R Z5652 u96 96) u127 127),Z2336,Z2336⟩,⟨Z3385,(R Z6480 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4654 u48 48),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1746,(R (R Z5344 u90 90) u96 96),Z1746,Z1746⟩,⟨Z2611,(R Z5768 u48 48),Z2611,Z2611⟩,⟨Z3609,(R Z6738 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7037,(R u1 Z44 1)⟩,⟨Z1046,Z4863,Z1046,Z1046⟩,⟨Z1927,(R Z5458 u91 91),Z1927,Z1927⟩,⟨(R u57 Z2939 57),Z6040,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4264 u90 90) u96 96),(R Z7594 u28 28),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),(R Z5133 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2157,(R (R Z5571 u48 48) u127 127),Z2157,Z2157⟩,⟨(R u126 Z3195 126),Z6264,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z520,Z4474,Z520,Z520⟩,⟨Z1564,(R Z5251 u48 48),Z1564,Z1564⟩,⟨(R u126 Z2382 126),(R Z5680 u48 48),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3455,(R (R Z6550 u28 28) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z4696 u117 117),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1764,(R (R Z5366 u48 48) u90 90),Z1764,Z1764⟩,⟨Z2659,(R (R Z5819 u48 48) u117 117),Z2659,Z2659⟩,⟨Z3649,(R Z6839 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R Z7118 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5067 u84 84),Z1088,Z1088⟩,⟨(R Z1972 u104 104),(R (R Z5487 u91 91) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2955 121),(R Z6096 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4300 u90 90) u117 117),(R Z7734 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5165 u48 48) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),(R Z5593 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3230,Z6372,Z3230,Z3230⟩⟩,⟨⟨Z575,(R Z4528 u48 48),Z575,Z575⟩,⟨(R u1 Z1666 1),(R Z5285 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2440 107),(R (R Z5704 u117 117) u127 127),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,(R Z6622 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R Z4768 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R Z5393 u90 90) u117 117),Z1819,Z1819⟩,⟨Z2686,(R (R Z5843 u48 48) u117 117),Z2686,Z2686⟩,⟨Z3715,(R (R Z6874 u104 104) u108 108),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R Z6907 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4803 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,(R Z5423 u91 91),Z1848,Z1848⟩,⟨(R u126 (R u120 Z2809 120) 126),Z5942,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4140 u84 84) u96 96),(R Z7217 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R Z5092 u84 84) u91 91),Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R Z5515 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R Z6162 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4376,(R (R Z7763 u28 28) u108 108),(R u65 Z422 65)⟩,⟨Z1447,(R (R Z5195 u90 90) u96 96),Z1447,Z1447⟩,⟨Z2313,(R (R Z5633 u48 48) u96 96),Z2313,Z2313⟩,⟨Z3351,(R Z6432 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z650 u78 78),(R Z4621 u48 48),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1720,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1720,Z1720⟩,⟨Z2573,(R Z5742 u127 127),Z2573,Z2573⟩,⟨Z3569,(R Z6692 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,Z6976,(R u65 Z31 65)⟩,⟨Z974,Z4841,Z974,Z974⟩,⟨Z1895,(R Z5443 u91 91),Z1895,Z1895⟩,⟨(R u120 Z2858 120),(R Z6010 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4200,(R Z7512 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R (R Z5115 u84 84) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5547 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3124,Z6224,Z3124,Z3124⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4428 u96 96),(R (R Z7825 u104 104) u116 116),(R (R Z487 u78 78) u90 90)⟩,⟨Z1496,(R Z5216 u91 91),Z1496,Z1496⟩,⟨Z2345,Z5657,Z2345,Z2345⟩,⟨Z3422,Z6500,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4660 u48 48) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,(R (R (R Z5348 u90 90) u96 96) u117 117),Z1752,Z1752⟩,⟨Z2620,(R (R Z5773 u48 48) u127 127),Z2620,Z2620⟩,⟨Z3614,(R Z6754 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,Z7056,(R u65 Z64 65)⟩,⟨Z1054,(R Z4883 u48 48),Z1054,Z1054⟩,⟨Z1934,(R Z5465 u91 91),Z1934,Z1934⟩,⟨(R u57 Z2943 57),Z6060,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4274 u90 90),Z7637,(R u71 Z326 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5138 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2171,(R Z5576 u127 127),Z2171,Z2171⟩,⟨(R u126 Z3200 126),Z6284,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4487 u48 48),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1577,Z5258,Z1577,Z1577⟩,⟨(R Z2396 u78 78),(R Z5687 u48 48),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3471,Z6576,Z3471,Z3471⟩⟩,⟨⟨Z811,(R Z4708 u127 127),Z811,Z811⟩,⟨Z1788,(R Z5371 u90 90),Z1788,Z1788⟩,⟨(R Z2663 u116 116),(R Z5824 u117 117),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3675,(R (R Z6844 u28 28) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z3986 u90 90),(R Z7134 u28 28),Z141⟩,⟨(R Z1102 u30 30),(R (R Z5072 u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1976 u104 104),(R (R Z5492 u48 48) u91 91),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2959 121),Z6108,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4309 u90 90) u127 127),(R (R Z7739 u28 28) u116 116),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1352,(R (R Z5172 u48 48) u84 84),Z1352,Z1352⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z5601 u48 48) u96 96),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R Z3234 u64 64),Z6380,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4539 u117 117),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u1 Z1675 1),(R Z5296 u48 48),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2503 u80 80) u108 108),Z5712,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3525,(R Z6636 u104 104),Z3525,Z3525⟩⟩,⟨⟨Z873,(R Z4785 u90 90),Z873,Z873⟩,⟨Z1823,(R (R Z5398 u48 48) u90 90),Z1823,Z1823⟩,⟨Z2729,(R (R (R Z5849 u48 48) u117 117) u127 127),Z2729,Z2729⟩,⟨Z3730,Z6885,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R Z6922 u28 28),(R u65 Z19 65)⟩,⟨Z938,(R (R Z4809 u91 91) u117 117),Z938,Z938⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5427 u91 91) u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 Z2816 126),Z5968,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,(R Z4152 u84 84),(R (R Z7255 u28 28) u116 116),Z247⟩,⟨(R u7 Z1137 7),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u56 56),(R (R Z5520 u96 96) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3033 57),Z6178,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4395 u48 48),Z7769,(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R Z5200 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,(R Z5638 u96 96),Z2320,Z2320⟩,⟨Z3357,Z6448,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4632,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1729,(R Z5328 u90 90),Z1729,Z1729⟩,⟨Z2582,(R Z5748 u117 117),Z2582,Z2582⟩,⟨Z3575,Z6708,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3837,(R Z6995 u28 28),Z35⟩,⟨Z982,Z4847,Z982,Z982⟩,⟨Z1902,(R Z5448 u91 91),Z1902,Z1902⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),(R Z6022 u116 116),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4231,(R Z7568 u28 28),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),(R (R Z5122 u84 84) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5561,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6238,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4448 u96 96),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),(R Z5235 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2354 62),(R Z5662 u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3428,Z6524,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4670 u48 48) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R Z5353 u90 90),Z1756,Z1756⟩,⟨Z2635,(R Z5778 u127 127),Z2635,Z2635⟩,⟨Z3620,Z6772,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7062,(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),Z4896,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1948,(R (R Z5469 u91 91) u117 117),Z1948,Z1948⟩,⟨(R u57 Z2947 57),Z6076,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4285 u48 48) u90 90),Z7661,(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),(R (R Z5144 u84 84) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2186 u108 108),(R Z5582 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3204 126),Z6352,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z550,(R Z4498 u117 117),Z550,Z550⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5264 u117 117),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R Z2425 u48 48),(R (R Z5692 u48 48) u127 127),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3489,Z6592,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z828 1),(R Z4731 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1793 107),(R Z5376 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2669,(R Z5831 u127 127),Z2669,Z2669⟩,⟨Z3691,(R Z6852 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z166,Z4010,Z7146,Z166⟩,⟨Z1107,(R (R Z5077 u84 84) u90 90),Z1107,Z1107⟩,⟨(R u7 Z1986 7),(R (R Z5498 u91 91) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6126,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4320 u91 91) u96 96),(R (R Z7743 u28 28) u104 104),(R u71 Z363 71)⟩,⟨Z1359,(R (R (R Z5177 u48 48) u84 84) u127 127),Z1359,Z1359⟩,⟨Z2256,(R (R Z5610 u48 48) u96 96),Z2256,Z2256⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6390,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z599,Z4560,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5302 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z5725 u48 48),Z2507,Z2507⟩,⟨Z3533,(R Z6648 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z879,(R Z4789 u90 90),Z879,Z879⟩,⟨Z1827,(R Z5403 u90 90),Z1827,Z1827⟩,⟨Z2740,(R Z5856 u127 127),Z2740,Z2740⟩,⟨Z3737,Z6890,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,Z6926,(R u65 Z23 65)⟩,⟨Z943,Z4816,Z943,Z943⟩,⟨Z1874,(R (R Z5433 u91 91) u96 96),Z1874,Z1874⟩,⟨Z2837,(R Z5990 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z286,(R Z4168 u84 84),Z7335,Z286⟩,⟨(R u7 Z1145 7),(R Z5103 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5525 u48 48),Z2083,Z2083⟩,⟨Z3071,Z6192,Z3071,Z3071⟩⟩,⟨⟨(R u14 Z446 14),(R Z4407 u117 117),(R Z7790 u104 104),(R u14 Z446 14)⟩,⟨Z1475,(R (R Z5204 u90 90) u117 117),Z1475,Z1475⟩,⟨Z2326,(R Z5645 u96 96),Z2326,Z2326⟩,⟨Z3375,Z6464,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z4644,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1740,(R (R Z5336 u90 90) u117 117),Z1740,Z1740⟩,⟨Z2605,Z5762,Z2605,Z2605⟩,⟨Z3593,Z6722,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7016,(R u1 Z39 1)⟩,⟨Z1023,(R Z4852 u48 48),Z1023,Z1023⟩,⟨(R Z1922 u117 117),(R (R Z5453 u91 91) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),Z6031,(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4240 u117 117),(R Z7590 u28 28),(R u7 Z317 7)⟩,⟨Z1187,(R Z5127 u84 84),Z1187,Z1187⟩,⟨Z2147,(R Z5566 u48 48),Z2147,Z2147⟩,⟨(R u62 Z3182 62),Z6252,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4467 u96 96) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1557,(R Z5241 u96 96),Z1557,Z1557⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5667,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3446,(R Z6536 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),Z4685,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1760,(R Z5361 u90 90),Z1760,Z1760⟩,⟨Z2655,(R (R Z5785 u117 117) u127 127),Z2655,Z2655⟩,⟨Z3642,Z6812,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,Z7086,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5060 u84 84) u96 96),Z1079,Z1079⟩,⟨Z1957,(R Z5482 u91 91),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z6084 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R Z4291 u90 90),(R Z7688 u28 28),Z334⟩,⟨(R u121 Z1279 121),(R Z5152 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2228 107),(R Z5588 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3208 126),(R Z6363 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u16 Z557 16),Z4515,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u16 Z1614 16),Z5272,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2429,(R Z5697 u127 127),Z2429,Z2429⟩,⟨Z3501,(R Z6610 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R Z4758 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),(R (R Z5381 u90 90) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2676,(R Z5838 u48 48),Z2676,Z2676⟩,⟨Z3706,(R Z6861 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z189,Z4030,Z7157,Z189⟩,⟨Z1114,(R (R Z5083 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R Z5504 u91 91) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6138,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4340 u91 91),(R Z7753 u28 28),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R (R Z5182 u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z5615 u96 96),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3322,Z6400,Z3322,Z3322⟩⟩,⟨⟨Z625,(R Z4564 u48 48),Z625,Z625⟩,⟨(R u65 Z1698 65),(R (R Z5309 u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),(R Z5732 u48 48),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3547,(R Z6660 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z887,(R Z4794 u90 90),Z887,Z887⟩,⟨Z1831,(R Z5410 u90 90),Z1831,Z1831⟩,⟨Z2745,(R Z5864 u117 117),Z2745,Z2745⟩,⟨Z3753,Z6894,Z3753,Z3753⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40659 ok40659)
