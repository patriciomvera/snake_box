import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s18990 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954857684640038952) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 747678904554258440) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348761) (lf 999907975236288582) (lf 53332287348761) (lf 53332287348761)) (lf 3473749)) (node (node (lf 7526974222789667537028) (lf 819749693805723692) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16644571321) (lf 12348686344) (lf 16644571321) (lf 16644571321)) (lf 1843297) (lf 1080949681804935196)) (node (node (lf 963870386419851398) (lf 1008922871206674484) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 963883583311200390) (lf 828747003763834900) (lf 963883583311200390) (lf 963883583311200390)) (lf 991345) (lf 1080981567373705302)) (node (node (lf 106113677893777) (lf 9150593979034708475980) (lf 106113677893777) (lf 106113677893777)) (node (lf 16040714439) (lf 972878685319921696) (lf 16040714439) (lf 16040714439)) (lf 1121531563521802424) (lf 1008922871206674456))) (node (node (node (lf 1597579) (lf 7113965608) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 82468740972552) (lf 3154468903) (lf 3154468903)) (lf 136904298930391) (lf 3424613)) (node (node (lf 5435957261) (lf 1008900880973905964) (lf 5435957261) (lf 5435957261)) (node (lf 11732412989545260630046) (lf 999910174259494920) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15504023779) (lf 131950724382760)) (node (node (lf 85232590957989897410068490) (lf 1117019159478976564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5436383241) (lf 6493992585651732906004) (lf 5436383241) (lf 5436383241)) (lf 62129856929895) (lf 136348770959466)) (node (node (lf 11476983971) (lf 8486484176279750525014) (lf 11476983971) (lf 11476983971)) (node (lf 14295916691) (lf 828759099465662500) (lf 14295916691) (lf 14295916691)) (lf 3260681) (lf 1080989262411497496))) (node (node (node (lf 1105927) (lf 1008911876090232872) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 765702099425329160) (lf 3691421747) (lf 3691421747)) (lf 999920078253867162) (lf 3416479)) (node (node (lf 14161191059) (lf 8412697176895033917484) (lf 14161191059) (lf 14161191059)) (node (lf 13624713411) (lf 7305586270103599759372) (lf 13624713411) (lf 13624713411)) (lf 1892455) (lf 126452897726516)) (node (node (lf 990879889489084564) (lf 918839882200645690) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120410282221763) (lf 7231844335302459260950) (lf 120410282221763) (lf 120410282221763)) (lf 2007267) (lf 126450682626072)) (node (node (lf 1026915284114751620) (lf 9150621013826612281444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510599237781) (lf 882796791798988838) (lf 121510599237781) (lf 121510599237781)) (lf 3293463) (lf 8412490002516081475612))) (node (node (node (lf 1269899) (lf 1117010363385823272) (lf 1269899) (lf 1269899)) (node (lf 135802102669463) (lf 91264834125832) (lf 135802102669463) (lf 135802102669463)) (lf 53332690034775) (lf 123154362794008)) (node (node (lf 954848892909928580) (lf 131948912001076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377182403) (lf 7305658327697637818380) (lf 125908377182403) (lf 125908377182403)) (lf 7584145509) (lf 1026926277217255488)) (node (node (lf 12819095707) (lf 1026943867054456890) (lf 12819095707) (lf 12819095707)) (node (lf 130305886822541) (lf 7305631313796454940698) (lf 130305886822541) (lf 130305886822541)) (lf 7986667575) (lf 981884780365135896)) (node (node (lf 3288670247) (lf 1103500669115629636) (lf 3288670247) (lf 3288670247)) (node (lf 135804250415303) (lf 107764488208452) (lf 135804250415303) (lf 135804250415303)) (lf 3506485) (lf 9150449837458353291292)))) (node (node (node (node (lf 286739) (lf 1035922479140667432) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 891794094777597960) (lf 97318390292621) (lf 97318390292621)) (lf 6510288981) (lf 3359067)) (node (node (lf 1187979) (lf 954857684640104492) (lf 1187979) (lf 1187979)) (node (lf 483381) (lf 104458973855752) (lf 483381) (lf 483381)) (lf 123710025212121) (lf 9328558120)) (node (node (lf 48929945346069) (lf 1080980466318344244) (lf 48929945346069) (lf 48929945346069)) (node (lf 8486466157489704943750) (lf 7969687075554907602964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13282196226605658701864) (lf 1026943869403299936)) (node (node (lf 864779649745649808) (lf 8855401042256591503444) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6510223437) (lf 8191246169420499304480) (lf 6510223437) (lf 6510223437)) (lf 1941725) (lf 1080980466318344216))) (node (node (node (lf 7158066364012550996100) (lf 981884780365135912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 882790193923571720) (lf 7449468967) (lf 7449468967)) (lf 1117015867454570708) (lf 3359083)) (node (node (lf 5436088337) (lf 8412580083304722071596) (lf 5436088337) (lf 5436088337)) (node (lf 105565935550622) (lf 6272559594774731063308) (lf 105565935550622) (lf 105565935550622)) (lf 15504007331) (lf 864785695783780396)) (node (node (lf 981870491076804746) (lf 1008906378532044854) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 729169) (lf 828753600833699860) (lf 729169) (lf 729169)) (lf 131957436235982) (lf 1035913683047514136)) (node (node (lf 15235113123) (lf 9150593984532266614870) (lf 15235113123) (lf 15235113123)) (node (lf 14698569923) (lf 999900283352629284) (lf 14698569923) (lf 14698569923)) (lf 3244301) (lf 774704900767809564))) (node (node (node (lf 581639) (lf 954875276826345512) (lf 581639) (lf 581639)) (node (lf 100067571941522) (lf 882795691481792520) (lf 100067571941522) (lf 100067571941522)) (lf 15101305051) (lf 85770966892568)) (node (node (lf 12013756563) (lf 8855464070661142249516) (lf 12013756563) (lf 12013756563)) (node (lf 14161600707) (lf 7305604284502109274124) (lf 14161600707) (lf 14161600707)) (lf 131407143526599) (lf 136348770959412)) (node (node (lf 2214846487) (lf 1026926274868150330) (lf 2214846487) (lf 2214846487)) (node (lf 981896882577490058) (lf 6493992586751244533782) (lf 981896882577490058) (lf 981896882577490058)) (lf 2023635) (lf 981879282806915096)) (node (node (lf 88858040197222780681601030) (lf 16443179016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9002984002601856041108) (lf 8781559997477323096102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178785) (lf 864776894657495068))) (node (node (node (lf 80999653353768227677749252) (lf 1117012562409111592) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802505322647) (lf 792726996127137800) (lf 135802505322647) (lf 135802505322647)) (lf 123710025195727) (lf 131950455947288)) (node (node (lf 116558702747780) (lf 981890277923356724) (lf 116558702747780) (lf 116558702747780)) (node (lf 125908377182341) (lf 882806691430170636) (lf 125908377182341) (lf 125908377182341)) (lf 8121098343) (lf 1116998270033264704)) (node (node (lf 14966841503) (lf 1117018059967332410) (lf 14966841503) (lf 14966841503)) (node (lf 1062970472097464460) (lf 6493992588950267789338) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16712130743) (lf 126450682773528)) (node (node (lf 2751766537) (lf 693631310173929480) (lf 2751766537) (lf 2751766537)) (node (lf 9076798002144061571270) (lf 1071965575314260038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309887) (lf 8486457122796149047324)))) (node (node (node (node (lf 1204357) (lf 3892740136) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 999880487445102600) (lf 130303739076749) (lf 130303739076749)) (lf 5973385241) (lf 3211615)) (node (node (lf 1302667) (lf 94565113954348) (lf 1302667) (lf 1302667)) (node (lf 532525) (lf 972885277557686280) (lf 532525) (lf 532525)) (lf 123709958095064) (lf 105562444922920)) (node (node (lf 48929945329673) (lf 1026940568519524404) (lf 48929945329673) (lf 48929945329673)) (node (lf 5973352519) (lf 7010483405318030360596) (lf 5973352519) (lf 5973352519)) (lf 16175177957) (lf 125353654567012)) (node (node (lf 1008911880453079184) (lf 8855419056655101018196) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6510223377) (lf 7010510435711887654948) (lf 6510223377) (lf 6510223377)) (lf 16510730462) (lf 117654858416152))) (node (node (node (lf 1409392645) (lf 112155286781992) (lf 1409392645) (lf 1409392645)) (node (lf 132504104607917) (lf 738678302235164680) (lf 132504104607917) (lf 132504104607917)) (lf 1794139) (lf 3359091)) (node (node (lf 11879587985) (lf 8855355984270085161004) (lf 11879587985) (lf 11879587985)) (node (lf 106115691323553) (lf 7305577262904345001996) (lf 106115691323553) (lf 106115691323553)) (lf 130307497681093) (lf 100064886702132)) (node (node (lf 18143888236557) (lf 9150503894947532996662) (lf 18143888236557) (lf 18143888236557)) (node (lf 12101460473105837752328) (lf 972878684514615316) (lf 12101460473105837752328) (lf 12101460473105837752328)) (lf 132507124990128) (lf 94560953106456)) (node (node (lf 55528357437477) (lf 8855464095949909688410) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933972254741) (lf 7305676356389798494246) (lf 48933972254741) (lf 48933972254741)) (lf 3260687) (lf 954848888546983964))) (node (node (node (lf 2751668233) (lf 1117004865827602472) (lf 2751668233) (lf 2751668233)) (node (lf 11437512784544503578646) (lf 1071946878649925640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101305045) (lf 94567328481304)) (node (node (lf 29139004497941) (lf 1116992771199516724) (lf 29139004497941) (lf 29139004497941)) (node (lf 8338874188302428700867) (lf 828750301761896460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941351) (lf 1035927979182309430)) (node (node (lf 6375596059) (lf 981896874993221690) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 101165136740374) (lf 44535388921869) (lf 44535388921869)) (lf 1728691) (lf 3892740120)) (node (node (lf 100066766635142) (lf 1103472078725873686) (lf 100066766635142) (lf 100066766635142)) (node (lf 48934106488855) (lf 7969876238833885413418) (lf 48934106488855) (lf 48934106488855)) (lf 3211559) (lf 85769020932124))) (node (node (node (lf 95118293082253) (lf 1035953265466703912) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076626847213796245654) (lf 999892582073188360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321423) (lf 85770967089180)) (node (node (lf 84023517438318590189256710) (lf 1080969471201902644) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1026937276495052932) (lf 7453376395475658784780) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8121016361) (lf 1035944471588290644)) (node (node (lf 53330676293661) (lf 1117024657037197370) (lf 53330676293661) (lf 53330676293661)) (node (lf 5302214727) (lf 891797393983979546) (lf 5302214727) (lf 5302214727)) (lf 16577781975) (lf 954875276826345496)) (node (node (lf 90068884478223274941366282) (lf 765688905285599240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798002144061472918) (lf 972881979022901310) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162443) (lf 9150566931048665137180)))) (node (node (node (node (lf 1335431) (lf 119852807651368) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 101165136265224) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 66526963769369) (lf 3440993)) (node (node (lf 1695903) (lf 864785690750566444) (lf 1695903) (lf 1695903)) (node (lf 368669) (lf 972886377069330440) (lf 368669) (lf 368669)) (lf 123709823844512) (lf 125353654517800)) (node (node (lf 1269787) (lf 1080987063388209204) (lf 1269787) (lf 1269787)) (node (lf 5973270537) (lf 720657309608706068) (lf 5973270537) (lf 5973270537)) (lf 15906676909) (lf 1080990363735162982)) (node (node (lf 11208532131) (lf 8855464092651374805076) (lf 11208532131) (lf 11208532131)) (node (lf 6107619411) (lf 8191102056431446442020) (lf 6107619411) (lf 6107619411)) (lf 3318163) (lf 119853881704472))) (node (node (node (lf 11074183301) (lf 125351036928040) (lf 11074183301) (lf 11074183301)) (node (lf 131954281685164) (lf 891800691847462920) (lf 131954281685164) (lf 131954281685164)) (lf 122610379350227) (lf 3449251)) (node (node (lf 1812127763) (lf 9150539918246993887276) (lf 1812127763) (lf 1812127763)) (node (lf 106115624206496) (lf 5903633720499123699724) (lf 106115624206496) (lf 106115624206496)) (lf 1099008066820260004) (lf 116557561364532)) (node (node (lf 88521223397517) (lf 9150566945342316298294) (lf 88521223397517) (lf 88521223397517)) (node (lf 99740291179273090748661770) (lf 891794095449096212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811059) (lf 116553870016536)) (node (node (lf 125905692565637) (lf 8855464099248444571744) (lf 125905692565637) (lf 125905692565637)) (node (lf 1531272257522401300) (lf 891813892429758502) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227925) (lf 1116978477548240924))) (node (node (node (lf 221195) (lf 1026937269984591912) (lf 221195) (lf 221195)) (node (lf 105015777091751) (lf 855775192826560520) (lf 105015777091751) (lf 105015777091751)) (lf 14832803997) (lf 112159246352408)) (node (node (lf 83418980732527781374738436) (lf 119852807700532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6778691653) (lf 7969714092754625363980) (lf 6778691653) (lf 6778691653)) (lf 1108016365720846502) (lf 126453166161978)) (node (node (lf 10805829783) (lf 981902372551442490) (lf 10805829783) (lf 10805829783)) (node (lf 1495237412451287052) (lf 891795194960723990) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007253) (lf 126450682724376)) (node (node (lf 26940786663461) (lf 134702523777060) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311441748167) (lf 7305766433879904206896) (lf 119311441748167) (lf 119311441748167)) (lf 3195179) (lf 981870486714007580))) (node (node (node (lf 112710479093893) (lf 1080990361923141672) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886417590) (lf 96762392346632) (lf 12886417590) (lf 12886417590)) (lf 14967070879) (lf 954848891969896476)) (node (node (lf 118209782210711) (lf 1026932871938015284) (lf 118209782210711) (lf 118209782210711)) (node (lf 6912925767) (lf 828744804740546580) (lf 6912925767) (lf 6912925767)) (lf 7584129065) (lf 1026938371845161046)) (node (node (lf 87046201075363972919787536) (lf 8412679180088710447180) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13893198023) (lf 7305649331493499338784) (lf 13893198023) (lf 13893198023)) (lf 206716307161176) (lf 1035940071326973976)) (node (node (lf 11544125578) (lf 675621309442588680) (lf 11544125578) (lf 11544125578)) (node (lf 66526426882133) (lf 972885277557784644) (lf 66526426882133) (lf 66526426882133)) (lf 3457357) (lf 94561490010152))))) (node (node (node (node (node (lf 286725) (lf 981879282806915112) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 792714901499052040) (lf 26941055131661) (lf 26941055131661)) (lf 8120901719) (lf 3490133)) (node (node (lf 7527046280383705464964) (lf 94561892728876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228341787) (lf 118759604551688) (lf 4228341787) (lf 4228341787)) (lf 53332689952801) (lf 1116978478823964700)) (node (node (lf 7896026205551422750854) (lf 1026937269984591924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1035941177349128326) (lf 7305604288900155785236) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121098281) (lf 1117010364392734806)) (node (node (lf 123705863938193) (lf 9150611993433217990732) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040845519) (lf 882793493264105504) (lf 16040845519) (lf 16040845519)) (lf 136905573990584) (lf 1026937269984591896))) (node (node (node (lf 1335443) (lf 131948911951912) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 720660604922314760) (lf 4228243499) (lf 4228243499)) (lf 136904298930389) (lf 3457381)) (node (node (lf 2214731785) (lf 1026915279751823404) (lf 2214731785) (lf 2214731785)) (node (lf 12953575607) (lf 118753162035208) (lf 12953575607) (lf 12953575607)) (lf 15369789635) (lf 136348770959400)) (node (node (lf 711654513434574986) (lf 131948912394292) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 729157) (lf 7231862348601457147924) (lf 729157) (lf 729157)) (lf 16175194343) (lf 1117024658312331376)) (node (node (lf 12013854883) (lf 8855419057754612645974) (lf 12013854883) (lf 12013854883)) (node (lf 14698602707) (lf 7010555471708161441828) (lf 14698602707) (lf 14698602707)) (lf 3293449) (lf 126450951569432))) (node (node (node (lf 73735) (lf 1026926274868150312) (lf 73735) (lf 73735)) (node (lf 3959873587) (lf 792723697592205320) (lf 3959873587) (lf 3959873587)) (lf 999920078253801626) (lf 3383707)) (node (node (lf 10403111059) (lf 8855419034664868462636) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 6051225687487578062860) (lf 14161584323) (lf 14161584323)) (lf 7449927751) (lf 126453166161972)) (node (node (lf 990879889489084556) (lf 954868679756480570) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8043708269824413548682) (lf 7305631311597431685142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007251) (lf 94561490010136)) (node (node (lf 125355869642884) (lf 9150666049822886068324) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307415701) (lf 7453376409769309945894) (lf 119311307415701) (lf 119311307415701)) (lf 3522841) (lf 8855211860285916020764))) (node (node (node (lf 1400971) (lf 1026940568519524392) (lf 1400971) (lf 1400971)) (node (lf 105015642841255) (lf 972868784883023880) (lf 105015642841255) (lf 105015642841255)) (lf 53332690001999) (lf 125353386082328)) (node (node (lf 116558702747794) (lf 136347495383092) (lf 116558702747794) (lf 116558702747794)) (node (lf 125908377247941) (lf 7305676342096147333132) (lf 125908377247941) (lf 125908377247941)) (lf 8121016421) (lf 1026926277485690944)) (node (node (lf 14966579355) (lf 1035951066443415610) (lf 14966579355) (lf 14966579355)) (node (lf 1062970472097464516) (lf 7453205266386399789082) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2040055) (lf 105557411708952)) (node (node (lf 2751782921) (lf 134703462613062) (lf 2751782921) (lf 2751782921)) (node (lf 119311441649815) (lf 108863999836230) (lf 119311441649815) (lf 119311441649815)) (lf 3522869) (lf 9150503880653881835548)))) (node (node (node (node (lf 548899) (lf 1080958476085461032) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 909808493555515400) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769429) (lf 3391835)) (node (node (lf 1187975) (lf 981879282806980652) (lf 1187975) (lf 1187975)) (node (lf 483373) (lf 891820483057057800) (lf 483373) (lf 483373)) (lf 123710025212065) (lf 100064618266664)) (node (node (lf 18143619768329) (lf 1117009263874179124) (lf 18143619768329) (lf 18143619768329)) (node (lf 5436399685) (lf 6125039689778361270292) (lf 5436399685) (lf 5436399685)) (lf 61030076604459) (lf 1035951068658057312)) (node (node (lf 1008894837821505680) (lf 9150548947436481200212) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7583965261) (lf 6272640672762163413028) (lf 7583965261) (lf 7583965261)) (lf 16376496348) (lf 1117009263874179096))) (node (node (node (lf 1089541) (lf 1026920777309929512) (lf 1089541) (lf 1089541)) (node (lf 62125695672361) (lf 891797393312530440) (lf 62125695672361) (lf 62125695672361)) (lf 136354006221012) (lf 3457387)) (node (node (lf 5436219409) (lf 9150449846254446313516) (lf 5436219409) (lf 5436219409)) (node (lf 1581121) (lf 6493920523659648335884) (lf 1581121) (lf 1581121)) (lf 1035953273856082082) (lf 1026915282369413164)) (node (node (lf 981871590588432522) (lf 1080963973643714614) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5973352457) (lf 747678907372978196) (lf 5973352457) (lf 5973352457)) (lf 1974385) (lf 85769020735512)) (node (node (lf 8338730055520019054755) (lf 8855464093750886432854) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698569875) (lf 7453367401470543560740) (lf 14698569875) (lf 14698569875)) (lf 3162383) (lf 85765396955164))) (node (node (node (lf 1237127) (lf 981896874993221672) (lf 1237127) (lf 1237127)) (node (lf 1387137825643986964) (lf 891802890870751240) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14832853205) (lf 85771235328024)) (node (node (lf 14161240211) (lf 9150611975841031946284) (lf 14161240211) (lf 14161240211)) (node (lf 15235342531) (lf 7453178237092054122508) (lf 15235342531) (lf 15235342531)) (lf 131407143526567) (lf 100064886734902)) (node (node (lf 6375612447) (lf 105560230330426) (lf 6375612447) (lf 6375612447)) (node (lf 981897982089117834) (lf 7231862349700968775702) (lf 981897982089117834) (lf 981897982089117834)) (lf 2023603) (lf 1026915279751708696)) (node (node (lf 88859811084653856798556166) (lf 134703328296968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9003002017000365523092) (lf 7305703380186586021930) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211553) (lf 981870486713958428))) (node (node (node (lf 81000833945388945089052676) (lf 1026943867054456872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010591510958326464662) (lf 101166478606344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101321435) (lf 136348502523928)) (node (node (lf 47830836387863) (lf 1008911876090232884) (lf 47830836387863) (lf 47830836387863)) (node (lf 1026937276964839618) (lf 909828289194442764) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 925799) (lf 1117004867103031372)) (node (node (lf 1318945) (lf 1080990361923141690) (lf 1318945) (lf 1318945)) (node (lf 8707854107422429315212) (lf 7305658335394219212826) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023655) (lf 131948912001048)) (node (node (lf 3288670217) (lf 720652908340805640) (lf 3288670217) (lf 3288670217)) (node (lf 8191327264458147414166) (lf 111063023091786) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567) (lf 954848890023739420)))) (node (node (node (node (lf 1335429) (lf 105557411659816) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 738672804676943880) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426865689) (lf 3318163)) (node (node (lf 1695883) (lf 1080958476085526572) (lf 1695883) (lf 1695883)) (node (lf 532509) (lf 999906875724562440) (lf 532509) (lf 532509)) (lf 1013431976714764448) (lf 116557292929064)) (node (node (lf 48930482233353) (lf 1080983764853276724) (lf 48930482233353) (lf 48930482233353)) (node (lf 663623) (lf 7231844334202947633172) (lf 663623) (lf 663623)) (lf 16175177933) (lf 1117018061242564708)) (node (node (lf 1008911880453062800) (lf 9150566961834990714964) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1728595) (lf 7305658340891777351716) (lf 1728595) (lf 1728595)) (lf 16510730430) (lf 1117010363385823256))) (node (node (node (lf 10000375941) (lf 116553870164008) (lf 10000375941) (lf 10000375941)) (node (lf 132503030833297) (lf 747685501624123400) (lf 132503030833297) (lf 132503030833297)) (lf 52232909840411) (lf 3506547)) (node (node (lf 96767761850508) (lf 9150503889449974857772) (lf 96767761850508) (lf 96767761850508)) (node (lf 106115288670369) (lf 7453151215494289850380) (lf 106115288670369) (lf 106115288670369)) (lf 125909316706469) (lf 9328607284)) (node (node (lf 15944730714125) (lf 9150548930943806783542) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979623499) (lf 855765298430066708) (lf 58829979623499) (lf 58829979623499)) (lf 16175186096) (lf 3489988632)) (node (node (lf 55528894308389) (lf 1035947768177016922) (lf 55528894308389) (lf 55528894308389)) (node (lf 1531272257522516036) (lf 8781415882289246978086) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293455) (lf 1008892084880736284))) (node (node (node (lf 79790579942186610048679940) (lf 963886874261880872) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015777091763) (lf 765703198936973320) (lf 105015777091763) (lf 105015777091763)) (lf 15101305037) (lf 9060122648)) (node (node (lf 46731190542357) (lf 105557411708980) (lf 46731190542357) (lf 46731190542357)) (node (lf 1613893) (lf 7010483400919983849484) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 1116992772475125814)) (node (node (lf 4228112407) (lf 1080976068271767610) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 972878684648833046) (lf 42336231399437) (lf 42336231399437)) (lf 1108019663920054450) (lf 105557411659800)) (node (node (lf 126455045701766) (lf 134702523662358) (lf 126455045701766) (lf 126455045701766)) (node (lf 52232641372183) (lf 7969885246033140170794) (lf 52232641372183) (lf 52232641372183)) (lf 3227943) (lf 1080949679992504348))) (node (node (node (lf 112710479126669) (lf 1080989262411497512) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651826838) (lf 101166881308680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321375) (lf 85771235524636)) (node (node (lf 84023517546408279781031942) (lf 1116998268757737524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8412670172895966150788) (lf 8191246158425383026700) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 843817) (lf 1117009264881107028)) (node (node (lf 53330676293657) (lf 9150593972437638709312) (lf 53330676293657) (lf 53330676293657)) (node (lf 6375989323) (lf 6125057710773940551712) (lf 6375989323) (lf 6375989323)) (lf 16577781943) (lf 963882476215304216)) (node (node (lf 90068884532267570048622602) (lf 792710503452475400) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9076798001593970114710) (lf 891820483728162884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195211) (lf 9150593952646429409308)))) (node (node (node (node (lf 1597575) (lf 123151745187880) (lf 1597575) (lf 1597575)) (node (lf 1062946280693858444) (lf 882787994900283400) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8120901657) (lf 3490145)) (node (node (lf 927828394321723526) (lf 918828887084318764) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1564735) (lf 999907975236206600) (lf 1564735) (lf 1564735)) (lf 1859683) (lf 126452897726504)) (node (node (lf 50031738724379) (lf 1080989262411497524) (lf 50031738724379) (lf 50031738724379)) (node (lf 581641) (lf 7969714097152671875092) (lf 581641) (lf 581641)) (lf 15906480301) (lf 1117019160485757030)) (node (node (lf 11476967587) (lf 9150611997831264501844) (lf 11476967587) (lf 11476967587)) (node (lf 14430150867) (lf 8781397866791225835556) (lf 14430150867) (lf 14430150867)) (lf 3178761) (lf 1080983764853276696))) (node (node (node (lf 13221666949) (lf 126450682773544) (lf 13221666949) (lf 13221666949)) (node (lf 131953275011216) (lf 909815090625380360) (lf 131953275011216) (lf 131953275011216)) (lf 122610245066955) (lf 3506553)) (node (node (lf 10134659219) (lf 8043744281021662281772) (lf 10134659219) (lf 10134659219)) (node (lf 106115221553312) (lf 6051207673089068548108) (lf 106115221553312) (lf 106115221553312)) (lf 1099004218327990436) (lf 119856096297012)) (node (node (lf 121506840682637) (lf 9150593966940080570422) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233317385855918090) (lf 7969885233938512265236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 679987) (lf 119852807553048)) (node (node (lf 94569074278532) (lf 9150621011627589025888) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311307530437) (lf 101166210482214) (lf 119311307530437) (lf 119311307530437)) (lf 3162391) (lf 774704901304713244))) (node (node (node (lf 352267) (lf 1035944469373550632) (lf 352267) (lf 352267)) (node (lf 105015777091735) (lf 882796790993436680) (lf 105015777091735) (lf 105015777091735)) (lf 14832738461) (lf 116557292929048)) (node (node (lf 117108525670547) (lf 123151745237044) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042086981) (lf 8191075021639542636556) (lf 55531042086981) (lf 55531042086981)) (lf 1071983720075411622) (lf 131950724382778)) (node (node (lf 12819112095) (lf 1026940568519524410) (lf 12819112095) (lf 12819112095)) (node (lf 1495239061920055308) (lf 8191246163922941165590) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2023543) (lf 7113965592)) (node (node (lf 22542605918217) (lf 134704671424600) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311441748119) (lf 891809488611885104) (lf 119311441748119) (lf 119311441748119)) (lf 3309867) (lf 85769020981276))) (node (node (node (lf 112711552835717) (lf 1117019159478976552) (lf 112711552835717) (lf 112711552835717)) (node (lf 136352328261814) (lf 107764488110088) (lf 136352328261814) (lf 136352328261814)) (lf 14967038159) (lf 954848892238331932)) (node (node (lf 819742003734659206) (lf 1080976068271767604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 98531217821735768159698950) (lf 7010438369321756573716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 991333) (lf 1026938372113596502)) (node (node (lf 106113677910173) (lf 8486466156383682871372) (lf 106113677910173) (lf 106113677910173)) (node (lf 14966972619) (lf 7305658338692754096160) (lf 14966972619) (lf 14966972619)) (lf 136905775325369) (lf 1117004865827602456)) (node (node (lf 94569476931722) (lf 693635708220506120) (lf 94569476931722) (lf 94569476931722)) (node (lf 48934106603545) (lf 999906875724660804) (lf 48934106603545) (lf 48934106603545)) (lf 3375445) (lf 819749693805658152))))) (node (node (node (node (node (lf 548869) (lf 1008900880973791272) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 101165002031112) (lf 24741897609229) (lf 24741897609229)) (lf 5973401625) (lf 3539285)) (node (node (lf 7527046286980775231620) (lf 864785690750517292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638576050203) (lf 130854232637448) (lf 34638576050203) (lf 34638576050203)) (lf 1585320401457315920) (lf 94567328481320)) (node (node (lf 18143619768341) (lf 1035944469373550644) (lf 18143619768341) (lf 18143619768341)) (node (lf 1035945575395639430) (lf 7453178241490100633620) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 925737) (lf 1117010364661170262)) (node (node (lf 123708011454621) (lf 9150666036628746534988) (lf 123708011454621) (lf 123708011454621)) (node (lf 6510223439) (lf 7453376406470775062560) (lf 6510223439) (lf 6510223439)) (lf 2007277) (lf 1035944469373550616))) (node (node (node (lf 1597587) (lf 136347495333928) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 747682203089190920) (lf 7449468971) (lf 7449468971)) (lf 1117015867454570708) (lf 3506533)) (node (node (lf 3288473609) (lf 1080958476085575724) (lf 3288473609) (lf 3288473609)) (node (lf 12953575583) (lf 122052099571720) (lf 12953575583) (lf 12953575583)) (lf 15369789603) (lf 94567328546860)) (node (node (lf 8043492070650799079562) (lf 1117024657037197364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5973254153) (lf 738671708118220820) (lf 5973254153) (lf 5973254153)) (lf 16175194319) (lf 85764591550488)) (node (node (lf 15235080355) (lf 9150566962934502342742) (lf 15235080355) (lf 15235080355)) (node (lf 14430134467) (lf 7305703376888051138596) (lf 14430134467) (lf 14430134467)) (lf 3178765) (lf 136347495776280))) (node (node (node (lf 188423) (lf 1080969471201902632) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 101166075904008) (lf 12282388643) (lf 12282388643)) (lf 990912328639266970) (lf 9060024331)) (node (node (lf 12013723795) (lf 8412724198492798189612) (lf 12013723795) (lf 12013723795)) (node (lf 15235326147) (lf 6272586616372495335436) (lf 15235326147) (lf 15235326147)) (lf 7449927719) (lf 9329000500)) (node (node (lf 990878240020267148) (lf 981890277923356730) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 927853687049044106) (lf 720658409120333846) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007219) (lf 94561892663320)) (node (node (lf 56628540153895) (lf 9150666050922397696102) (lf 56628540153895) (lf 56628540153895)) (node (lf 9003002018649834406084) (lf 891803991053746214) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195163) (lf 9150359765465805717532))) (node (node (node (lf 1663115) (lf 1035947767908483112) (lf 1663115) (lf 1663115)) (node (lf 105015642841239) (lf 999890383049900040) (lf 105015642841239) (lf 105015642841239)) (lf 12913148743045081579550) (lf 126452897726488)) (node (node (lf 116558232961156) (lf 918839882200645684) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111747289221) (lf 7453250294686092181516) (lf 117111747289221) (lf 117111747289221)) (lf 843877) (lf 1035933476472012864)) (node (node (lf 12819095703) (lf 1080987063388209210) (lf 12819095703) (lf 12819095703)) (node (lf 990904631520952460) (lf 7969714100451206758426) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712130791) (lf 123151745237016)) (node (node (lf 26940786647049) (lf 134704670638160) (lf 26940786647049) (lf 26940786647049)) (node (lf 135804250415255) (lf 972886383511928902) (lf 135804250415255) (lf 135804250415255)) (lf 3359031) (lf 8043735265026314502172)))) (node (node (node (node (lf 1106053) (lf 1116987273641295912) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 81369229328392) (lf 97318390243469) (lf 97318390243469)) (lf 53332287332377) (lf 3440987)) (node (node (lf 1302673) (lf 1008900880973856812) (lf 1302673) (lf 1302673)) (node (lf 483357) (lf 909834881834975240) (lf 483357) (lf 483357)) (lf 123710025179297) (lf 9328607272)) (node (node (lf 48929945346057) (lf 981902372551442484) (lf 48929945346057) (lf 48929945346057)) (node (lf 581701) (lf 6272613642368306118676) (lf 581701) (lf 581701)) (lf 1630363545429098570) (lf 1117015861950873696)) (node (node (lf 1008911880453079196) (lf 8412697198885266473044) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 62128917192781) (lf 6494001601647080685604) (lf 62128917192781) (lf 62128917192781)) (lf 16577847519) (lf 981902372551442456))) (node (node (node (lf 1409359877) (lf 1035927976698888232) (lf 1409359877) (lf 1409359877)) (node (lf 91882494582086001678942224) (lf 909811792090447880) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 136354476007638) (lf 3285391)) (node (node (lf 10805715085) (lf 8043699245025388494892) (lf 10805715085) (lf 10805715085)) (node (lf 106115691389105) (lf 828743704692031500) (lf 106115691389105) (lf 106115691389105)) (lf 1876069) (lf 1080958477897957420)) (node (node (lf 1286173) (lf 1116992771199549494) (lf 1286173) (lf 1286173)) (node (lf 663561) (lf 6494019607249497178132) (lf 663561) (lf 663561)) (lf 132507192107185) (lf 1080949679992307736)) (node (node (lf 1351717) (lf 1035945569153761366) (lf 1351717) (lf 1351717)) (node (lf 8043744303020015894674) (lf 882795692287361060) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211535) (lf 85765799608348))) (node (node (node (lf 1368199) (lf 1026932871938015272) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 90165322481672) (lf 1499191) (lf 1499191)) (lf 14832853197) (lf 9060024344)) (node (node (lf 7748434236364146507923) (lf 981884780365135924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161633475) (lf 7969687071156861091852) (lf 14161633475) (lf 14161633475)) (lf 127008828350631) (lf 864791193073483830)) (node (node (lf 2080595991) (lf 1080969471201902650) (lf 2080595991) (lf 2080595991)) (node (lf 1679437) (lf 7305649325995941199894) (lf 1679437) (lf 1679437)) (lf 1859795) (lf 1080958476085461016)) (node (node (lf 88859811120685952352403462) (lf 134703462531080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1761367) (lf 7453277332776530870314) (lf 1761367) (lf 1761367)) (lf 3244321) (lf 1026906483658752028))) (node (node (node (lf 81000834017446539126980612) (lf 1035951066443415592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 891806189405683720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123710025195679) (lf 85771235426332)) (node (node (lf 47832447000599) (lf 1026926274868150324) (lf 47832447000599) (lf 47832447000599)) (node (lf 954875284410613892) (lf 101164465651724) (lf 954875284410613892) (lf 954875284410613892)) (lf 7584145449) (lf 963886877550231636)) (node (node (lf 35736342732825) (lf 1117019159478976570) (lf 35736342732825) (lf 35736342732825)) (node (lf 1062970472097415308) (lf 101165405175834) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2023639) (lf 136347495383064)) (node (node (lf 58827831877675) (lf 738667307118723080) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798002144061571222) (lf 118759604551760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260743) (lf 8855392004271011168284)))) (node (node (node (node (lf 1597573) (lf 112155286732840) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907620) (lf 747680004065902600) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 8120967257) (lf 3375457)) (node (node (lf 1302663) (lf 1116987273641361452) (lf 1302663) (lf 1302663)) (node (lf 434221) (lf 909835981346619400) (lf 434221) (lf 434221)) (lf 123709958095008) (lf 117656804573224)) (node (node (lf 10330573011789929414664) (lf 1117012562409111604) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5436399625) (lf 7305631310497920057364) (lf 5436399625) (lf 5436399625)) (lf 16175177901) (lf 126453166194790)) (node (node (lf 2885984291) (lf 8855446078252865290324) (lf 2885984291) (lf 2885984291)) (node (lf 5839167571) (lf 7453232293481722200100) (lf 5839167571) (lf 5839167571)) (lf 16510599358) (lf 1026940568519524376))) (node (node (node (lf 11074117765) (lf 119852807700520) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607889) (lf 101165807435784) (lf 132504104607889) (lf 132504104607889)) (lf 1558297154224275530) (lf 3252619)) (node (node (lf 1204243) (lf 8412670155297269645356) (lf 1204243) (lf 1204243)) (node (lf 106115624272048) (lf 666609716033650700) (lf 106115624272048) (lf 106115624272048)) (lf 130307497435301) (lf 112159514787892)) (node (node (lf 18143888187405) (lf 8412697182392592056374) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979639883) (lf 882786896194338836) (lf 58829979639883) (lf 58829979639883)) (lf 16175169712) (lf 3892641816)) (node (node (lf 55528894341157) (lf 8855473103149164445786) (lf 55528894341157) (lf 55528894341157)) (node (lf 1531272257522515988) (lf 828759099599880230) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178773) (lf 1026906483658653724))) (node (node (node (lf 1138699) (lf 981901273039798312) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 792724797103849480) (lf 101717107957927) (lf 101717107957927)) (lf 15101304989) (lf 9328558104)) (node (node (lf 46732801155093) (lf 112155286782004) (lf 46732801155093) (lf 46732801155093)) (node (lf 5704884293) (lf 7305631306099873546252) (lf 5704884293) (lf 5704884293)) (lf 135805189808295) (lf 105562444922938)) (node (node (lf 6375596055) (lf 1008922871206674490) (lf 6375596055) (lf 6375596055)) (node (lf 44535388872717) (lf 882787995705966614) (lf 44535388872717) (lf 44535388872717)) (lf 2040053) (lf 119852807651352)) (node (node (lf 1035927981061849222) (lf 1103472079396962336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215151126) (lf 8781541985277836836906) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309863) (lf 1116978477548339228))) (node (node (node (lf 112711552868493) (lf 1117018059967332392) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653868811560468630) (lf 891809487940616200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14967070935) (lf 85771235573788)) (node (node (lf 100615985488019) (lf 954875276826345524) (lf 100615985488019) (lf 100615985488019)) (node (lf 1026937276964839556) (lf 6051207677487115059220) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8121098341) (lf 1117009265149542484)) (node (node (lf 87045020344130017658339344) (lf 8043735291414593568844) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7449731147) (lf 828752502127362080) (lf 7449731147) (lf 7449731147)) (lf 16577650871) (lf 981896874993221656)) (node (node (lf 90068884532267569981440010) (lf 891789696731021320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1777753) (lf 7969885260326791331908) (lf 1777753) (lf 1777753)) (lf 3293515) (lf 1116978477548781596)))) (node (node (node (node (lf 1204363) (lf 125351036878888) (lf 1204363) (lf 1204363)) (node (lf 3288719399) (lf 891795194289242120) (lf 3288719399) (lf 3288719399)) (lf 123709622509781) (lf 3514795)) (node (node (lf 1140957193) (lf 954857684640153644) (lf 1140957193) (lf 1140957193)) (node (lf 35738356211759) (lf 1071965570347876360) (lf 35738356211759) (lf 35738356211759)) (lf 7181475939) (lf 126453166161960)) (node (node (lf 50031738740763) (lf 1117018059967332404) (lf 50031738740763) (lf 50031738740763)) (node (lf 5973352517) (lf 6125057704176870785044) (lf 5973352517) (lf 5973352517)) (lf 1080994217999302828) (lf 1117019160754192486)) (node (node (lf 12013838499) (lf 8855473099850629562452) (lf 12013838499) (lf 12013838499)) (node (lf 14698586323) (lf 7010528450110397169700) (lf 14698586323) (lf 14698586323)) (lf 3211529) (lf 1117012562409111576))) (node (node (node (lf 13221798021) (lf 131948912001064) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475564863632) (lf 87966299193352) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 122610245066907) (lf 3187075)) (node (node (lf 10403094675) (lf 8412679162496524402732) (lf 10403094675) (lf 10403094675)) (node (lf 5033746499) (lf 6272568601973985820684) (lf 5033746499) (lf 5033746499)) (lf 9003074083391570215076) (lf 123154631229492)) (node (node (lf 121506572181645) (lf 8486529194683838267446) (lf 121506572181645) (lf 121506572181645)) (node (lf 113813212455107) (lf 909808493958610964) (lf 113813212455107) (lf 113813212455107)) (lf 1666396739890462770) (lf 123151745089560)) (node (node (lf 125355869642914) (lf 9150666047623862812768) (lf 125355869642914) (lf 125355869642914)) (node (lf 117112149942421) (lf 972878685722574886) (lf 117112149942421) (lf 117112149942421)) (lf 3227927) (lf 774704901707366428))) (node (node (node (lf 614411) (lf 1008923970718318632) (lf 614411) (lf 614411)) (node (lf 101717107859607) (lf 891803990382395400) (lf 101717107859607) (lf 101717107859607)) (lf 8265136760400524181660) (lf 116557561364504)) (node (node (lf 117108525670533) (lf 125351036928052) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289283) (lf 6125057699778824273932) (lf 117111747289283) (lf 117111747289283)) (lf 1108012517094375590) (lf 136348770959418)) (node (node (lf 14966595743) (lf 1080983764853276730) (lf 14966595743) (lf 14966595743)) (node (lf 130305886871749) (lf 6272613645666841002010) (lf 130305886871749) (lf 130305886871749)) (lf 8121147495) (lf 131948911951896)) (node (node (lf 2751782949) (lf 1103490773510832196) (lf 2751782949) (lf 2751782949)) (node (lf 122610110881991) (lf 891820490707484740) (lf 122610110881991) (lf 122610110881991)) (lf 3309873) (lf 1080949679992553500))) (node (node (node (lf 112711552966797) (lf 131948912394280) (lf 112711552966797) (lf 112711552966797)) (node (lf 136352328261814) (lf 108863999754248) (lf 136352328261814) (lf 136352328261814)) (lf 14967038111) (lf 1008892087766876188)) (node (node (lf 963857191810515078) (lf 1117004865827602484) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 127008023044291) (lf 675621313334919188) (lf 127008023044291) (lf 127008023044291)) (lf 8120999977) (lf 1035945571099918422)) (node (node (lf 123705863954589) (lf 8412697194487219961932) (lf 123705863954589) (lf 123705863954589)) (node (lf 16040714443) (lf 747685504442744864) (lf 16040714443) (lf 16040714443)) (lf 136905708437720) (lf 963886874261880856)) (node (node (lf 11476942986) (lf 720657306387382280) (lf 11476942986) (lf 11476942986)) (node (lf 6510288983) (lf 8781560015069509140550) (lf 6510288983) (lf 6510288983)) (lf 3391829) (lf 94561892663336))))) (node (node (node (node (node (lf 548871) (lf 1026915279751708712) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 882786895388639240) (lf 26941055082509) (lf 26941055082509)) (lf 66526426882073) (lf 3359063)) (node (node (lf 81605370723245044590002182) (lf 918828887084269612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 532539) (lf 891817184522125320) (lf 532539) (lf 532539)) (lf 1585320401054597152) (lf 9060122664)) (node (node (lf 13745439023113) (lf 116555346772020) (lf 13745439023113) (lf 13745439023113)) (node (lf 1035945575865442438) (lf 693635711844433940) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 991273) (lf 1117012563684425818)) (node (node (lf 123708011454609) (lf 8265105231896812109908) (lf 123708011454609) (lf 123708011454609)) (node (lf 7583965263) (lf 891800692518862880) (lf 7583965263) (lf 7583965263)) (lf 2007261) (lf 116555346771992))) (node (node (node (lf 1597603) (lf 100059450884136) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 765696601867108360) (lf 4228243495) (lf 4228243495)) (lf 123159866687700) (lf 3309929)) (node (node (lf 3288604689) (lf 1116987273641410604) (lf 3288604689) (lf 3288604689)) (node (lf 12819292319) (lf 6051198665889813790732) (lf 12819292319) (lf 12819292319)) (lf 15504007363) (lf 94567328596012)) (node (node (lf 981871590655615114) (lf 981884780365168694) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 565257) (lf 6494001592850987663380) (lf 565257) (lf 565257)) (lf 16040911055) (lf 1026906483658555416)) (node (node (lf 12013887651) (lf 8855446079352376918102) (lf 12013887651) (lf 12013887651)) (node (lf 14430134419) (lf 101166076264484) (lf 14430134419) (lf 14430134419)) (lf 3195149) (lf 1117024657037197336))) (node (node (node (lf 319495) (lf 1116998268757737512) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 855774093314916360) (lf 12282388627) (lf 12282388627)) (lf 999919527894007962) (lf 123154362793995)) (node (node (lf 14161207443) (lf 9150593961442522431532) (lf 14161207443) (lf 14161207443)) (node (lf 13624729795) (lf 828747003226963980) (lf 13624729795) (lf 13624729795)) (lf 6912794663) (lf 131950724382772)) (node (node (lf 990879889489035404) (lf 1008911876090232890) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 981897982156300426) (lf 6272631657866327261206) (lf 981897982156300426) (lf 981897982156300426)) (lf 2023651) (lf 954857684640038936)) (node (node (lf 56628540203047) (lf 134701180551176) (lf 56628540203047) (lf 56628540203047)) (node (lf 9003002018649834406036) (lf 8781541983078813581350) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277083) (lf 85765799706652))) (node (node (node (lf 1155085) (lf 1080983764853276712) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 1071947978161569800) (lf 135802505322663) (lf 135802505322663)) (lf 123710025195735) (lf 126453166161944)) (node (node (lf 954848892909928580) (lf 954868679756480564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840311429) (lf 7305703363693911605260) (lf 125907840311429) (lf 125907840311429)) (lf 6913040425) (lf 1035933476740448320)) (node (node (lf 14966579351) (lf 1117015860944044090) (lf 14966579351) (lf 14966579351)) (node (lf 1062962225558880396) (lf 6272631660065350516762) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16712130775) (lf 125351036928024)) (node (node (lf 3288670245) (lf 666609712007053320) (lf 3288670245) (lf 3288670245)) (node (lf 122609976631447) (lf 999907981276201030) (lf 122609976631447) (lf 122609976631447)) (lf 3211583) (lf 8412670146501176623132)))) (node (node (node (node (lf 1138821) (lf 100059182432296) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 972858889278226440) (lf 130304007577741) (lf 130304007577741)) (lf 8120901717) (lf 3473755)) (node (node (lf 1695889) (lf 1026915279751774252) (lf 1695889) (lf 1695889)) (node (lf 532533) (lf 107757508788232) (lf 532533) (lf 532533)) (lf 123709890961569) (lf 105562176487464)) (node (node (lf 18143619751945) (lf 1117010363385823284) (lf 18143619751945) (lf 18143619751945)) (node (lf 4765294601) (lf 828750302298767380) (lf 4765294601) (lf 4765294601)) (lf 1630361895557480490) (lf 1035953267949748324)) (node (node (lf 8265006124671624773776) (lf 8486484175180238897236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7584096337) (lf 828753601907441700) (lf 7584096337) (lf 7584096337)) (lf 16040845503) (lf 1008923970718318616))) (node (node (node (lf 2483101701) (lf 105557411708968) (lf 2483101701) (lf 2483101701)) (node (lf 106114751766673) (lf 84667764260872) (lf 106114751766673) (lf 106114751766673)) (lf 136354476007636) (lf 3482023)) (node (node (lf 11879456909) (lf 8412634126500250615852) (lf 11879456909) (lf 11879456909)) (node (lf 106115691389089) (lf 7010429357724455305228) (lf 106115691389089) (lf 106115691389089)) (lf 1603336999258325028) (lf 1116987274916986924)) (node (node (lf 18143888236565) (lf 8412634131997808754742) (lf 18143888236565) (lf 18143888236565)) (node (lf 729097) (lf 101165002522644) (lf 729097) (lf 729097)) (lf 16175186156) (lf 1116978477548142616)) (node (node (lf 29140078370853) (lf 8412724223781565628506) (lf 29140078370853) (lf 29140078370853)) (node (lf 1744981) (lf 891802891542118436) (lf 1744981) (lf 1744981)) (lf 3244303) (lf 864776894657396764))) (node (node (node (lf 1630343) (lf 1035940071326973992) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 999889283538255880) (lf 34638307581975) (lf 34638307581975)) (lf 14832853149) (lf 94567060045848)) (node (node (lf 1220629) (lf 1026920777309929524) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 6272613637970259607564) (lf 15235375299) (lf 15235375299)) (lf 135805726941383) (lf 1008906381149601846)) (node (node (lf 4228112411) (lf 1116998268757737530) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921925) (lf 6494019608349008805910) (lf 44535388921925) (lf 44535388921925)) (lf 1859763) (lf 1116987273641295896)) (node (node (lf 127005875298467) (lf 16442327048) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232775720983) (lf 792726998274670634) (lf 52232775720983) (lf 52232775720983)) (lf 3277089) (lf 1035913683047710748))) (node (node (node (lf 86321394720901) (lf 1117015860944044072) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651925142) (lf 909820588183601160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321431) (lf 774704907143184412)) (node (node (lf 84022336846697872777953286) (lf 105560230330420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1026932878448541828) (lf 7305766414088694906892) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 991335) (lf 1008922873824018516)) (node (node (lf 53328528777241) (lf 136347495776314) (lf 53328528777241) (lf 53328528777241)) (node (lf 6376005711) (lf 882790194729222170) (lf 6376005711) (lf 6376005711)) (lf 2023607) (lf 1116998268757737496)) (node (node (lf 90067113590792198824411146) (lf 747674506507681800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9076770979996205891734) (lf 891817185193279550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424585) (lf 9150539909450900865052)))) (node (node (node (node (lf 1204359) (lf 116553870114856) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907596) (lf 765694402843820040) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6510288921) (lf 3408225)) (node (node (lf 1695879) (lf 8412535047308448284716) (lf 1695879) (lf 1695879)) (node (lf 434205) (lf 108857020432392) (lf 434205) (lf 434205)) (lf 123709958062240) (lf 123154362794024)) (node (node (lf 10330573015638421438472) (lf 1026943867054456884) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 729159) (lf 7453205263087864905748) (lf 729159) (lf 729159)) (lf 15906676941) (lf 1080990363466727526)) (node (node (lf 2886000675) (lf 9150593983432754987092) (lf 2886000675) (lf 2886000675)) (node (lf 6107603027) (lf 747687703466000420) (lf 6107603027) (lf 6107603027)) (lf 15973728446) (lf 1035947767908483096))) (node (node (node (lf 13221601413) (lf 123151745237032) (lf 13221601413) (lf 13221601413)) (node (lf 105564995944592) (lf 882793492458504200) (lf 105564995944592) (lf 105564995944592)) (lf 1558297154224275482) (lf 3408249)) (node (node (lf 1543675923) (lf 8855392013067104190508) (lf 1543675923) (lf 1543675923)) (node (lf 106115624272032) (lf 7969660049559096819724) (lf 106115624272032) (lf 106115624272032)) (lf 1099008066820260036) (lf 116557292929076)) (node (node (lf 88521223397525) (lf 8855419040162426601526) (lf 88521223397525) (lf 88521223397525)) (node (lf 99739700883462732043010058) (lf 7453376399873705295892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811091) (lf 105557411561496)) (node (node (lf 125905692565667) (lf 9150621008329054142554) (lf 125905692565667) (lf 125905692565667)) (node (lf 1531270608053633044) (lf 7305703377987562766374) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195157) (lf 1035913683047612444))) (node (node (node (lf 106507) (lf 1008922871206674472) (lf 106507) (lf 106507)) (node (lf 101717107957911) (lf 101166210138120) (lf 101717107957911) (lf 101717107957911)) (lf 14832804045) (lf 105562176487448)) (node (node (lf 46732801187861) (lf 116553870164020) (lf 46732801187861) (lf 46732801187861)) (node (lf 6778626117) (lf 7453205258689818394636) (lf 6778626117) (lf 6778626117)) (lf 1108016365720846534) (lf 125353654517818)) (node (node (lf 10805829787) (lf 1080980466318344250) (lf 10805829787) (lf 10805829787)) (node (lf 1495239061920104516) (lf 7453376400973216923670) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2007269) (lf 125351036878872)) (node (node (lf 126456052375686) (lf 134702523744288) (lf 126456052375686) (lf 126456052375686)) (node (lf 122610110882003) (lf 972870983906623530) (lf 122610110882003) (lf 122610110882003)) (lf 3162411) (lf 864776894657544220))) (node (node (node (lf 95118293049477) (lf 126450951569448) (lf 95118293049477) (lf 95118293049477)) (node (lf 136902151184567) (lf 909823886718533640) (lf 136902151184567) (lf 136902151184567)) (lf 14967070927) (lf 864776899690758172)) (node (node (lf 118209782145171) (lf 981896874993221684) (lf 118209782145171) (lf 118209782145171)) (node (lf 1630279) (lf 6272568606372032331796) (lf 1630279) (lf 1630279)) (lf 925797) (lf 1008923973335646294)) (node (node (lf 87046200935750735069642768) (lf 9150539935839179931724) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6375989319) (lf 7231862355198526914592) (lf 6375989319) (lf 6375989319)) (lf 2039929) (lf 1026932871938015256)) (node (node (lf 94569476931722) (lf 909804095508938760) (lf 94569476931722) (lf 94569476931722)) (node (lf 5973401685) (lf 909834882237677636) (lf 5973401685) (lf 5973401685)) (lf 3375437) (lf 9150666010240467468316)))) (node (node (node (node (lf 1335435) (lf 126450682724392) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 909809593067159560) (lf 7449485359) (lf 7449485359)) (lf 136903762043093) (lf 3375461)) (node (node (lf 2214731789) (lf 981879282807029804) (lf 2214731789) (lf 2214731789)) (node (lf 11732417495893667069982) (lf 111056043720712) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7181492323) (lf 9329000488)) (node (node (lf 85231410240267290920763402) (lf 1080990361923141684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 663621) (lf 6272631656766815633428) (lf 663621) (lf 663621)) (lf 1957999) (lf 131950724382826)) (node (node (lf 15235063971) (lf 8412697199984778100822) (lf 15235063971) (lf 15235063971)) (node (lf 14295916739) (lf 7305676355290286866468) (lf 14295916739) (lf 14295916739)) (lf 3227913) (lf 1117015860944044056))) (node (node (node (lf 882795696851353733) (lf 136347495383080) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 131954281685136) (lf 747687700647411720) (lf 131954281685136) (lf 131954281685136)) (lf 999920078253867210) (lf 3219847)) (node (node (lf 12013707411) (lf 8265123224305089069100) (lf 12013707411) (lf 12013707411)) (node (lf 13356277955) (lf 6493929530858903093260) (lf 13356277955) (lf 13356277955)) (lf 1099008066820014244) (lf 125353654517812)) (node (node (lf 720662262378037388) (lf 8855464076158700388406) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410416455883) (lf 828750302432985110) (lf 120410416455883) (lf 120410416455883)) (lf 2023669) (lf 125351036780568)) (node (node (lf 125355399856260) (lf 8855473108646722584676) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510599237829) (lf 1071957877524906022) (lf 121510599237829) (lf 121510599237829)) (lf 3277079) (lf 7084324429206577840156))) (node (node (node (lf 1155211) (lf 1035945568885194792) (lf 1155211) (lf 1155211)) (node (lf 135802102669479) (lf 909818389160312840) (lf 135802102669479) (lf 135802102669479)) (lf 1826911) (lf 117656804573208)) (node (node (lf 85771907383428) (lf 7114014772) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311491) (lf 7305649320498383061004) (lf 125907840311491) (lf 125907840311491)) (lf 1108016365720617126) (lf 963875882433953856)) (node (node (lf 10671579287) (lf 1117012562409111610) (lf 10671579287) (lf 10671579287)) (node (lf 121509793800333) (lf 828750302701420570) (lf 121509793800333) (lf 121509793800333)) (lf 7986798647) (lf 136347495333912)) (node (node (lf 26940786663433) (lf 134703328395332) (lf 26940786663433) (lf 26940786663433)) (node (lf 122610110881943) (lf 909834889216999492) (lf 122610110881943) (lf 122610110881943)) (lf 3473717) (lf 1116978477548388380))) (node (node (node (lf 6346382602072256233604) (lf 1117024657037197352) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16644513974) (lf 111063023042568) (lf 16644513974) (lf 16644513974)) (lf 8265145767599913156766) (lf 1035913685531148316)) (node (node (lf 963870385950048390) (lf 981901273039798324) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023109831) (lf 6272586620770541846548) (lf 127008023109831) (lf 127008023109831)) (lf 827433) (lf 1035945571368353878)) (node (node (lf 123708011454623) (lf 8486484170782192386124) (lf 123708011454623) (lf 123708011454623)) (node (lf 14966972615) (lf 101165807829024) (lf 14966972615) (lf 14966972615)) (lf 136905708437688) (lf 981901273039798296)) (node (node (lf 1417261) (lf 738671705165299720) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 972886377069412422) (lf 66526963769431) (lf 66526963769431)) (lf 3424597) (lf 864785690750451752))))))
set_option maxRecDepth 524288 in
private def p18990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2c160819283e301141e981f1183e03ca653c455028d2b5e6538a3b013a2b5a653c0a3013e27da652c44908a6049400880809947057c06181229943146c1b545a78ada164a034c0690b4e05da64fc3a30892119c21f4c9d817a055c09b81229937048c09380cb087d133e26484cf0aa532662558552992f14b411e4c9588ae324e2ac858a9923017c0a24c8f88b2162a646c46f0921322e16582c90aa5047e02d8223023d322631782ec990f14942c84c85872e10d2641c56d08de1652612c03918493206156823e8b9316ec2e4416982d20aa263fc5130b1531f611f85150431303e0b48c0e98f700f417645cb81fa009418045a78b4e172a2dcc62f05e109a613482650aa516a62dc85a898c7318c0bb4c7986fe0c0263bc2f10a2e303263ac2ef004e06fa639cc1b037d31c615f82ec98b3009c1774c4d8aaa162a2dac0f10b7616d2623c2bf0611305612682a88c8708442c5463d88ae162a31ccc1b038118d62b685908c670afc17846318276162a317c2c50586154a316c56d08de16422f3c0e50bb311640a142738bb2179a135c26b0a9609ca0e1c047038518860a48c4683df016c0f7461d844e31320f8c37318b1072e2aa8c1480a705240e540438086014a036c05700d9048602d81f080b30164090406980ae01a219cc05d06710bee02482fa839b011c0e640f3808a03ca078c04501e103be02280ee866f017419b433b80ba0cea035c05700d507d602d81f483e7016c0f945ef8c7217ba2f8c6390c4116e631a85b8839318f40e445eb8c7a17c22f1c5eb0bc5170e2f585c28c37187430d46038c3a180a315c62f0c5517e631785f88c4718bc31146298c8618c2313c6430c51184e30986268b9f18b42e7453d8c6614f2318c6310a7918fe023863e834b159c0d241f780c607da609c517182530a601c8c28868701941a1408580be0212041c05f010512e62ab84b883a301340e8434580ca0d121a4c0650691075602681d483a701340e941d7809a075a0fdc06303f50f1e2ac83c68607013c18140fb809603ea080c04b0201040e02581028103017c040407f80be01fa07fc04b01fd03f602580fc896f155c25b44bf8aae12fa25dc557097512f62ab84bc879315641e443c58ab20f121e5c559079515fe2aa857e932b01844ca412580c20492091c061024504a60308128860b013c1824307809e0c1a180c04f060107f603181fc98df15942be4c19858e306262fc0a518bd2c5e28b858a95672c5c098812f15652c5e56b8133162d17a60ae848d03150c2602783088b63184c2f440878b62021a624c2b304f118fe1108c488be718fc2f9434780ca0d1a636c233013531ae058818a8bbb021c2ee80f098d31074176434b80ca0d2a626c14f00b23132633c24f0001313605c824f18c11756047823e8b570f0c21741cb8086042c0784175821605d20e4c5ab010d070e0e181ca8013010c0ed802f00a5000602180010c2617540e4800900063132000c0430b46170400045db8c26176a2d6c04b02ce0f7c07e411f850a021c2d6811e98ab018c62a4c658332315a62ec03918c907be14281ee886f0e642308436988b0134622494b872e0eca477c8ef11bd241e14588de91df0a1c47747eb85120a3c4a541758086028c0a4817501de16f42e647db846206ea3c3c0af041a08da3adc2890fb51cae02f80af041a3172320c6410eb6241c06987d08c83190406880d50fd519063c380d70e55182e320860a8bfb19042fe4c65833206ea3dec2890f7916ce02581650b65175e31e85d68ba718d42e94c638b9a167e31a859e98bf011c0ef8c5e98c3011404385dd01e5317e01680528b4f18fc2d34c5d806a01fa2e8c5d10bb318fc2ec4c5b808e316a2d7c5af010d316e0cb81ca98b30af41e982fa90fb21f40f6883c8003014c00080ee8b7b18d42de45dd8b7a18d42d745998b3217722ddc63d0b75311e022802f0146042c0298087188e166a62bc04d04b207422e3c62d0b8d31560d081fc98a7085c628c21b0b8b018c0cd81fc8b5b171431f85ac8b9317240bb412780c2049a627c08d046d313607780530b7618f42cd45b78c7e16da0fcc06303f1312e098866e982f019460b45b384b603ea0e1c5d5010e16642d941bd837a004c0e14c49832e0722623c63d0b5531160cc81d098870054620c027037504ae030812a8b03148c2c941a58ab2107c2c041a3834606942a9457d8aaa15f261fcc1b0051179632185e4876b0e5c1da425181da09422ffc6390bfd30f62b18592987715542b2857f18730ab429946098c86182261bc0b1046d30d60c284988c0f190c3034c33985e154a618c235013530be0118025095507de0d481f687ab158420080ed07a930b62a38541084615f2615c011004a0bb2614c0bf01bd309e0328379058e0d2a612c0bb01bd308e6118aa306262a62611c329062e2a5a610c08f0132062a60fc5ed0b7f18b42df4c1d8126025c0144c1b833a067c2a94c19809e0de41804c1786f60d2a60ac04f0afa15942b383089827144c28d88c8982314bc607c3830135303622983689817151c2a683ec9813057423f419388a60db20c6c193011a06322c1c51b0b150fc62aa858287d70fc42a483ea980f116c2c54c058a86146c4d3c4530b1526560658124931326244ca83f9134d26261ff840b1311300e1cf83a1005126061c5838f1301) (ReplayFast.packedGroup 6 0x1bda69fc66107fa197a33cc6791a7534f62b3857c9a77158c2be4b3f820a2862587cb0f0216043c57c4b0f961e041c59f4d37944204145064b89802e003407246e1861a2a3a367c3c10b151b3618d8b888d2f1a5c0b9868e8c0f1b3c0b986cc87ab181c1ea46df8216043c57e469b8dee05cc36f46799a4e158c027804b0cf209dc370869b1a6e107c345831b16b134de343864d009e005c006869301ca0354695c31b16711a6e027804d0096006c0068a9714422984186868b098e2a3c20f869b16fb34941784709898e2802370c6790ac61b84027804d001a006469581bf037634940288a9714c2131c0f08a790a0a08c438b46e18ac634da33cc5630cf22df437087091a6f34dc69cc04f009a0c6c0f18bc49a6f013c0268a9714c2131c27f86651a6b34943314709809e01340b98051152e1c2453046e18cae0144027804d152e1b845304b7d812a022c0c88b7c8dc3131c27f86e51a4a1b82384c4c709fe1c2c69287088cf31a3c14786868ce319c433c4d33889e162a698c04d1616078c4fe4d2f9406078c5934b7d809a28f40f18b7c9a5b003400c87db04f134ae0268d2b172f2e5c0f18a4c9a5701340ee81e914c134a633282f90cbd1a2e326869501da1a2a693c5630afd2e860ef81db17413496027804d0c2b128426e46078c0e1852691c5130c79348661e8563055a15fa68fc0c9017e050268ec0e501be11641e24c1d983a0c0a68dc3810605346604c808f0321345e2b78592887b10f40954d1583460742689c3a51a230b3c2a94d0f8026037a686c03b05dd342e14788e09a13050c65380bd0255341e1be82cf06893416237841d09211f9e0be8bce8e4f18ac30746b78d6e341439380d50fcd341606880d70f051ade3ab87cd01a6240a33cc6490cb6035c32946718d6e19c406a86788d6f034c06886b69a07148c67cc56b0b2133de1cd8cf38aea154a63bc2d90772180430286230bc612bc29c824a979f115424a4bcd8ade0a8c2ca4b8b8b12050c0a080330105021601b80848d671c7427686a28d4f1a9c3528ae50d661a8427987188d671a9c28284eb0d391a9e2b586a70d4a2b945c586a70d66140c14486888d6704ec2bf8cf90d4f1a94572813b0db61a3427685030db22e7436e46a58d4a1acc3534ba380ca017c010800f18ee0d922c0c56b0b012e762b2857e8d4b0a2c3524a4788a6291a29ec53d0c060eca5c8c5110b152c0622d8368955b2c3c580813115591b2e22486ca827704ec13f4a478a26291a352c2890d492e2e14486c695ff017c03182170426146467e4ae580be018c1188afe959f162410b467580be018433a46b3852a1aca562c451083a189a561cac3035e06d434c4ac38d1206c435f4a4780ca017c1b446cb80ca018423584428d63018c56286b1026204cc58646b1958a017c0318aa9025e2b3a33ac455030a050a09dccf700ca017c0078063003e15540e886750bce0acc15781850d621b2c3598689027606ec3528a4703621afc36281ed1586162c22d844f0d6a1aec1998ae5040e2f32561c6bd00c6145c28886b50d8e0e341158bce948f018c523413b8566018c561813a8d97179c15985550d9611642c5829515860a243534ac3801e007c6818519037d291e5618b8b050a2e4452381df17452e2e5ce8b47049e2e2a365c05f003a003c031806101ca05142c4821705120a54353440d866610d21dac40d07691ac635886ca8cf70194030844b1a09197633d8cf30caa035c32e4cf381a6034435c467b8c9619cc06a867a8ceb33cc67d867499e70a3467942518ac209425b4ccf90db9143e199850e96cf178c30245e780be007400780610bce04fa561c05f00c601845618b6704062da2682c39d0889340e02f806300c2084c10c82b31a0316240a14cff801e007c0dd4b5d89f21a8a57fc515042d2b1602f806300c22b145ae813515fd33f6007801f037d2b4e0328061074611d42234aaf955e2c440998ad299f70a2433946b185121ac267cc2890d9133de00e809101f533d636a828f0d6533ce14b86b2955f04bc0988aae95b304cc56c4cf1806e020a424c85905ae21220d3c1a70352154a677c19903a533b60588ceb82b6026a658c45306ba162a5ecc0b102ba026a183c381060d132615982af17b10b2e24e84ae844b00f42dc41f58702164208ec3dd059616442648302801700e4072400786ea142c11280a106a201ac2d285d70bd60ce419d8007001632c408e81f48d531aa414786a499d3018c04d45dd819204aa022c0450bb9339e01e802899cb129c671c5730aa533860af80c30205337e1ee8cdd86fe0c1a66dc20f015e020a09dc215042e04ec3214cd988b601f40a34cd799ae336441284f91239336628184f51039335e492882309fa246a66ac4510789334e2b4857e99a30e8c22040e9817a048a071c0e90022038a17ac5110a690bae175801505e9333e225839d078d33362ab858a99970e741e54cc985c60f2a663c57507e50f261cd83c88587153425c84b7007a0b0c176462787360f1a2fbc6270bed331630b8484998712940144cc1894a128c0144cbf873a10fa65ec525092a05f60c1817d013532ee11882b8997317e43074cb7846214c265ac19b03f532ce1be8528996301741ba81c8995f017c056809a995b00440dd4cab889a1112654c2bf0601307e01b808085430a141504193868e)) (q (ReplayFast.packedGroup 6 0x52405b810501e216f42e689cd012a022c00680a902ee04b409a812f13ea28ac040807f194a160a022c04f0096287431e8a7d003200c451c8149016e041407885bd0b9a2a5c054805702ee04b409a804513e9015e2418056808b02a4027804b143a052405b810501e217042cc85bf009a29740458041001a01fc0228a6d014e08241c7838714ea191c10e8086808b02a4027804b143a052405b810501e216f42e6804d14ba025400b805b044201141c28177024604bc51540a78116003403f81ff009a013c52e81cd0412292c53a81d9043a029c11641cd81160034105807e8063013c0258a1d016e00c432682ab009e012c50e82af150e054c0268a5d056629d410e824f01e617042d8829e8063013c0188a990cb207340c28280839b01340278a5d0096287404a808b002e17a40c48a9b05660abc53a8a87152e02ac1b7861d024628aa018c04f012a022c00d800d00620ebc20483b115160bb41138229039a114c0c54229809e012c50e810907ea025400b82290cbe198451583eb08ce0492113c031075e006c006804f07622a2c176845b039b2b2402789cd0b1500c6027804b143a042406781cd006227d44e6808b001a089c040807f0a36162c027835f152e0c745454229809e012c50e8109147204bc3244227809e012c50e810907ea033c32d865f08b2189a018c04f0096287405b8227145605342da8030844f025400b812a839b0fd4027804b199e1bb41f5845f08ce071c37784150de500660278a9700320ca454c4031806204cc06c40eb803600342288cc88033013c54b83fd0c7a012c50e8a7d139a006c006864f01da04140758a39091e123454d858b0032146c28c82ef1a6900661b7804d009e2974045863f00320874113822914ea132464b8a9c80331a1c026804f14ba010400c85af0ba607343344687809e006402d866983f629b231fc08b009e003405080ab13ea29d40418513056608f20e6c197044218fc27981cc8cb3013c24789cd08461c32327c3fd0d0e1144211804f152e27342c58c610cb20e2c334868b0c9e2a2c1a78a9498c319ac28985010cd11a1e02789cd0d0e114c386cc611a691bde2298c7e8d0f196c027801b001a196417682d5151501ae018809f00d50ff6027863d0d0e29f21e7c3cf07fa100c0e3870c8d0f0f34027804b143a273404a808b0dee2a64213842d038e34d454b83bf1a9228e40c8858b04ee1a1c6a04d49820a120c3304d4788ae0e6c1e54d3f861628e269ac04f0dc31b84545831f152d34c6027804d0ae21372370c3130dc134b652d830b14c1318e0858c6300852fce1968bf299b3144459cc4a1096d1a6e34d8b3897eb013c025854d0a8e0fca4f4ca230b150cae1958be28e07013c18d8c228e030f4c38085010e050c96192832f17e90c9619289e893bb278c19089dc93d71a2c2c5463d93d60c6c31e89eb175f013c3724137826e2eba62dc22118b5319e0a98c6693d718f44f54cc988a60bb25c4c5150b152d861548a869447006c00685590aae0bc231ec63d16c2288c5c44c619592162a511c313061a288c5474b8996c218f40278a97063e288c5454b61864e18f45c483c3009e0cb418d8bf29593006c00682f10a2e0bb2511c3c3171127ae0278c2293d30c845ff470b849e2fba372c32d065e2ffa31ec63d009e2ce4027869b865a282231ec31b0c7a283234bc66b0af213bc2ad866509f634d2347c4a10971137e2a6854707dd136e26f854709b5193604a808b03210c3e1878be080af0c4c02780570b570cb453e406b826a01aa1c8c39116c204cc56a4391826a04bc5644057865a015a0edc457199104de0ed864c80af071c02b8415082e19aa02bc04f06262a640268a5d009628741c28391038e0254045842d079a16ac51c818b03220abc5438153049e089c30e8a2b027204dc4fa8a0900ae02dc63045ab838e013c1898a99085e012c50e8389063e2a2c2d58a09020a19ac32c866389f60b8c331468b80360034289851105dd193e04b801b0c9d19e604a8017180e0492329c5a913fa279c09889fa8b5316a44f58133144516a609a812f13d101ae03585a901b1193e28983448c0f2f7453e41c78c9e34ec33c81c70c0e107c3294671809e0c4c53e463d809e18f2329c095011606440278017001a039419686530cae041431ec3131411181e04a864f0116071c0c88679009e01340258d3f0ac60cb4329869b0cae03b4303863d09ba137c2a7858f04e9195e027804b0626287231ec0950116064431e86570d2e0cb43294657812a022c0c880510ca605cc279870a8ca7013c1898a388c7b1a3c27986e4838f34ec33c864f0aaa025404586610322071c6a083890a6a1964329863d084d194e20f864d0cae022c11b8017001a039466c8017001a0394324867102e234c2327cd270d16194c326866104ee19e42aa8017001a071c6a083890a6a196469682310c9e162c0d7845708b60394338832d13fd351628884b69a8708c415d4d418cc2071c1c485130cb12f7618a832117b91a2e34586938ad209dc2bf468b9a7619e469383130d0f15ec027804d001a00641968a5d0d0e141427981dd03c2292c53a81bf1a5a349438b4687809e012c50e8017001a1a1c345841f01ca1a4c06a8a089a7f013c189832d15350ee606a83b8838f19841c78668801300242cd81c703911bde69f8405082e) (ReplayFast.packedGroup 6 0x3132381c549077615f2380c4a50942307237ec1cf0df3137426c86f387020c02378cc1b03751bbe28b8c068ddb0b041a446e58a263132360c1b50366201232cc65911e51a5e2b984a90aa51a560da81b310191a2e0da88028d0f15c42a94679835e21aa338c44b073a19ae01e803907951996288852e8cc7145465b46618a5e015c2994645872a2692149c645052518fe0da81b30ffd0a4e149863e8c8b0a3c14b86448c7b0a5c31e465b851e196a32fc295117d196e14a88aa8cb30a4444a4657835e2162314c2990f99157e120855f0c51193e25f84b905ce330a326c1b31001126e24d81ad09711926213857c8c8f158c2c84645852a1efa31fc7bb05221f2231bc2cd1a210a4e14986368c7b0a543e0463b8a92110231bc2991109189601a80808c3b15bc2ca461b858e0de41a2460b8ada154a2adc50709de21c2264c55b099117b604c80fa8bd30a244a645d38c1633122e0c8db050e23aa2dfc289129d16f61478289128916de46c828711d116d6120824a8b630a044ec45af804a0054072459d851a1f2a2ccc6030c4915e61a582cf058212da0d4c1a9033612e22aec15f018604922adc297051e1f82264c7d5052623ca233cd130695118e2b284d6887b0e9c2a94407874e03dc66343fd802a06fa1fdc28912dd0e4e1c98289051e250a1c9c8d7050e239a1b7c39306dd0fae0dc84bc864b0e1c19243e191c20a343e943cf811a07f401181228763158c2ca4393852e1d6a1c3c28f052e0a243eb4325864a0e1614982870f8d0dbe46f828d0fa10c963e4828d11a50c760518c62823b1154684409f87c20472034c09f00d1047e0a7811e83e305540f842a184460a8217dc31b06490aae2298ba2853f156467b41ef844607ba075c16301d508f61a38345073a0b041e5422d86fe0f746544229830a2f3a113c57f0afa136426b825906fe0f746548c45097508761518d168413008c00881be83bf06640ea41cd8a9e13720e4c2b300a5071e23a8cd082eb0a24143875282a70a5c14c8894812b025456c8b64827311441e341378162125a08cc4f701dd03ce611831b0dc903be282850110e903ae065843c81b30e742204097895200a2045c91d051225a203fc07f01161eec0d987c0811706bc0d887cc80ff1ea43da81b50f55015e11b8515047d014e0588189032208dc11f804f88aa2e22025c0bb04ae03ea00cc3fb0802101c4cb400d88b6051a000c0010032012c32b8a208003000418d800c809b115c1e5404582720202006c00d1a69006e28b80178aae269a006c0d900ae014c000863d008a005c083800d00fe006c1df8a23009a2984263871b0a0227ac38b401b820e003403f80b7019e130400d868b012e28f454f8371057a013c562848d0e022a92027c04d14c210b432683cd055e0bec54485ed02a6093c2df80f28037041c00683bf13d1003600d800d05e2013c2508d251a6215ec215404f809a013c37880d50d8101fe2bd8423083e071c1e9807f0df213fc34a407f809a349437e804f898e298200bc057000201fc0278423083e005c0e3404f80a6015c03f857b008a036416983f50002013c025801b001a0bc432d8d251a52108433081c708be0fcc1c983b30bfa185c243407f80fe015c511842f159203ac2c5407f8cd6011406c805707ea03bc3308697011618ea022c1190c7a041402b83f5008a1a5c31d861b0cd6120421680d9090a117c5fa8d3109de1992022c119090218f4082816b1446015c0298001009e012c00d800d0af6071c22f83d30cbe107c1f982ed15920e8c33c858b008a006403f41198c7a041402b80530002006c0068661023215ec210842316fa34a208cc63d020a198400d800d0cd603bc17881190ab6157469286648233015c31e81050cd603bc215865b05a60fd42bc86370bfa013c025856d08de0fcc1c983b281df198c02b8001003600341778c691a5215ac69240d98626000204bc09700360d741a240a9886211fa053c147024902961d68552812b04d40978acc8117186c243407f819e16a409f864880af1c0c0004053803219c45404045803600341af804480330c6c000401787a6197a000c019009e00041968be2800300045d78018800318f400c8001002d01060aa80ee8003010404a804f009a014c0838057055e1934246832d1a722f145ed8c01043a02940aa8c150001015e029804f009a0cb469c8bc517b62fbc10e80a518cd014e027804b00a5010602780570082288c4ee40578566013c02b805b864e2fca02bc08b00360034345823d0a3614641774041809e1b94159864d091e162a00bc019002e013c1968b86802f0064027804b00b6005c020814900a70cb45ac4041803218f408780a3005a013c026804b00ae2f145ac8bdb016e317c0ef821d0b36318c2dd848100a60f3c5ff86450081005e02b807f00b6006431e804f009a012c5f18bc516b202dc00b82ab055a1c2c0ba4017809e029c5b8808b046e08fc28a804f13c6025400b858b089e04aa053c04f009a2f1408780cf023204fc3c3813680ff016c00c863d021e1922020c149016e043c051802d0082166c2ce85a10b7607242db85cf00a603640bb83cd075e120423181c70849016e31e8095009e005c096812f00ae048c5b84057865a0062022c3bf05d900c622683688033013c31e8a7d003200c451c8045152e1204027804b143a))) (q (q (ReplayFast.packedGroup 6 0x15b423e859495a3155c31883610a3233c2001cbc5178e2edc0018ae0958f112422a8124938b2b14228841d081b00ec1e2413387321032097c9c5026604ba55bc517097d2ac622c83ca938b04d409749c38a520e0c2ca491d884615f2467c8cf1786130c5e448cf898e13145fe44e389c62ac244bcab7161204c458d44e3962a04c4581412f95a204bc563413382662d7a270c4e3138621d443f84e110f5203643a8825036a2032440c1af03622472271c9c509c621cc274887089eb13d446781af112d13d60d981b11101138e27184f510f1271627884fd0a0626fa4e1c9c5138613b44e049c589ce13e44e24d6f89fe270a12fc1d703a6097c0d14d6d8046037a630c02105dd2a6e06080de914b114464941fb834e07ea2faca9b08662a522f5c2c505dd135e00884d68bb70a2445245d782c6048a2d2c1670201070625981c089af00941774379804e009463041a18a3212da0afc1a103a105660ac81408187030c0af437586f20b1c184433b83d2280219cc44908d6110210fc0bb01fd05960b28100838f112c0e341f38a46135a0e0c03d0381055e2b38121883e15f2055c1cf037501b62a68441088a0b3c46f4007874e0fba002c1570245000e285821f06ea0d440038203000a000c19c81210bb617d2003c3510406142c10f80ab06ea001c03685a50bae17ac0f9811b067535ae0d181d49ad3018c02f82130d09036622580d89acf0a8c13f4bbd97ca131c5de4d65874611d41f94d5f8a9e151c1384d35834e07f2150c4d303a5053e0a782a081e304140784d058ace357a604c07d18110e16147838486cf146469a404788a23412004c0470011089e2b2822686cb0d9c2c4836481e305240784d63845e026a6a8c4491aa1358625383009abf10842be44938926114422a80e29abb00ec1764d5b88e612526acc1871aa9355e292809a9aab0a9404d4d53830e0ae26a8c46b09292d4e5988a83020e2d4a1b5c05f00ca0daa4c9c06100ca111217dc2fb13262a426a7c0f707de32441f64d4d81ee09c2539c65b14e5352e25182e1096d174e2e984be9a93153c2a3826e89a313442a94ca7830a329a6a0c57309b934e61ce83a1025534d625281b7097106a60d481fc9a63055c0954d29828e050c05e800a85a30e94168494d8aea2532692c1fd0431344e40c833310292cfe1438882961f2c3c51a8b3f140910f62b8843c8ca319440288684998b01946624d118cb633ca684c089046d22fe2a488be99e70e8c679415f82be03f267bc03d096d338e20787cc99a3144425c496f811e08da0cec54f033a25ba664c161025532b60118cac998b0b040144cc38a220acc29a4cb78692128c16084bc91430a54450495f922a0a244af40f1816e03c2652c2310435328611881fd0429325e118853499230dfc1814a998aae34ca4c3c12b130d264e1868a98929f237c2224645929e19144c94c778a222e82634c5730cb6154a5d0c20d0a6907660ec8a4517422e3a4aac28b12cd1e1e20a878692032404144895497db031c2a945ab862616aa539c5750879196e122865a9377095c2a948a1851222824cbc3a3137507660ec8a728cb7091c01445d385da128c25c44178cb6174c20b899683cb2fb45f28315150507660f281d914ad319e1f8856904f1318e2ba83a7048e154a417c82f050e0a3c408482f905e204a5dac4ef103d211e147884694e72ed45d08a7298c3092431748f3807603922dfc5bf051e0a1c47145bf8b7e23ca62fc0f9198d31062b48c14818302fc0608552984f031c13a4c238bd2140c4174c15848e09b2604c45b19413006140826c97ff04ac09f49bb889e10fa4a9c28912a521be43781c5137504760be809b00e204725fac28912e12fce144883e905f0a24417498b871223ea3c9c071042d101622a858a87ef0ea41a2433d880a10441fb4193981a064c19e8c168efb103c20d877c880b262c202878a87ef0fdc3c94bef857e0c12286c49d0a192f6e14a8818975f11bc6814ba384f215fa326c1b50c992e4606a8c7690cf13fc4334b7d88aa32f42c8494f872e0e644c545ed929e17b25b8cc3105752d962b88553012f129c04b4b5985ba0f2a56cc5230a5d2b366188ac98e1a026a29ec2d90a79288e13c8d268d1706cc34549eb883e189a4f4c45b0dc927760d88732935330f41c183b0934f0df431b834a8e4f1c9c28649a5804e0eb2456c29511590d5e1998356930f05040a1803301c925be25b803d0375089e250822692d3147c22f8646890b031c07f43d587aa12124a7c37b068d25361d28552928b15fc1f88567084d250e009802301c923ae2138d3a91d3201401b814491cf310417648df86f60d1245fc3a30df122ae06a83b490d7128425d485b8a221a3a204c511097d0ece1cb833308120b541c483b306ae17e4300485999720d5a402c141028a02b404147ff8026009c17647d18aae128467147cd89de1f3232dc4110ba5196632d86588f9b141c42d45d38f3e10243c540198ba6102420a878b0032262a2e9c7cd081e174a3e6c9870806265a2e9c3f7135110de21b84610ba51f261a387c186f60df432347bf8a02141c41147b58a0613c448f4791870630223c7c089012206442f347878836100c3c74773811e11fa3adc061192117b661383470bda0fca3a9c79106661dca38dc55717211c5e16083448e1b060415c470b8a22) (ReplayFast.packedGroup 6 0xc042b2812100b103861968327166901660ca808901260084001830100b208fc63783dd1a0501660ca8049001e0074070865d03da0224048818f003e016457f81ba823f078c0f58b2680b3017c0318213023e19440a7805883db0244044818f00c61ac4586864b0cee05cc33e411f80c6017c109806113f627f408f8c4b13cd0656349813b173905464ff81e71405053e10282031641012600180930042012468283008173146c603404982a219d4024405b8636016a001c00316d206542b4814f011207b457f857f0122155402985e7001e007406f8057189a15f400f806300be08640df81ef0c2a018405c831b029907be007801d0bce037c044823f003e01840e9825d04b233641df865d03de088458383131605088611082850445088603186b1161a088457b422380be2abc5888afb0443042c32541ef870a1b520f6c1ed029e022411b81e903d6003c00f81bb06362e920f6c14f032d07360df8212832b349c13c814f8d261a9a050c1e303d607a45c640498d060a5c36440038092053c17a80a1003e074c0a780930a52000c34e85050e31000e001819514cd000e03181cd00ca233c02f8061098a130c0018b6a839b073426284c3176107365ea84c7176506562638a9c829f02840ca80490aae024400e800f029e1a4c0298cf50bce037c0f6867f0d861b9c33380d1039907b6007801d01be007c0e981ef19f5053e0ca80a1029e07b40a841ef80be01842d48709029907b6050871d0e42007c0e9806315ca1b7435781ed03dd053e044823f0d26053a050c195009202240508221047e1a4c5b442218092003c00f885b037601240ca80a115ca05445728cd9094235042b9855701220074007857f04aa1f4402987030bce039432e8a0903e30c4c50640a180be018c050851110b6085c67f40a180c602840f887210d461c8c36e86af045607b453441f1801e007c34981bb023e1aa20f7ca6d098e294a0e6c16d13f906563538a2302a31b2414786e8829f1acc391414d8722138a08fc05f00c6040e2fa810313da08044f941038406081452140b98cda13cc33f40a180be018c28c8216810f152c0e6405980be018c5548aa704022aaa02ac0890cc1012602481510ba2015427384c3098e093402f800f00c6007c0308d2703a606fc51f8a53144a27bc5338195040a016452c814f04e607ba02cc25b0b1e28541108a6480ab1c7436c869300a901260a880490ba1015614386e68093007c0ea806500c6012402a8a5f03e2299c26187148093012402ac4c700b21c3a024c01f03aa024400e80490e3a1b4469d80550dfe040c50a80ed0ccd016627f869c80ab0084007841f05e234b2024c01f03aa024400e804901f62852024c01f03aa019452f837100be27bc0308a2500c6294c02480930122015405c814d044229942c78a5904460a1415e83cd07a2298c08f847f086201642e380870142298208fc48d14c228cc0508131023d0af6010800f09ca0c5c18687130df6298c52d841f05e108860308a25029a019452f82bd06e2008400783d30866119430885f3066e0c341a682ef14b507c6529850b14cd070e1e182f0832f1a34143869082a305442c081c31a4e065c2c0808900be003c031801f037e08fc1098221148229a456181e70d09070e37a871282a30544693872100ca018c5358a7f0386142c54241c382a2349c4f8871282a3174434c8151032f09dc09d415180c605440cb8061144e070c260824d04b2096c26d8a170b1e02e40f88a70832f0224007801f032e136c291823f037e088602f8063042608841bb84f90e221aac0f686d686ef1a7c6b481ed0d190886356871f03da1b6a0e1c0910551065e00f8c5682a3007c5158c5700c601945378061145a1304044805514be136c11081970b1e148c550815106ee070c0f08c8114ed28ae032805f13ee028454f46998e261a644f8c5230deb2d743914699803e315c26d45f593e229041038a688ba301940318061152a29b451586990ba21c4c5b08c5b0e42142c54e858f0bea1c1c33d844d14ea1bd25b0cc7d16c2163c62d4c7d80c228ac0328d7c98b70184515806314da2a1c14286dc96c3018c5368065152a2a74285872094eb1bac6c08d7e8ba315942bf805f0112003c031801f0ba21a4c0df8a4b14ea31f41094a7580be27d40318a6d040a342434281e714e91746260813b003e074452e800f1aee018c53681dd16c2174462d4b6180c629b40cb80611456017c4fa8091040a07bc5b046999af61394007801f1af21a62273c71309ce1a8a6c0c021001e1bac17983330cf61c1a6bfc2db1515111e1d184469afb110c2fa87069af71a74007801f1af3074c52e81dd1aef06fc525464f8a2e193a6bac027004a0922655c517096d175e22c871a88d300941d48cab0bae10fa19fc33f08d210fa6b9c51919990fae28c82e907d535c610c8081815e0202678c4750c6931662c4852e922f0c9c196831b13be31644f148c595ca1a92360c81b122e06c444646798d8219e446249c985022722647c02705e12b266b18ac898b300f43194bfd88f6321a319c5570ab218ca3f7c7ef01aa1f525e4c57304e910ee2ac8c8e859b0b3421d834a978f004c62c4bc584b234525e1c51918852ede28c821a96bf146425c4227987a089c3234b1b88ae0b8c1e24a7394e600a258ac5230cc92c261c18bd895c3)) (q (ReplayFast.packedGroup 6 0x152c2a784d88ebf184411e455d86fa0d12094c129024e1574065802501320c0c1f9475582c6049a39ec56d057e1c04181473782b62b82395c4ef0a0e207a394c00f18c119b60ad866c8e4f017c109472581ee0332391c50709f6210a38fcc9109bd17ce2f9877f01ae1d5238ec39b19a91c6605681888e2b1c543f780d301a2242a38ac78b0e5e035c3af45e78bce1e9a389c18f1866048a388c25707dd1c3e14082b4838f0e8c23a81c70ada1ba4651861b07e51c262a585450aa234d21f0c3e105120a5c3ee470188f607d2131c54f0a96136413185928dff19cc22246fb8ab2348a099c461071204ca1f6c4eb07d911a61a084688d5b153435646c78a821b1a148c1ff05210cfe22b8b588383112419f419f833e070237ac51519491ba62258cbe8dcf15b45fe46e38736271236ec51519411b6e22a8cbc8db313dc43346ad875222fa19ec6ad06791b5e25187008d2f091434b455b89f6156a36acc1906d1011605680448da300e461f46078c0e2f8a363c5470a9e1982362c0dd01b6025a361c51508751afe69a821286df04b41b746bd83a633bc25284b88d77148c10e46b388ee321a338c5650c2a311434742518d6623bc32a86708357073c0d542438486094235cc45518691ace35989228d6b184417746b38a0a2082358c453092919c648388908c7319c431c46af9936110a356c4030ef91a0622b83c48cff0f0c34041c38076070a1bbc67f06ee2af2343c4a10d0d1aae058819087d335d464540e580760f0c61580e4856b13f413840fb856a1652025c39b0c4e0f1401d82ef004a0b1415f83e907de059c07d804b053d1aa614488a68d430f7c061469f851220f234ecbf512491a6614a88b08d2314b42c5468d87be1692344c611095630bc68746859aaa2b846ab46838ad611c415bc5270b210ad615b82b51612164a339c1230252058c21f466f8cde19cc4264681807616bc178467f80ce0ddc5a38207169d19f66458300863b052418e46778046009c3ff864f05e119ce16a88488cdf0b644244221844219bc06980d70eb119be3c280d112090d2e1b6844d06960d92336c2a90b29199e01c80350289198664583048cbb13ac27b887087db1394279887283db14541f641e183c2299c0f48b9a83d707ac0f6865d09062e5a32ecb9903c6293a0f5c1eb03d20774532848314c1195628a8c96809b0b9402646518a36086a24cc4510931192e1518c828c67145429a4611804a005406f45f58bea034c06a87d28beb1fb406889088be717cc3f280d111fd17ce06980d50f95179e3fb80d1124904465a88b2f020e2a02086c163025504265a9810915f2044450c4109821a042450245d98a92154413745d184620ad2099c33310b204ca2e3c39b163516c614588da8b5300a460182dd156109b62a7854704d9142e05780350106301c39544fd8346074a1f2c0fd01f60f6c1f289ba89f3032406584d489cf0d2c1a2844d0881135626684d50aa5134626584d089c7355c04d823f07062f32269c5890a6913060b1859488cb11441e5441b818a2fb220cc62f19cd105e0b380fc882b056c02942cd86f60b32209cab5065a279a207c071028d0fb62898b8a87a3355c2984391882e103c20d84150f010a4619b828b0522234a097c12f15590dde1bb820504022afa1bbcabb04062d221b8c57507d901261cc8048866f0a3c14a8289113105d60ba8763051e1d42150c3810542134c0138308862f11c46434285851e2072073c03b01cd09ce2aa85b0845708ac13989e30636273a139c273045614544e789df122e0af4142821884e70c9c11882378aaa2722115c31f045609cc11b82bd806e18ca139c313065a2732115c5150b0e155c2ac823705d608ac1b48219058209cc17842858c6609ce00981fc846f0cb44e5422b8b0e155c2ac82eb007a0da416082f08447088c0f181dd1489088e5c781e914ad088639487e901aa1f3a0f9c19d037907860ee81e314a1072e0f081ca83df07ac0f6cb7303c628c20f5c1e903ba28ca0f0c1e102e605bc3d741e1908205b43d941cb8e7a1cdc0b88724823f047c697418f8192048a08fc11f03c22802090c18f014204840c780a114850656409863f1085063e0f381e903ba2952090c1e1147d02560098c8e80b315342a481f28007000c0ca8059031d018628b81ca80b304842f38121032a000c0f586730cf61ae432a80590cf615dc02f8061082602543658ad3085107ae0f681950242007400780df0d7619cc35a86c5066607aa0f6c1950242000c2bb805f003a003c0308a470a26195433980df0d7a106404a81ed0d7e072c21741ed832a000c27e8688812b025444b4195852e06520f5c06500be018455981eb16c604d4565419780be01842ec4195832a048402f8061032e04fc0f6419782420074007819683db0a3c14a867715ca19ba0f5c06500be01845598b04832b000c28081948397115c171836a832f179c06f419582420a5c2f386808243000c09081950a0e1a820cac5010005063e36385030d1104860488089024223140c84121824223140cb800309fa1afc14786e28243231404880890312144422a8ccc80b319ec00e800f01c9000e0018b6880930ccc39384348007000c010801d001e007c60e80490006022402c800f0122065404980210602064402f8061027e00740e5841f01c9016604980210006) (q (ReplayFast.packedGroup 6 0x14442bb87cd0fae1cf4327862d0c9611bc36d840714d614d400d80e7010a048c35e80b10e820a0406a828f025e2ca450281e30f5d193e42283ff0fae1cf43e68a450a2215dc671864f0ffe26942e9803b085e1d0406a8a0f06362cea4d2c6e70d8200f453581ba8c9f21141ff87d70dce1b04001809b148a14442b785570aee0b9c16f865b0a6a14bc057864f096626944d38b011075193e2888cd10c9e15342178aa68faf291442283ff0a22155c144828f052e2af432584050fad2af6522884507fe1b9c6a284a3060615dc671842f05f5142e53585350a160d2a422c56f148a155c00184a118c621141cd8697156f294c557c2e1155d294e250886b096e2f0c52949df85c632aa422c501156e000c5228b15051e2af44228a4f05462f3457084750c96176c6b989df08b921162838844957b29142ab84a118c6000c17382df00522aee1b38aa8956f291425084b70a322aa243ec2950f85176e14a85da90171404283887d101523ce14a88b68e9b0a543a64833801623cc25d4823851220ca274c81f09d2208a55ac08d0475262634f882287ff141c28084ef10f10fe64c4850307f20ffa559c9970a060f82429c23901651bf62508573000621ac17482e10dfa214a529c557000612dc2c48a52955f12841748852955b1124236c46d09292aae6a58557000612dc2a6854714a5217e55380de83e30c6c0f844038a0e13bc201885e9553141c4cb426d894a074c1364aa78aea353a54ec5111a8a31ec25c4a7f94fe02ec06f803915051ede14b87b68c4b189410b48418a22155c4204a85800613c46a2803d0cb629dc13a44f18a9e13c2099c50709de21b443b885f10ca04cc427483b8a0e13bc41d828d0f6d2a0e00184bf09720ba44e64a758a9e29d21c8c003072110662ab8003139a10646a24a7f95062cc40878b808e83141c277874094ef144435e45c78a222adc25b854f0a8e13c66778274872300a44e682df1a89072e2bb8a450b8e0e44140818d01c62cc45c0822109e2072a327c003097e0b7c3274a75833a12e2539c6bd04e129c6251871e90db141c277886c942f15bc1538a1694df0a1c14788dc94db11242c54a6b80061454534c9070a692916522855a94cf176427e4a6581b20dec53146898d122a6a531c39d08961bfc05e8444932f297c14482950ff9111e4cb8ca3088d297e408828b0ff129463458818948b291435d8a5094b723bc29a4a598ab20e742a94857881a00a2429c559119e273a1ffc85307fe215a3f5c7eb04a129562c2853494a3294439144d989b613641bf8d6094a30a1c1478a508e3b1b8c38e440d881a0f1a09bc13709a6124238ec2ef0e39294e36883ca94a313ec46e4639873a18e2527cbcd07060872522c57701dd290e293809a8c73156431c4a418cb61f3a4f8c3a513e128fe289853491bf107438e407d80fa116c0a1402f805e0c723afc75f11bd28c623c83b102c20362516c56d08ea16524e1c9c30b250d562c4821a86a700dc66d4181830205ec15789a901350d461588780869f0d4c1aa8351069e2ba21aacbdf06aa2baa1a9caed17d60d4c5f04a2b855e349a513c37904923262512c6a513912866664812b142f11cc2ca42b78ada11ec15b485990b205123c8c5950f22164a501c2b91ace0aea4fdccc915c204aa4f9c37905dd1f2e6ba867c8d0b1b9c342400180021f2a205c00108151f3e00087ce8da30004368478180021e02362c0010d8903ee00080fa8cef000433b47e780021f9a04bc001012d27c60008b648d0b0004342441980021062271c00109c5279e0008cea8b5300042d443d180020f424efc0011591273e0008c68939b000466049cb8002358a4e4c0011aa927160008d58938300046ab49bb800233124d2c0011a21196e000865a823b000408e499580022b324b4c00116e1193e000864e929b00045ec4923800233a248bc00119d9241e0008c6c920b0004657417d800205f236dc0010db523fe0008c0e91df000461848d38002304204dc001013500a60008028919f000460148bf8a2a2b621fbc46b06720fdc22148b188d608a2453c0010ade2df244ec25b02c921c622488709133146c626489788423232448c3dd09b5182619982db072e34ec1fa894b0c0217ec31586090a1a25a421a487f80021a0c3f3487b80462692439c44b084621c6235849090cf11ac2c8485d80e62c0242ccd31028d057e12c815e85bb0b74340441585621052426c0bb01f9106e20d80fc90932d9c2da448396ea2ea42418ba690870a8c13a484188ba162a41ec44b199504e648e84230a9204e2218c4310685208628c843a82ef052c0bb463d878623ca314c63d0c52223a402c39d13291f0e3e1829711251fde3fb84f309fe27023fbc87509ca21ea3f7c54f0a96154468a84dc8fdb1a340b283b08197032c40247e9894a066425c46c1854e2b82342c6851aaa169a33cc6790d811f96224845107590466144889c81df046427d80ef0a0e21ca08cc1191ade21fa3eac2f105da145c34747cf929a29ca3e5c55308170eac1d4802887f30fe4205885c86bf0d7c60f47bd851a0a243ea47b38786038a3d3c161031d1e2e20b82748e3f1c7c6054785852e0a543de472d88d633e206bc5f50e5a035c3ae415382a61f7c14587c4829f053c20947818b262c242ca402d805a028c08780428efb028c04e8ad48ec7) (ReplayFast.packedGroup 6 0x357203cc079007d119e2358d51085f19b42ca44038b4e11ec4e440cb8b12154c06080ca82330464444828b11ad046614a811887ff0ffc2f488f087ff0a1c685435b94de252414488ec80cf019c1ad43f988d621fa14cc2990f760a2c3e343e18aa2152c68a8762870f15143f741ed811a0a940bd81ed0572058c2968596866f03ec18b82a5138a25a2097c12f11ba0a2c4474291866e0a4459f8884870b05fc236429985320a3444140e78f520a5c3fc40c781ce1cac07383ff070e0e142eb80c68767189410a438781ce0ffc07383871076115438d80c6870f2aa407383870f9a039c06385570e3602e422784ef0a0e21b443b884f076621921c3c0e710750e16073850709de1eda17dc0ad042d0a4e28d8c9484db11ac13641cb8bb6072a142c289125509b63d38594839f12844ef40e781ce1404283869f0f7d072e449828b11c1016e02d86e0833b16ac540831b17c504de1bc82ec82671f0c43e82990fa5039e58a80c781ce15dc27d80ef0caa031c391412f85120a5445140e78a0e13ec40382951039031e28382848177031c073856f148a155c2bb8003026604dc28c83670372352c0ce865b0052233c1ff85530d86074c259812f01760f2c41e8451039504de522856f01ce031c09b83ff033a04cc25a85890942310c37c8c5d195a294c1ce81cf037600d442c8ab2833b12840018d4b096e1be40e78aae826f04cc52280c70bae29142b780c70a2232b40ce8137114a072e5228b150e82031c2888d4b01ce15bc2bb842d0f0e072c140818d14fe29ca0e5c5110a5e149458a856f05462f34542816708fd04ce52280c701ce1bf41ff8511114a291406380e70dfa0ffc2888a830aee155c668854f0a9a12940e9812f0176102417182d3085a333c0994137889629642598aaa81eb0b7c65540c7818e0a8c13640c781ea031c1ff411d995a310c0dd83ad1835031e09b80f501ce15bc5228557000612840638683142e1654235809b05260bec1c2811d03950e164e58d5285f732b462183ad139d0a4e2b780c70b2a11ac50b8a45094204dc07a8011037200f425b812b0b12199c55940c7948a04dc07a80e70aee0fe42148293018e0bec136c0f504d90bee250800305f612dc2b780fb0aae322412a819885f715bc28c8595195a310c0dd865b039e1e2a063c429094215bc2ab80031956066416f81cf139e00a406385d90502293c18080f2852729142b78015037200f42c98527196a039c180880b17a22f5c1858bd284db09b414982871022140c47042939026140c478426d851e308a0e5c38707c20e142818812826f03d409b83fe8333128430a82bf0df104de52284a116be2aa207ac0f5026e00f452285110a5e14942b781990ffe06ec0e58595054e29aa0e5c0f5026e00f452281990ffe06ec288852f0a4a072c50b8a6a839704dc52280f5007a06643ff81bb0a220b4c0e5852f0a4a29aa0e5ca45162a039c23c8132826f291407a85110a5e039c13681370b1e072a09bc0f500062914073826d03960a9c2b785770b222704149842b026d0a4e5228b1501ce100c2bb842501ce291458a8d450d8e0bea0e5ca45162a35142bb81ca8333039c0018a45162a14442b785570aee0a4c259803d17de0b7c32d8553085e0a9c29a852f09c6163c05886b1033110be2b78d170b2a0b3421783ad0046074c613442f800611e44e08535015e00c2149c5110aae35142518293054e142c1f3c5250a5d0a4e58a856f1a2e1654292829284db2c54288856f0aae293c1518bcd07ce0b0c60d81d304da2a74621842f0ba109b62a7826d0f1632b4217ccc319750f9e0018293007a0b7c32a865b14ee32b43c542938a22155c6a285c70946059c285426582ce09d207aca45162a03d439541cb850209b207aca4501ce03d40e58a170ade0c5c53583368397039c5228b1508122fbc2bb80e70333109407940f580062c5466884a503a6153c2b78a4f05462f3413a878b01ea23bc17a40e7948a15bc0cc826501ce072c522856f03320e6c2ab8577000614446a583e718360a4c2ab82e9083312cc5204293948a35142a785570aee06641f3839b0ade306c132829301ee137c20c43e78a2215bc132839b0aae3344541854f094a18b2132c39b0aae000c250869718c62ada0e5c7b509d106662b78a450aae000c32583ff0a221b04373809b03320a8c21783e704ca13c4259803d04d233cc64483db08ce006c42e81ca89e30f9c07b842f0006291432583ff0a2212dc4e684df83722aa21f3c42f0c960ffc0018a450aae15dc1f384b3007a137c55d87ce89bf09144d243e78dce144425b854d094629c418183e6885f066432583ff148a039c2bb8cd1094a074c217825b04462ed2217ccd10a9a102439e84df07cf331c237842e8333192c1ff856f148a155c2ca8ce30c9e13c44d282450332306c1f3827489e30ffc2b785950dce291428884b7094613c418183df05f5193e32583ff0dce1b04522857719a209b414083ff0006026c477870d1075192e0738a45162a1efa149c1d3025d039e4228a450aae15dc00183ff0a22039c1cd8d4b05260ba432d829f094a2734316c1d301ee04ba149ca45108a0ffc28880e71a960e6c2b785570aee000c2048d451836153c0e9812f01ee1b4401483c9156206e41ef8bcd052504be2b788430e1d039e42283ff0dce1b04001809b148a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc435642dd85ba215a133c26709f9061e0c3817f0ea71a0c04d4751863e281a3a5c9e90e160baa11fc099011e024c02b88d3047d1d0e0e282de8e671ccc58a85050eb90a2e3a1828b0ea11cfe27f87328e732ce43478671007a31c20cdc2310a2a0a8c5278bcd0ade32ec0ae819b0f091ab63a58757035e1cfa324c955118d18be14488248c07075c2b58d148b9313f4090454384760aea201c4030c690d3e1a78851038a24c2066c09102c6033401445378912190a24bc7530f190b7e5dd832d14ad03c609a85c901e105a62b1864702d2164a0c8c7bf0321000628b85690aaa2ce425082e705be154c00087e90d5907862b48648836f07840db812088b71ec440b80d10e710fc622d85570b050dde1bb896c879f12bc301853683db07b43bd419b98aa1c245278bcd03fa07e413a8167033632ec48286f486ef0a24490434386fa341c1a18d4507f9070606381c109221154264865502a507062488589092e14d42be83f10ad2312203ac46b0a36114c2a1853f088216540b081c100ea0f3c6a880b1042d03362a6854f0199053e1bb814f0c5d1cd60098d6c8ddf1bbc18d831314791bbe5c3832d14711a56007802105d90e0e1c184948bab20342ea88810d2a22522eac8751102232a2b9c5570ddd073e2508565188a1be20dbc5d50a5103ee13b80fa815715cc25080f5039e32ac17386f901561f5205bc1b9036e00a2020c0b7008118ee2a3854f0c7635222adc73505121cca268cbf31049097e12f84d104aa0e1a0cac55b032a23b40d788a88caf22d432b89028fbb00f401b8d248faf1b1455847cf936e24e40e288688f9b346c29747cb8f960c023e3c28912591f160b3841a8f8721ec60d47bf82b605741d847b58f6a19f2178c01105e10fb632e850507da13fc4df465d87da197443c47bb963228f40838b44860f3374183859080f3037403c47b9848e30ca3dbc56f05461cf45e647b586fe12523d7c5290c8d1ea628c8d24856b155c2a684a30aea196c15a802887d715341f588ce85f70bec1d9479f8aea1e7a3d3c55501711c9612387248f0708145e544b78d8e2fbc25b468b83a621ec27e42df85be0b9c32d436993760da2146c7b9051a20fa0d8ca510d1606c444544138ad21554533826a829f104c0a7820716591cc63c1873103661d0a137c023048a09ba3a7c7c501a21d3a08dc11b12291e7e1238d4c8f3b106c61780fc882310441dc478b85d6016a3c4c7bd11c60a5c3ef47878d52225414588e28d530a543544785920a085a325c9810c9626f2172c1a70cd901e617280788f0706d44ee455b895a156a392c3a70e491c9e28d86c10dce29a20e0c4531326070404d406380c61c9a3bbc30106fe08a21fec02707f91d7e14487dc8e3b1c7469243b785b60eda35ac77705aa1e0a1e3c3c7081a1ad41e245b1914216c2160c44b058116ae22585aa835712a40d542dd873e0b721bdc37b0ebd1dee29289948be704b42f9463b84be09d20a1c143028e02f4664449f8c761642024c49f00911dce14489508ee30ab4109476f85b223d231bcd750c6d1d8e2e38324856b03dc15a47458a3212fa3a0c10716850a1e14388e48e3b00cc38e462585d20b84312462788b20acc0a1814701b604aa23dc2950e8910f623d883c835709140d542fd887a00a42a882fd07e518461cd8627081a184442f473d982a105c13540fb854615bc07d472f8512227a395c88b051623622d8c5b111191c8e28c868e85331e1414c447b8c2211ea38ec1fd0cd91c3e267805a8e03113463f46fd854e026a370c08d0ee51b7e2b782750b5a165236dc79d06661dea368c2a5024509be2b7826f082e1652329c6df1a6d05360a6831b0ca513060ad8594824f049c0b084c08d7b041450d46b182162bd2317c14f163d029631780a48d3f285c4e04697942e11ac2f4844919661aba0b6c16d0d2e05cc3f946978ede05b43f0437786ee041c081417182e21cba33bc3070a5d0d1e00a802700ca00041a3466d9ae20852333c66713360b5416c89828ccf0b5c16c897682db05bc0b6897282e31e7c0b8876e8c37322c1f745ed883a237c15f871c898b0f7430d86e8869317b4012834886471314197832306522a3a21ec43d13e200a2178c02505e11316333831f064e2a8a188c511094a12f20f2c31103c90bbe01e82ee8987130c26284c717d1130e5dc84c3177d199e5fc832d152118fe01d82f08c5b06c45244179814605e2303c37f19510cae316832d063e29ea187c6070c7e0c3c540431186562a041888a7c86570c64195464f99ba0c1c323416582ca16942ca464b8712261229ec49d0a7918fe5ee830b14f518b6540832717c118964e6865b053d0fde50b856f089211ac43386af06fa0d141fb8025024517a62b7886685830e742d582c10889176e6728097139d14de29b83b68bb3018c02f82188ba30a244a045c78a322a622d5c39d129e03622d3c29700fd156e31f81950362221206bc0d70bea1e22278c071013505660808ce1043e056204fc4f1013d0fe636583f8870b11241c2452d894229c2285c55b0fed140e39e8bee89df007c277426d8a9609b2278c56d0e0111a6226846881eb128c07a433f873e0cfa277c0130ced13a60568ad089bf145c25c436d80f600ec1b6447b94c60d1404c80e914c909b62a8826d067111b616c82d70ee10ef62a9862f077a) (ReplayFast.packedGroup 6 0x93625a81bc849706cc16d824b0bbe178431183ce844f06cc5c841f5836607d2112c05d02eb0a240ba420981e62fbc191400b8412002a10dc011002a0d1437f41cf8732073a0ffc9170f0107e6689825083eb06bc45e41ed88e613046ad41d58ca60cb418f86bd140d041e5a08a37020e2c4a0e7c40107a906ae3e0834482eb05d43b484f30ab505d60ba876703562c543b5417589fe156a055c76d015614043b540ab815619540ba41c18dce1b0404d412589421a4c0a684bb024a13bc0e841ab8a0a156a069c45b01a603543d5418988aa35ca0bec5650af612dc0ce40c58002286200bc0c5002d05e6063892482ef05842ee415b8ae20bf20aac3a50c3504a63aa8128829b073c07a8c430a32352c39c414b84ee069209cc13902690526437893a82730a2402241358b6217040968655123104b6282881a824b15940cc84ba82471c3415c815d148504760f6843a81e309e45ce4045825a011409181250d2603c408e412d92ce141c41b4125906e14144b2412392c213fc41b411d92c613cc41b40f18a22216c66c8671035a0afc08e815701e104760e7868e81e324a43b28d3d07ea24042888b3905a6236c03ac0d510920ee2022c8db051e251a01fc39d089611141ae82c08003031c01f8001008a132201fc3f900e9000603a86830d9621cc6a8817d01c601d42b586830aaa21cc36580f1013604746a8890502fa09b409183f7000211a401f851b0696089410d403f824601d436586831aa205f423583f70002112407886af04da1cb4482855503f206f40d58cb10e1e00fc205412380ea01142b58466823b02c46a840f18f7e2ab203acd51023a01d42f486cb024605f41be80f110e2327c215412380ea285c022818901621a5c51f83f6823b01d408e8449112e21cc022812300360fb2091c64f0f1635cc148411d8d9617a423588a70d3e0fdc0588a3e80eb01d4641846b0b2a1524224843f06ea0ec4022827d033901d60ad82a9008b01146a881850531011623584491ae60474458812500ea10fc096809906fa048c6a885970046004402282b103fa0824109412d916204b403ac44900ea160a096c44908d60474092843f068a00941c28122824b15241d586d10b29047623584490672110c24f83a9180a1572078c47706fa1ba2055c47b00b9028e144805c813b0dfc0fa405d80ba05d404e875d0caa0a2a04ec73309d61d62034c2350a69017639f875680931edc13781d2805b1a0c2b1891d1a4e34142aa84a1044e00b4055804910d606646158255014901266568c43075a0c0412f86f8805f12843478531023900b611384a10d06158c48e8d271a0a15f42aa8b5f0a322ce4654819904b2097c1d882c3059a14dc60640098aae1444536800880570fec128401784ae03fa004c511001214c41a1801706de34142ab800300562e746378565084606641618739185609542ed402b868634ec1a18d050a2219dc015836f002e04e40ce87ff0006002466885310af61c2c29a8c590fb606ec5d182330d3d00ae1b78049002e070407284928013005c1b783430092151c616857f1856052c078836f068630b400b84a31aba128468286c7094a0124004869b063628444fc83d3005a131c015402d935a2684199897a8057074c50040098902070400b80490686341425284a106de12cc3638547094630b46ae85570a9e3224015803701e230ac2bb84ad001200b40178043947201060828a1c805f043c3a0402d863603c424084ad0382005c02483430aee341425284a106de12cc61686c70946357461585570a9e151c644802b006e002401684c7005e04140e98a32805f074c50a402d868630b4250804903822f3c1104009892e002401682f90f461e5c1998778805b27d451c8a1d149604d40a4806903fe0814334400980ba14ac04e80090636010c02081e9005e04b409a85f30c822bcc19a802c80832b7c09a831d03c6074c5c9402d82920c6c0f4802d005e18842cd85a1025a053409a85bb0b9e04940b08aef00820a740bc404395822d3409a81e9005a167c5ad85cd02ed002604e86cd00120c6c5a1400980ba0dcc1e9815516f207a4021859b0b4616ec30980410a12093400481d516f502763be80a3013a2b6c1e98ab881e30d0c68285470afe0dbc61680170aae153c6448037005630ac2518d5d09421b1c25984a50dda01240e0848101e2052e2d983b081e303c4375814b06362e1459b813515e11bae0f181e903a62e520a5c31b170a0c745ab40f195ae28ec5508a0b152a27dc50f814b020a0f4c078436f868634142888cd90cee016a1a1c017018e07040248bcf06861b6c1b786eb052e23f2375c3330dd50d0e00b85110a5e0d0c0e08049179e031c24a84510e2a038c38243438a2232dc37683428e0b2cf41968a0a8dd70a5c48a46db8fea1fc419987e28cb31b6c3d2453199ee12e21a7c377069e0b7a237c1dd13dd012623780490a2211cc2388a6888df1444375846f0917031c32c446f8092122c0e085110572163c298404988de19940488705003e0224007845f0382155c024858f037632ec02783248e0b1444375c5571a7612242c5448b88e211cc47740178a22005a024c85b0a3e270452380c706ee1c84375870700921c120e0c511199a123c24581c08d0f0ddc17c886089eb155c34341b589ea203c3fd81b510551cc62ea89d88d5b)) (q (ReplayFast.packedGroup 6 0xf5c30184da825714144144129884634ea093c5110351046e06f872a821b244c144895c81ef16f42db40df852a1cba024c2a304ee012206ec203040e2e7a06dc44d162d02f623b847911dd02b6063878681570ddc3e7814908c224cc3a18860813f131c5f34081855e063203dc3611a02051c05e863c80c3035448040478a322ce201dc0d30ab500e606385be8067194c3dd401182ae031c00886c308b235cc0774011800e0e6c2b684c90526071c1a480610026004412489fb0ab234d4023803304fe02ac3258b6d17d62cbc36d807b0cb100ce305856d1a6a00540078013007600e401987a9042612ac117870f08050186003827f09920a4c023856d000e0e6c2ac8d35038e049c1a480ab00c21cdc635818b015a036c5678519078e27cc1e58a9b013e0c3a030c64b057602045b68beb00c2043457640db8e6e31ac17d40ab8a2a08c417d8d4280f7034408d88e280c3192c5bf404d8d461d0c369404b84f60d3a003c07b0156001c026804b0aea0e6c03080db007a00e4335803507922ac42c480dd0656016c1f18275055a314a06ec0bb0991036e1cd855900f615d4639800680c30e6c025855919ca001c03d80db08ae0bbc1cd857500f6012c2ac829f00c2016a06dc5590aea001c1cd8c1b00f6015e33581be800f001c03d804d0caa03ba003c07b009a04ac02680070736015c0038ac5009a324c22c83bf031a031c0b6828117020cbc51a40ab809a142a02bcab10295001e003805b078603ca003c559073615d4025807b000e0a7c030804d0a3616246458d0d078a0f8c06e805700be336c05586c50242031c14640ab8a2a1382030cc8b034613542554057873615d4025804d00f6001c28d829f0bda16242ac8c8b1a1a0f141f184c501ba357c13a80610952069c39a83030426023c04c862700ad018603080ab01b6052a06ec5591916004c06e80330956031c26a8d5f04ea1324030c1fd0ee1001e09480f701be001c098815500960a7c03d84ab05fe0e6c2ac85d90052036c05e857500c20e6c22b868106c60f74273415581be012c14f80f70ab212a4367871e8263037c2ba839b0ab21b3c1f740f78096037c2ba85590d9e0552003c5d9009615d41cd83c307de0dc415f8c910736156414f85db0d8a001a06fc43b01ee15d41cd855900c204c406f406180c21c72094c0130251052e06384c88263115c1b641298066349203dc07b0a32176409480f70c4a12fa094c04b053e14b409483bf1ae504a63a2807b80960a7c25981b9073613d4410807b107a04a436b805a825315d4094872480f7012c14f8c250a5a0f046b9406180260b92026c41f0aea15f2025c54f00c20684025804d00c2091c122839b083e056c68e83c8809b01841238245009a01ea025c06100960cac1298281197603ba095c51501dd043609886da809b115c28d836b009a351c01480df058e302203dc0610096091c122854f0736115c28d836b009a351c01480df05a201f41a0810c80c3091c122812b00c2017c014862500f6052c12283fd0dba03ba03dc12b048a091c030805f00520afc0d2812b048a091c030805f00520afc16040618aea01ec1cd812b048a091c0308029057e0fbc12b81e480c30574122824700f61ca41cd84570a360b740308cfd1a4901ee1df841f00960f0c03d415d848e000c312412b80960914026803b006e1f740ad8589083e01ee0a381c2809709142ba804b001e1b8c03d803d006e07f439b82130f020ac4355407b848a012c095804d8736146c03d804d00723492095c04b0dc609140ad841f0736057409583ca82bb162422c818d0e120bec159832a82b70e6c206858908b21f741e48c290e39012e12382450aea0a4c001802902b6107446f84510c4a0afc02581e482b707cc15a8515000634641cd855902ba091c122854f0aea16442ca852904d2056a0aec2b50a32091438481f3000634640ae8905129a073215ac1f3087606320f9c293048a07cc15a843b0e1206fc33642b58a2a07cc0a580ee83e714640018247048a352c014412b81ba070a086c247021a317c09541a58aea0e6c20f87110349070e063878882e31dcc47b40ab80521e3c06f40a3814602aa011c025002200740118557083105b60b68170800f00940f9863f09ae070c07b8575048e156400383a708ae184426a8275099e0ad416285331a7a03ba162c2ad1a760a0215ac3a7048e13543cf41f38aae03dc123857501c61ecc171852d0779070616686e70ade0be40f987170382096e23a84471ac9070617a8003038202bc373856f03fe1b0447782cd03e6096c58a8cd1094a0b1417e815705d20ad217ecc2b1aba2ffc420425b8d821b9c2ab803d09660bd463189070c4a239a0f9c40900062c5417e82f9059a144436086e70ade096c18882f511de241c0f98c0086230a8c16682f9162a0bf412d8281061d096e58a85110ade155c332815704b63514161863b0b1e0fca12dc0f719a634f412d82570dbd0bf60e98cef06210be60018b150dce0c0c01380150a22140c25184bd037635cc0cd86c1120e07040fe8acf00e20c92166c0030d821b9c39382f511de0a42160c28103390ad614082b4853b05ec15c428b8e9e225203fc6790d5a05bc03f427d84fa27b40f18adc84fb07a4237426d83ba0cea12fca0103ba27fa00bc485002e154a12ac2d5082109460d981af115d) (q (ReplayFast.packedGroup 6 0x249a0d2c18f1a7610844ac417d831e03e422a81a11a7610840ac8423119a2064486805101da286c3a581718a0a244a08dc0f9023605c42b986d902f9046e08d81a9034a25d20d4c18f13d203e20d2c18f003a25f447b8d3b07ea1dd4113884a823706940c780f90f4e046a0d2c18f01f223dc06f843b12fa146445641a1831e1a4c07b419585c20ba432d418f818e257a0bec95b051224420b9c0bb0ded053649a801d126d04f60fc81b8824f00744314113933e00744d140f981f20a242ce40f98fb20a5c46c40bb824e02ec52a40f5835e232205dc0bb0aae155407780c7045606f42ea89c6817702ec07a8c190b0e161408980f90da9044e2ab855905d6044a07ac0f5065a278a07ac0bb0aaa156418a80f4822702ec2aa8559067a10ac19389e081f30af41b140f5863210ac4f240bb822604f405d853f029a03e407a854109ba0bfc00188ef024d053605d813d022603d429f854504e20ab45e440bb827a053412e81130566155c2aa80bb0146049c11581bd0baa27544e8810b138d053609e85570aaa02ec0a6822b01dd05362ab8555037a1cc209ec1270aae08ac0de8555027a155413f413d82462762089c127045630dc2ab81bd0b0e1554140823704e6275c0ca81130d59049e2aa855701dd048e06385d48227042c089817313a6276c33c83df092903d62ab85550a1503ce0a6868e81b7062c09a40cd83e21a6a05fc5150f260f4205bc1a9051e174204fc7e7179e0df43188b008097031c2b1809f016e05e402585630f0d02de2b1856b06ee027c2768824813f027c2b18bf30ac615ac2768376813f027c2b1869c813f158c02586a8812315440c78d75129d00160028d2680930f7c20d4005809200740028563055e270a034ccdf00b5012600f80051a76337c02d85631a7615545e382eb09ae107c1dd8049144d0156693869300aa0acc0eb8120800b001400fca2b076100162b180051456164a002c0050d26074400f856306a2311462a87bf0a4e163c091890504260a62002cd3b000a09dc151826b188216b2002cd3b0f7e158c0488c3d13521a9c52183510246158c2aa806909ba185402d84a70f660bac1df89eb000902461578b9c800b123437084270b5610f426b800480d30f743e5405587fa346c177805a809b0a2414a889a80530efc02d401d803a01a2011c0410ab5007601185470afa14640fc801d0caa15fc13c80090f1e00a40268427104207e2011c0090aae027c01180db012215a42be8055084d0246011855701b6027c28c81a10a62155c176856306f1008e04f80910caa146400480230e36117407a8ba30aca1f34079856702f9008e04f800903c2027c28c84b9034214c41b380230722015204fc519189a06841df857d0caa319a048c5d7001219540f983f100aa00240f040558a32068432a85310012155c2b38d3d058630ac638894504f200741f98c5f07c9013625084a3048900a625183670a3202dc01487dd097d012e32a8038803b0d9c32a80090a32049c00e81c108fa1b9c063827903a20aa4693858106ee013448381df0429007658a81270a32012c00e85d9042a0f9c483401d8a322e8402581270caa002428c8217003a015411f847e80ab1c6c05f86550aae10e42a9856f0ac6077a00ec519024e085c119804b06ce074c05f86550a8e073400e841700aa163c13a8a2303bd012e1b3851903a61c6c05f86550122026423c81c70af2031c0668c77013e12cc1b28a230095027e1b381d30caa00242ab81a1188e027c2a983eb03ca090a066c167011a0d9c28c8b5f097e349425187dd06be04f406640bf84ae14641f3854f0342002405f81c1002211f40d28907147d02fe12b8b150a32152c297858f06ce153c0e985310caa00242ab8247017e196c39e8d4b03c20a0205fc00904f209240f280a3017e10b408442578caa14641f3836700120074048824903821d8c23f42478a9e152c3e242458f9a101a121c27b084a00645de8376840f1b0c19241df83be09ec06382df06ee081c12187c6838f15bc0e34243838a211a103c8d1038a20920fec4790c3907e632a832483e709e44a241e59a4e01a432a827880d30a440348b15015606e42888009096e23ac00c842504fe2f940638687018e13cc1bb40698a221a940348684839b0f9c04d40bd817a0a420dfc693052102ae2b78511015629d40df81c7854e099430e41bf852214441f3800314b502ae28887e9162a074a020c0330dde0cb418980411411027e2b5856306ee15bc2b6827b03be130c16f858d0156027a073c14f01cd06e6288843b053106c66218cad075906a614388d4834f20fc27d8838834b30ac3ff8248831b2c3c051418b871e262a0b6c4711245058e16d81b3049614e429d84af0b320eda0aec2d70edd055663785231a0622440aa414981da243206fc15d0522037c0a4416197b6200a06fc6d90b02037c5ce415d8db2145456c814989fe05220adc16102c60ec20aac5631a06148c26c414989ca2192098cd3510f607f206fc6d90caa1b641568277147e0a6c0d8813101be05242918c3a829313940a482d712fd037e30f85e501be017448688cd048623620a4c2cb09ca26ca098c15702620b640d884ad037a34ec1fa82eb0f922eac27f81f917221cea098cd3b0db204c413b8bcd05461aec1ef84128263215436c855509e6263c681852307ba) (ReplayFast.packedGroup 6 0xaac00f8489091a11c42398001013600bc039800d00f6064a006c07306ca00342d78c16805f00bc69d842301c6007c052822d00d20332052c0e301c201a635b84ff007500be28b80691a4e0b9c69d801f045a007421180e30842011c0008563005e085c066803b011e09140dd408f8242270c156823880d3145c69d801f167201a200fcd3b011e158c21180a5014e0bac2298495085e029469d8423014e0bac229801f0929029e69d80a50842023c3f685630b2a108c0538bef016208a40d180e30036001463d8c2b092a1f946938023055a0972058c563011e2e8a053cd3b0842108c09280f0814b34ec210808f0c8e158c02d809f870208fa047c6470ac6165469d8421011e016c2b185951a4e096469d80a50a9e1084323808f142e108c023819f013e19fc17582f102e2033422980c5006e12540d28121028a00ea04fcd3b1a4e158c2ca82a304b2011c052819f0006108444e864703ee153c2a6808f0a3e108c00e87d1096206dc11c80a701c6027c07240a78ab60334011803b09d2053c3fc80d51001029669d84210ac6165421180470002029c6938253023602940d88c2b09be0bc2053cd3b0842158c2ca864700b6023e2b186f31a4e094c09640878002056c56380a680c728a42198a8c808f34ec21080870c9e1a0c654804700c61084043864f0d060ff41804087810e018c247812b000210842b18423048a35cc07e40878846018c0438455025634a2043c063084602c4108812b006a0834105845309120ecc047878b0ac616542118063003a016c0ce816118ca021c3d740b180c60004210856308460914058805b01a60494016c02d01e102c603180010842158c2118245016203f602d80d385d600f417884530a360da2058c42301c6007406680d709d60882031c0630127114c0e340639a7610842118063012602c4119808f01a6193c65483010e4616bc07e8455081d03f621180e101ae13dc35b40d39a76018c0498421084602c41178233011a016c17587ff185618f4391818903a603f401180cd01ae08840db85210c81024e69d80630002158c2118421012616242298455091217642ca864701a602641c084e300b604dc3ff87dc81a716242ec85630dfa08fc06981310431034e1af805a8127057c049847101a5057e210842302be003c0108301038e0bb402d415f8ac6026c0ff8d5a81a7158c2ca80d30136279c6ad40d38c8e158c2ca81cd0705018e000856300c6084c1aa889701a6057c24884230261057e239816c81a734ec03186510846023c0318355112e084c2b181ed000a12340c185951a4e038c2b1815f04f20484129855b01a606e406641ed8166018e69d80630ac610842c4821508a2000409840e181c21d4450640bb98f2016a031c1c700c634ec13d8423112e158c0f6827f092a11c405d803705d614642e940bb80b6172c02d864f0ac606e405d826303c102ee071856301761c8c15081210cde156c06981d5162509fe002871884f7108c0c480710f4e0bac44b856303da1d4c05dc30700b5012605d804884eb02ec3784137817604da04fc0bb013d09ce05d863684e302ec3804131817604c2135c0bb0d1109a605d89f2802f02ec00b426781760fa2132c0bb0c05097605d85c884af02ec133402f817600ba123c0bb0f69091605d87c2848702ec330423f81761f2a11bc0bb0f7108ae05d879c844f02ec27e421781761a2a0fdc0bb1a69029605d80a483e702ec1a341f181761afa0f2c0bb1a65078605d83e0819702ec06541df81762e220e6c0bb0829072605d841a809f02ec02741c78176160a0e0c0bb0e2506e605d867c835302ec34841a7817613e20d2c0bb0391068e05d8378834302ec0fd418f81762f120bec0bb1ad505c605d85b882c302ec64440c1817603020a6c0bb0809014e05d8052829302ec0d1413981763452096c0bb191504ae05d8642824f02ec60d411b8176154a08ac62f034d044e42680fd07420f2a086c64d0cad004e0098015095503e614a874681ef02ec2c540df889a019a05cc0bb080a061403d4075817602e2033c0f700ce1b6403a816100ce05c403a8067052a1414461407580ce063c69d80df083e046c1a681a100ea146439c80f9131213ac43240f982360d340c781a11a76037c20f873900ce141427989b480eb019c4d8850510c5019e08d80f90712063c69d80df083e05f41fa81a10a560074086898d029a244416a807507720a540d6860111821bd42fc8066821b195427f816081f3045409c40df82fa04540c780df0226043407c812d035226ba07cc11b02fa06841c480f9024e0524466412782360e2407c818f02fa044c08680df03420694076812a81f3063c0be811b069a045400280f9034234ec213845902b22884019832707862d52089c0bb031e037c07c81a11a760454213845902b214ac00e812717120534089891100a223040de81af81da06bc50941a9822a03e40c78d3b084e11646b9865e834b03e40c78d3b022a109c22c899f052a35cc45d417d8ab6063c0be801d0a0a1e6a0bec4ff0f2904560c78d3b07ea03e40d084550842108c08a876100ba1dfc3c682410ac20e5414a87490f3214f46b98794822b063c69d8423022a215428284ff132200744c6411582360b540be8289106a046c16a817d031e035469d83f50772181414485c30342014408a81a501da)))) (q (q (ReplayFast.packedGroup 6 0x1c0c08d406d89fe2622007c1030636003a023c049008d019e03384e509e620aa033c82d09fe24f2032c4eb09e6262202dc56b0b22011c293808480b31114033404f889e019a024c44b00cd01061d18066807f059c02440318002270a017c089027d00860448020804f04b42768086804305e42828086803f0e34062400f809e003c571820115cd003e06e87828003007c0448693052218cc0008007803a0222000c01f000206fc04440018112007c119851507ce000c003800f120e056c000819b0322019c192807d016e1fac1ad86090725004e0f78013021e041450981dd1429004e12f81e90d61003e007801f0336081a007c089000e007c2b7802700021a4c2be857f083e313c61b896f04560c1c23f805b005e0f0c0114007801e112c00980210352001a010c01f0156171c09e4007803e003c51f8031000e00845164031803e003c2b78027018e28fc225839d0d6600c436186ff043609ac11e4031801e007c0098a3f0ade009c06380210062007c30e867b08960e7408e837b0dfd00c6007839d004e112c29a8031007e11141ba805a8063007c2b7800f073a009c113867b0062023451f80210c3a18e40fd86b300820a042be830704ba016c2ad80cd0d420f0c0a78905004501062bf81d90261008600f856f001e004c22586b30002163c06c86e9068a341c11e81f3193a094c0324013803e15bc007852f0a26144428a8cf10b260e7401382570042094c121811b00b6004c2f5400f8112007c0078515037d00c62b786b300b1003e0188535001e010405e4065837a15fc09b8123090500c6020801f179a0a42010c1bd0afe088c08a400f803e15bc02080ab0d66009c007802100be0194569830900620bcc02d404181ee113c0fc4029849212ac08d401f803e349c044401f84f201b40448563004e34ec00f841f0fda15fc0148d3b0ac6107c2bf855b000201c400e8d3b004e107c327805b0cfe0102038c2af0f21007e0448d3b003e23142898001012214d2037c1bd03de01fc016c9ff03c62c7200fc0cb01120074002802703ae01b4000801f08ba077c0de82eb024219bc01d80e3164601fc589401f8196022400288c5024a0ae4152802d013601bc28a801f00e23142037c8c50196022400282b9054a01b4092802d0136158c00e802709a603dc03781428197022469d88c50002024611a8685084d01be2c4806f130e30bc68f80ca80db022469d80890ac601b43598127012230f4352853311de0aa2092c0050575024601380890ac604941ce827101221ba42c781270d6619ec00e844b088a07044ca8a22824b009c044856304e202440928001084d049e01380890ac609c404881250c9e0074518878a824b33c40a5825a8123158c13981aa80db09c40364057824e015a036c06d0112158c013812b02960492036c0890ac6007401386c3073a112c51881c100da11040488a588297099c68d412b8112198c0b44125811200743c540cd9012139440340a788ea019a044c0390caa02b2013c8bf004e02b2027cb9f15be080c5d2400182e6003400080c5009e0a54066404f801a1954027814a80030224025800d0012022c0008067069a00ac24e833302be04ac0aa859108be10d4306860f0be217fc2fc862b0a1e0494272835906ae0b2c0968329040a22fc4a580a682ab003400481550115057e006800902be022a044c00d0012022c04481558a460552044c00d114a1454245800d114a14540b083170b2628940448d67066d0586004800d0ad6142a0afcbaf02ab139409640c7874208da045c0c701150456063811482a7031c145413f818e1a7209bc0c70c9104c606384d0825b031c1bb412b818e1912092c0c70ccd03f6063815281f7031c3de40f1818e179a070c0c70d91034e063890e819b031c45940c5818e23f205fc0c70fc502ce06388d08163031c48540a7818e22e2052c0c712e1023e063883e810f031c412402b818e00aa042c273068901ce1ce806680b31bf40fe809a808b009402240558fae046a029c1e500cd011e21f8066806f00f463a402f80520ec420f889d04b20a9c3498563060e00bc029805b07860104112402f803a14d428a802e8053107c00e81d7144600a41d882ad0caa00be0de81208053288c2b18307005e348401481a8805f007429986fb0b1e015415c402d9352149461c40278ac631bc5ce81550b02340c2918259031e07841eb805906fe06e2012c4551ae6003422a81df01dd007e11880bf054a0a7200ac57b06550036016805b004a00b40068d3b003e123423884730842108c0238cdf18f2172c0138015059216bc6938563037621ac01782a1031e30f2017c1210ab619bc0ea8106804b00b400f8d3b0842016c012802118f1009600f847308e2026c057802d1a7612342108423008e016c66f8c79004e009400a85af010e04fc05281bb10d500b669d800d08460bac0178695003e00740728489091a11c423980470002158c04d8073047202cc01b8161010a00040164085803a158c4e1817711d101ce69d800d084600bc34a80e50ac6329c07d8037026d00be69d801f0842108c0068c2b082e0394175822d091a011c000802f011e02146218072810b0214175801d10a5023e04282eb003a039463d80b3047201ce00e8563024a085c693808f004500be69d8423001a1a5400f847108e6026a006cd3b0846) (ReplayFast.packedGroup 6 0x18409a401184da00b2007c01904ee003c4fe81e3188a2c2a007c01904ee0acc622811e8013006428284ff01ae007435b4005803234ec00b82770022007c0078009002a0a4c26b80ff077e15ec1dd80570caa0f0c09c80050052008c009850509fe1e82002c0050031003e00c801f002a34ec00b857b04ee0efc1e183bb001e04a400883af000205941328035033200a426d84dd0a4e07dc01882ad05662ad407b823b0b2a1bbc011851d015e02a40378013069a0d7413e8027016a01aa018c0190242156c01187bf120a039a014c0191a76005c2bd801500220274654401f8032005469d83bb002e15ec018803504ee05f4008816517de0f0c014812100461efc00f4035807a09d2014c0191a76005c2bd80288063006469d80150776005c2bd827702fa00440b28bef077e0f0c0e38d73000a00dc011812100530ab4018401f8032005c13b8d3b0022040400a8bef0af60f0c1dd800f025204842ad8023184224140d080e6802f006401a8015803234ec00a8019003e115c002801f0032115c024857f002234ec349804300960104061868d002e00a416784308097006402180110d2608fa021c0190d26004404c8101013a010200fc0190252003c0218c2101321a4c02a801100960f2c074804118320dfc014801e8097003c04c8011073e01cc40280bb00321f04014404380321a4c02a80110096001402140558022087c24283ca809700640078899053100fe02f8327061a292a007c0191a76004422c800f0d26056401c857b007e02640bd8043847e01060208047064e0c3454b4041865a0c7c1898a8a807f006401f81971a76116401c857b00221a4c0ac800f0086011c196831300822a2a023ca8f16aa2e0c085855b03c607a45e08c451759010e00c8d3b001e00e401f81970af61a4c193830d063e2a5c020c0111832027c1338c79060a007c01481e11a72015201fc01900721a4c09d8180805300a401f8041064e01a4517404197ee10cc5b7403f865a0c7c031402980520cb418f8a928073349c00c402997f60c9c552400f8876006469d83c3077611640088693007215ec014800f0a3212842b9819900e223a408d8149034e0922007c0190052011c69d8459007215ec1e1875b0776015c01f807506c201e40d081450082032408d899702421334282800f09fe304a020c33f002216a404b81490df100fe00c8d3b000211641dd80390af6015c02386930a3a09a403b81f08053006469d80390af600440208019008600fc69d80390af60eec349817d008e116402b80a10cba1b940144047803200e469d83c308b20acc0174029803234ec5e384d7007215ec34983bb034600a2021c0191a7600e42bd83bb0d2605f40088bef08b205641e182ad055e01ec0118121096a00da01fc0191a7600e42bd83bb0d2600445f7845902b2010c0be803e808700640088041896201f201fc03f00ce0c4c5308a89049e288201fca1d14ba2a1c12780668073006401ac011173a2fbc0ce402f828e01ec1a9402b81be3132013c04900b1007e03980468033070c00c80750159006604180fb015a00d401383cd010e120401c80830002028c00c84290512007c015805308c210dc0e7828301660a8c5f8402b80020212013c02f015a020c0448083051200ac01f8087038602c400080350902007c07080c5004e00e40258595054a18d428f82b71396010c020805b01162edc6b985c5159d016e16d808c80832f34020804f00b5023619983570bee143201fc0870162000401a8481003e031422f80a7007e00aa044c28901a501663398058810f020c07d843b0106000414480ad010b146466b4035815a021401a8134810b0a24041c001014a1414047403f866600fa03fcd2b141900460ab8011015901a654f84331549007e09a801f02f1017e5bb8a4902162d2a021c05f09e100fe16a8c8519720d5a01ac0250385008623686b48013146407940038042000c01a80090042000c034403581ae141401d402188aa061424a800d019e06146538021015e280a010c0cf000200fc0108185194e115404284550d7206140a086a1084219d447f8025194e0ab413b857b029a00d402184d90242337c011404383ae063c0f0854d048e118a01ac1bd006a145c041403f80020614012823b0571008601280ac800711440018185092a04a406780a30006061456284510282030c01980eb0796181c0214003800604a432a80fc8007114400184950252028c067803f00fe03c4562845102fe02240898021010e0e2c08840218252033c01f807f0126054c14a8020811305fc09480030146033c01f807f01e22b145e6810102120eec088838b010e076c0774087818a034405f4085857603dc057820f0a8501fe0948ac508a206140a080c30319000e239803f0252033c562800301461694084848d161d000e01f80cf054608742b78129158a028c3db826f03a6132c0e48003030e2c3a01fc03f025206140e1403f88a21254067812909322b1403f85a504c200fc03280ef094204b203fc0cf0252028c562845100fe11942a48551048e00cc0428107064234fa042c10f020a286c1858a1c80ff033c56286070252028c0198043865a0c4c021407d84120eec08d8003032a288c1048003032a0eec0be83c308b22fbc17182e90afe10ec00b84b5000a008c0a38cdb024101c62b284a1070e)) (q (ReplayFast.packedGroup 5 0x640098001001e0354015802702c6003432a801d025d004e002800d0caa0462006c00f0032005401c827700020a1400686050bc617ec0158027002a0004002824100522404009824b002e26e2014c019004e000400686050bc60a542fd802b002a00e413b8005005e005c45b85190052075c0164017802a000406a85b5051206b40e58d730a321c8c0278397002e25aa017c02700560014017805105aa0e241758a8e805f0054002899909fe009a016c02d038a2672016c02700a20e24530400d8056003400a8001000a09544ab402b8056000400a8952805719540268000804f00544c48655132d00562828015000a208c000401f8002001408640158002005406a800e802b00041448297002a003c00f8505004d00a600c803904ee001439c40278052009c3d68075106100a602287ac804f009c28c838d0052014c3d640298a32000445583970c0217ec30285f90bc616d400b81ad097e1c8c169835710ed009e00c803904ee209a00fc0010512141427b8838802f00042da849b0abd00560008295051214143fe400f82ea0002006c2890001002e00c80051a76039417587ff005e00740e8811f1311000600c8001000a34ec00684268003006469d8421026a002c1c78001001e144c28b806d1235003e00c80011a76108409a800b0712001402e80db003a145417588f9102a06f4443815d00a218b2000c001003234ec210813500160e3c02e8005031626244848051002a246c00785730bea0ed4015400f803234ec21081350016062c30285c30ae6006469d8421026a002c1c7805d07ea00140074015803234ec210813500160e3c036400f8bea1f4c0b781168017006469d800b07c60f6c349800f09fe1414000801512360e1c27a400f80321a4c69d800b07c60f6c000801513120e1c27a801680170064005801d0caa265c27f812e8017003c002800b003e13fc282891b121215cc16a88fa8017006469d8421026a002c0b583f50ace15fc0078015090e18642f786170bfa0acc349805d004e014427f8505066229e4547891b05ee079c3388519049a2932013c0191a7600141fa88171312252c00b804f1ae6297a005c0190ace017400280330016007400a84a1018220ca005c0190d26003c02e80330046074469d8421026a001433f800b0082011c1ee81eb003d008e0028942803f001440b82d905aa20742b98814801f0174011801f056605ac00280e3004e0144004800f02a1009e00c805d1a761084011801f010209dc00280e30ace00ec4078b3300fe2bf412783d902722caa011c00501c6044200fc00501c600cc02e401789ee141440e401580ca247c282881e8027) (q (ReplayFast.packedGroup 4 0x1d7c00040058032000c00a8005003a04ca002c003004e000400281b30c51001600581bd000a000c071802700120c7c592400b837a0014005800d012a006401c80050006038c013827700120744008400d800a000c071802700122c8a005c0030b4e0002001c019004e00e413b8001000a0034682802508aa06140ac801300a2000c00e89e905d606f40058a1b00be06d407681f48017006401c800d004a000c00e81bd13d2009c0098051001e115413b8d0502b2000416a82d904a224bc00b897880070064006802700260144007803908aa09dc6828159004a00540008003003606f400582d9127e23240d789aa802f03b4509400b803200e400680251a76000c00d81bd08aa02e4013801304ee34140ac8185002a000402f84ff01e9000e00c800d004e004c028800f0072115413b8d0502b206140a68003002a0014005801705aa281c2d787770081005e0068025002a1a640004013801a009400a80010e9a006401c800d004a000c682802704ee001400e89e905d606f43568021164629242d780230636078c3bb81d11725003e00680250002001407c8019001a0094007801d003e00e40de89e9000a0bac22a82771a0a05640c28003004e014401f89ff0b5e1dda007c00d004a0054000800511e5003600c800d00ea27a400a81ca801b) (ReplayFast.packedGroup 1 0x1400084ff0005001600380050a0a000a000c00106b5001600083fe800720bc000c0050caa000414b80150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18990 : (runProg 6 (evenMask 217) (s18990,get4 s18990 0) p18990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h68 h76 h84 h87 h90 h93 h100 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18990 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5063 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R Z6735 u68 68),Z1077,Z1077⟩,⟨Z2249,(R Z7824 u104 104),Z2249,Z2249⟩,Z3712⟩,⟨⟨Z295,(R Z5193 u90 90),Z295,Z295⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z6843 u28 28) u68 68) u104 104),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2454,Z4112⟩,⟨⟨(R Z544 u76 76),(R Z5375 u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1813 u100 100),(R Z7058 u28 28),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u52 (R u36 Z2683 36) 52),Z4610⟩,⟨⟨Z798,Z5736,Z798,Z798⟩,⟨(R u71 Z2022 71),(R Z7449 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3120 u128 128),(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R (R Z6759 u68 68) u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2274,Z3778⟩,⟨⟨(R u7 Z338 7),(R Z5228 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1579 u63 63),(R Z6871 u68 68),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2535 121),(R Z4180 u84 84)⟩,⟨⟨Z625,(R Z5410 u90 90),Z625,Z625⟩,⟨(R u36 Z1831 36),Z7084,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2826,(R Z4716 u117 117)⟩,⟨⟨(R u65 Z849 65),Z5791,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2119 121),(R Z7512 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355,(R Z4891 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z5120 u84 84),Z88,Z88⟩,⟨(R u57 Z1239 57),(R Z6794 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2344 u125 125),Z3875⟩,⟨⟨(R u65 Z422 65),Z5286,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1692 65),Z6910,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613,(R Z4294 u90 90)⟩,⟨⟨(R Z701 u94 94),(R Z5510 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1902,Z7194,Z1902,Z1902⟩,(R u121 Z2951 121),(R (R Z4763 u76 76) u84 84)⟩,⟨⟨(R Z915 u90 90),Z5855,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2175,(R Z7607 u104 104),Z2175,Z2175⟩,Z3428,Z4931⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5163 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1377,(R (R Z6813 u68 68) u104 104),Z1377,Z1377⟩,Z2402,(R Z4022 u76 76)⟩,⟨⟨(R Z488 u76 76),(R (R Z5337 u90 90) u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1746,Z6964,Z1746,Z1746⟩,(R u52 Z2667 52),Z4446⟩,⟨⟨(R u71 Z745 71),(R Z5566 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1969,Z7300,Z1969,Z1969⟩,(R u57 Z3034 57),(R Z4805 u76 76)⟩,⟨⟨(R u52 Z977 52),Z6614,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2223,(R (R Z7743 u28 28) u104 104),Z2223,Z2223⟩,Z3569,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5068 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R Z6741 u68 68),Z1105,Z1105⟩,(R u36 Z2253 36),Z3733⟩,⟨⟨(R u71 Z318 71),(R Z5198 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z6851 u68 68) u104 104),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2481,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z550,(R Z5379 u90 90),Z550,Z550⟩,⟨Z1817,Z7064,Z1817,Z1817⟩,(R u52 Z2688 52),Z4650⟩,⟨⟨(R Z805 u76 76),Z5758,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z2041 36),Z7471,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u126 Z3207 126),(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5094 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),(R Z6771 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2291 u76 76),Z3801⟩,⟨⟨(R u7 Z343 7),Z5241,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1600 u87 87) u93 93),Z6889,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u121 Z2548 121),Z4204⟩,⟨⟨(R Z650 u93 93),(R Z5424 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z7097 u28 28),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R (R Z2874 u87 87) u117 117),(R Z4746 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5800,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2126 121),(R Z7528 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3375,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5138 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6798 u68 68),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u126 Z2377 126),(R Z3974 u76 76)⟩,⟨⟨(R u65 Z430 65),Z5300,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1700 65),Z6925,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2651,(R Z4308 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5515 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1922 u117 117),Z7204,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2956 121),(R Z4776 u76 76)⟩,⟨⟨Z938,(R (R Z5990 u28 28) u68 68),Z938,Z938⟩,⟨Z2186,Z7622,Z2186,Z2186⟩,Z3469,(R Z4939 u90 90)⟩⟩,⟨⟨⟨Z268,(R Z5170 u84 84),Z268,Z268⟩,⟨Z1386,(R Z6818 u68 68),Z1386,Z1386⟩,Z2429,(R Z4038 u76 76)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5344 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1758,(R Z6993 u28 28),Z1758,Z1758⟩,(R u52 Z2671 52),Z4464⟩,⟨⟨(R u71 Z751 71),(R Z5575 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1974 u104 104),Z7309,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z3048 121),(R (R Z4821 u76 76) u93 93)⟩,⟨⟨(R u52 Z986 52),(R Z6715 u68 68),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2236,(R Z7753 u28 28),Z2236,Z2236⟩,Z3611,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1121,(R Z6745 u68 68),Z1121,Z1121⟩,(R u36 Z2257 36),Z3752⟩,⟨⟨(R u71 Z324 71),(R (R Z5204 u90 90) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6859 u68 68),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2501 u104 104) u128 128),(R Z4140 u84 84)⟩,⟨⟨Z561,(R Z5391 u90 90),Z561,Z561⟩,⟨(R u36 Z1823 36),Z7073,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u126 Z2809 126),(R Z4680 u117 117)⟩,⟨⟨(R Z809 u76 76),Z5765,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z2048 36),Z7492,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5104 u84 84) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1223,(R Z6779 u68 68),Z1223,Z1223⟩,Z2295,Z3833⟩,⟨⟨(R u71 Z368 71),Z5265,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1640,Z6894,Z1640,Z1640⟩,Z2592,(R Z4256 u90 90)⟩,⟨⟨Z654,Z5462,Z654,Z654⟩,⟨(R u36 Z1840 36),(R Z7133 u28 28),(R u36 Z1840 36),(R u36 Z1840 36)⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z877,Z5825,Z877,Z877⟩,⟨Z2151,Z7571,Z2151,Z2151⟩,Z3386,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5146 u84 84),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1364 u28 28),(R Z6805 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2386 126),(R Z3984 u76 76)⟩,⟨⟨Z452,(R Z5325 u90 90),Z452,Z452⟩,⟨Z1706,(R Z6936 u28 28),Z1706,Z1706⟩,Z2657,Z4352⟩,⟨⟨(R u7 Z720 7),(R Z5534 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1928,(R (R Z7252 u28 28) u104 104),Z1928,Z1928⟩,(R u121 Z2963 121),(R (R (R Z4785 u76 76) u90 90) u93 93)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z6178,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2198,Z7663,Z2198,Z2198⟩,Z3500,(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨Z287,(R Z5178 u84 84),Z287,Z287⟩,⟨Z1391,(R Z6826 u68 68),Z1391,Z1391⟩,(R u127 Z2435 127),(R Z4058 u90 90)⟩,⟨⟨Z515,(R Z5349 u90 90),Z515,Z515⟩,⟨(R Z1762 u100 100),Z7016,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u52 Z2675 52),Z4570⟩,⟨⟨Z774,(R Z5584 u93 93),Z774,Z774⟩,⟨(R u7 Z1990 7),(R Z7378 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3058 121),(R Z4849 u76 76)⟩,⟨⟨Z1046,(R Z6719 u68 68),Z1046,Z1046⟩,⟨Z2240,(R Z7787 u104 104),Z2240,Z2240⟩,Z3661,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5080 u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1127 u94 94),(R (R Z6754 u28 28) u68 68),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2261,Z3760⟩,⟨⟨(R u71 Z331 71),(R Z5222 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6865 u68 68),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R Z2506 u104 104) u128 128),(R Z4168 u84 84)⟩,⟨⟨Z599,(R Z5400 u90 90),Z599,Z599⟩,⟨(R u36 Z1827 36),(R Z7077 u104 104),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u126 Z2816 126),Z4700⟩,⟨⟨(R u65 Z840 65),Z5776,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2095 57),Z7498,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5109 u84 84) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z6786 u68 68),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,Z2322,Z3861⟩,⟨⟨(R u1 Z398 1),Z5275,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6902,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2608 u116 116),(R Z4276 u90 90)⟩,⟨⟨Z680,Z5486,Z680,Z680⟩,⟨Z1894,(R Z7153 u104 104),Z1894,Z1894⟩,(R u57 Z2946 57),(R (R Z4758 u76 76) u84 84)⟩,⟨⟨Z909,Z5840,Z909,Z909⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7590 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3415,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5151 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1372,(R Z6809 u68 68),Z1372,Z1372⟩,(R u126 Z2393 126),(R Z4006 u76 76)⟩,⟨⟨Z462,(R (R Z5332 u90 90) u93 93),Z462,Z462⟩,⟨(R u36 Z1726 36),Z6942,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2661 u116 116),(R Z4404 u93 93)⟩,⟨⟨(R u71 Z736 71),(R Z5551 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7273 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨Z971,(R Z6362 u28 28),Z971,Z971⟩,⟨Z2217,Z7698,Z2217,Z2217⟩,Z3519,(R Z4971 u93 93)⟩⟩,⟨⟨⟨Z291,(R Z5184 u84 84),Z291,Z291⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z6834 u68 68) u104 104),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u127 Z2443 127),Z4082⟩,⟨⟨Z538,(R Z5367 u90 90),Z538,Z538⟩,⟨(R u36 Z1773 36),(R Z7043 u28 28),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u52 Z2679 52),Z4598⟩,⟨⟨Z783,Z5719,Z783,Z783⟩,⟨(R u71 Z2016 71),Z7404,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4854 u76 76)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z6731 u68 68),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2245,(R Z7808 u104 104),Z2245,Z2245⟩,Z3675,(R (R Z5057 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5065 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,(R Z6737 u68 68),Z1079,Z1079⟩,(R u36 Z2250 36),Z3713⟩,⟨⟨Z296,(R (R Z5194 u90 90) u93 93),Z296,Z296⟩,⟨(R u30 Z1450 30),(R (R Z6844 u28 28) u68 68),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2463,Z4116⟩,⟨⟨Z545,(R Z5376 u90 90),Z545,Z545⟩,⟨(R Z1814 u100 100),Z7061,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u52 Z2684 52),Z4614⟩,⟨⟨Z799,Z5741,Z799,Z799⟩,⟨(R u71 Z2023 71),(R Z7463 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3123 u116 116) u128 128),(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5085 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R Z6764 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2280,Z3780⟩,⟨⟨(R u7 Z339 7),(R Z5229 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u127 Z1586 127),(R (R Z6874 u68 68) u104 104),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u121 Z2541 121),(R Z4184 u84 84)⟩,⟨⟨(R Z646 u93 93),(R (R Z5412 u90 90) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z7087,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R u127 Z2856 127),Z4724⟩,⟨⟨(R u65 Z851 65),Z5793,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2121 121),Z7513,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3357,(R (R Z4894 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5121 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1248 57),(R Z6795 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2345 u125 125),Z3881⟩,⟨⟨(R u65 Z424 65),Z5289,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),Z6918,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2619 52),(R Z4296 u90 90)⟩,⟨⟨(R Z702 u94 94),(R Z5511 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1919,Z7195,Z1919,Z1919⟩,(R u121 Z2952 121),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5860,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2177,Z7612,Z2177,Z2177⟩,Z3439,Z4934⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5166 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1378,(R Z6814 u68 68),Z1378,Z1378⟩,Z2406,(R Z4026 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5338 u90 90) u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1755,Z6975,Z1755,Z1755⟩,(R u52 Z2668 52),Z4448⟩,⟨⟨(R u71 Z746 71),(R Z5567 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1971 u104 104),Z7301,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4813 u76 76) u93 93)⟩,⟨⟨(R u52 Z980 52),(R Z6634 u104 104),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2224,(R (R Z7749 u28 28) u104 104),Z2224,Z2224⟩,Z3570,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5070 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,(R Z6742 u68 68),Z1108,Z1108⟩,Z2254,Z3735⟩,⟨⟨(R u71 Z319 71),(R Z5200 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6856 u68 68),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2484,(R Z4130 u84 84)⟩,⟨⟨Z551,(R Z5380 u90 90),Z551,Z551⟩,⟨(R u36 Z1819 36),Z7069,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2735,Z4654⟩,⟨⟨(R Z806 u76 76),Z5759,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z2042 36),Z7489,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4866 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z5096 u84 84),Z35,Z35⟩,⟨Z1195,(R Z6772 u68 68),Z1195,Z1195⟩,(R (R Z2292 u76 76) u100 100),Z3806⟩,⟨⟨(R u7 Z344 7),Z5245,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1606,Z6890,Z1606,Z1606⟩,(R Z2556 u117 117),Z4232⟩,⟨⟨(R Z651 u93 93),(R Z5428 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u36 Z1836 36),(R Z7102 u104 104),(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2878,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z859,Z5804,Z859,Z859⟩,⟨(R u121 Z2128 121),Z7540,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5140 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6799 u68 68),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u126 Z2380 126),(R Z3976 u76 76)⟩,⟨⟨(R u65 Z431 65),Z5301,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1701 65),Z6926,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2652,(R Z4316 u93 93)⟩,⟨⟨(R u7 Z714 7),(R (R Z5517 u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1923 u117 117),Z7207,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2957 121),(R Z4778 u76 76)⟩,⟨⟨Z940,(R Z5998 u68 68),Z940,Z940⟩,⟨Z2187,Z7636,Z2187,Z2187⟩,Z3470,(R Z4944 u90 90)⟩⟩,⟨⟨⟨Z269,(R Z5172 u84 84),Z269,Z269⟩,⟨Z1388,(R (R Z6819 u28 28) u68 68),Z1388,Z1388⟩,(R u127 Z2430 127),(R Z4042 u76 76)⟩,⟨⟨Z500,(R Z5345 u90 90),Z500,Z500⟩,⟨(R Z1759 u100 100),(R Z6995 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u52 (R u36 Z2672 36) 52),Z4548⟩,⟨⟨Z758,(R Z5578 u93 93),Z758,Z758⟩,⟨Z1975,Z7325,Z1975,Z1975⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4823 u76 76) u93 93)⟩,⟨⟨(R u52 Z989 52),(R Z6716 u68 68),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2237,(R (R Z7754 u28 28) u104 104),Z2237,Z2237⟩,Z3620,(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5075 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1123 u94 94),(R Z6750 u68 68),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2258,Z3756⟩,⟨⟨(R u71 Z326 71),(R Z5205 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6860 u68 68),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R Z2503 u128 128),(R Z4150 u84 84)⟩,⟨⟨Z564,(R Z5394 u90 90),Z564,Z564⟩,⟨(R u52 (R u36 Z1824 36) 52),Z7074,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u126 Z2812 126),Z4688⟩,⟨⟨(R Z810 u76 76),Z5766,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2083,Z7494,Z2083,Z2083⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5105 u84 84) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1224,(R Z6780 u68 68),Z1224,Z1224⟩,Z2310,Z3840⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z5266,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1649,Z6895,Z1649,Z1649⟩,Z2596,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z657,Z5479,Z657,Z657⟩,⟨Z1879,(R Z7140 u104 104),Z1879,Z1879⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨Z879,(R Z5828 u117 117),Z879,Z879⟩,⟨(R (R Z2157 u46 46) u58 58),Z7577,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3388,(R Z4914 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z5148 u84 84),Z162,Z162⟩,⟨Z1368,(R Z6806 u68 68),Z1368,Z1368⟩,(R u126 Z2388 126),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z453,(R (R Z5327 u90 90) u93 93),Z453,Z453⟩,⟨Z1712,Z6937,Z1712,Z1712⟩,Z2658,Z4364⟩,⟨⟨(R u7 Z722 7),(R Z5539 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,(R Z7253 u28 28),Z1931,Z1931⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4786 u76 76) u90 90)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z6194 u28 28),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2207,Z7669,Z2207,Z2207⟩,Z3501,(R Z4949 u90 90)⟩⟩,⟨⟨⟨Z288,(R Z5180 u84 84),Z288,Z288⟩,⟨Z1392,(R (R Z6829 u28 28) u68 68),Z1392,Z1392⟩,(R u127 Z2437 127),(R Z4060 u90 90)⟩,⟨⟨Z519,(R Z5350 u90 90),Z519,Z519⟩,⟨Z1763,Z7019,Z1763,Z1763⟩,(R u52 (R u36 Z2676 36) 52),Z4582⟩,⟨⟨Z777,Z5636,Z777,Z777⟩,⟨(R u7 Z1992 7),Z7398,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3059 121),(R Z4850 u76 76)⟩,⟨⟨Z1047,(R Z6720 u68 68),Z1047,Z1047⟩,⟨Z2241,(R Z7798 u104 104),Z2241,Z2241⟩,Z3663,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5081 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1128 u94 94),(R Z6756 u68 68),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u36 Z2262 36),Z3762⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5224 u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1553,(R Z6866 u68 68),Z1553,Z1553⟩,Z2507,(R Z4170 u84 84)⟩,⟨⟨Z609,(R Z5405 u90 90),Z609,Z609⟩,⟨(R u52 (R u36 Z1828 36) 52),Z7078,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u126 Z2818 126),Z4702⟩,⟨⟨(R u65 Z843 65),Z5777,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2112 121),Z7500,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3351,(R Z4880 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5110 u84 84) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z6787 u68 68),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,Z2332,Z3863⟩,⟨⟨(R u65 Z415 65),Z5277,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6903,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2610 u116 116),(R Z4284 u90 90)⟩,⟨⟨Z693,Z5492,Z693,Z693⟩,⟨Z1895,Z7154,Z1895,Z1895⟩,(R u57 Z2947 57),(R (R Z4760 u76 76) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5845,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2164,(R (R Z7592 u28 28) u104 104),Z2164,Z2164⟩,Z3422,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5152 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1373,(R Z6810 u68 68),Z1373,Z1373⟩,(R u126 Z2394 126),(R Z4010 u76 76)⟩,⟨⟨Z473,(R (R Z5333 u90 90) u93 93),Z473,Z473⟩,⟨Z1729,Z6943,Z1729,Z1729⟩,(R Z2662 u116 116),(R Z4412 u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z5560 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7275,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3018,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨Z973,(R Z6554 u28 28),Z973,Z973⟩,⟨Z2219,(R Z7713 u104 104),Z2219,Z2219⟩,Z3524,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨Z292,(R Z5185 u84 84),Z292,Z292⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6840 u28 28) u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u127 Z2444 127),Z4084⟩,⟨⟨(R Z540 u76 76),(R Z5370 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1791,Z7044,Z1791,Z1791⟩,(R u52 (R u36 Z2680 36) 52),Z4600⟩,⟨⟨Z787,Z5720,Z787,Z787⟩,⟨(R u71 Z2018 71),Z7416,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3107,(R Z4857 u76 76)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6732 u68 68),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2246,(R Z7809 u104 104),Z2246,Z2246⟩,Z3707,(R Z5058 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5066 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,(R (R Z6738 u28 28) u68 68),Z1082,Z1082⟩,(R u36 Z2251 36),Z3715⟩,⟨⟨Z298,(R Z5195 u90 90),Z298,Z298⟩,⟨Z1461,(R (R Z6847 u28 28) u68 68),Z1461,Z1461⟩,(R (R Z2475 u46 46) u64 64),(R Z4124 u84 84)⟩,⟨⟨Z547,(R Z5377 u90 90),Z547,Z547⟩,⟨(R Z1815 u100 100),Z7062,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u52 (R u36 Z2685 36) 52),Z4616⟩,⟨⟨Z800,Z5750,Z800,Z800⟩,⟨(R u36 Z2035 36),Z7468,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u126 Z3204 126),(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5086 u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z6766 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2289 u100 100),Z3782⟩,⟨⟨(R u7 Z340 7),(R Z5232 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u127 Z1589 127),(R (R Z6875 u68 68) u104 104),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u121 Z2542 121),(R Z4192 u90 90)⟩,⟨⟨Z647,(R Z5415 u90 90),Z647,Z647⟩,⟨(R u36 Z1833 36),(R Z7090 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u127 Z2859 127),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R u65 Z853 65),Z5794,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2123 121),Z7515,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3372,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5124 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z6796 u28 28) u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2346 u125 125),(R Z3903 u84 84)⟩,⟨⟨(R u65 Z427 65),Z5292,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1695 65),Z6920,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2620 52),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R Z703 u94 94),(R Z5513 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1920 u117 117),(R Z7197 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2953 121),(R (R Z4770 u76 76) u93 93)⟩,⟨⟨Z926,Z5866,Z926,Z926⟩,⟨Z2183,(R Z7613 u104 104),Z2183,Z2183⟩,Z3443,Z4935⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5167 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1379,(R Z6815 u68 68),Z1379,Z1379⟩,(R Z2427 u63 63),(R Z4030 u76 76)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5341 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1756,Z6976,Z1756,Z1756⟩,(R u52 (R u36 Z2669 36) 52),Z4450⟩,⟨⟨(R u71 Z748 71),(R Z5569 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1972 u104 104),Z7303,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z3046 121),(R (R Z4819 u76 76) u93 93)⟩,⟨⟨Z982,(R Z6674 u104 104),Z982,Z982⟩,⟨Z2225,(R Z7750 u28 28),Z2225,Z2225⟩,Z3572,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5071 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R (R Z6743 u68 68) u104 104),Z1114,Z1114⟩,Z2255,Z3737⟩,⟨⟨(R u71 Z320 71),(R Z5201 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6857 u68 68),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2487,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨Z555,(R Z5382 u90 90),Z555,Z555⟩,⟨(R u52 (R u36 Z1821 36) 52),Z7070,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R (R Z2740 u54 54) u61 61),Z4666⟩,⟨⟨(R Z807 u76 76),Z5762,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z2044,Z7490,Z2044,Z2044⟩,(R u127 Z3254 127),(R Z4868 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5097 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1205,(R Z6773 u68 68),Z1205,Z1205⟩,(R (R Z2293 u76 76) u100 100),Z3823⟩,⟨⟨(R u71 Z362 71),Z5260,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1637,(R Z6891 u28 28),Z1637,Z1637⟩,Z2560,Z4244⟩,⟨⟨Z652,(R Z5429 u93 93),Z652,Z652⟩,⟨(R u52 (R u36 Z1837 36) 52),Z7107,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,Z2908,(R Z4748 u76 76)⟩,⟨⟨Z864,(R Z5807 u117 117),Z864,Z864⟩,⟨Z2131,(R Z7541 u104 104),Z2131,Z2131⟩,Z3384,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5142 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,(R (R Z6801 u68 68) u104 104),Z1341,Z1341⟩,(R u126 Z2382 126),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z436,(R Z5319 u90 90),Z436,Z436⟩,⟨(R u65 Z1703 65),Z6928,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655,Z4318⟩,⟨⟨(R u7 Z716 7),(R Z5518 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1924,Z7208,Z1924,Z1924⟩,(R u121 Z2961 121),(R Z4781 u76 76)⟩,⟨⟨Z943,(R Z6002 u68 68),Z943,Z943⟩,⟨Z2189,Z7637,Z2189,Z2189⟩,Z3471,(R Z4946 u90 90)⟩⟩,⟨⟨⟨Z270,(R Z5173 u84 84),Z270,Z270⟩,⟨Z1389,(R Z6822 u68 68),Z1389,Z1389⟩,Z2431,(R Z4052 u84 84)⟩,⟨⟨Z503,(R Z5346 u90 90),Z503,Z503⟩,⟨(R Z1760 u100 100),(R (R Z6996 u28 28) u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u52 Z2673 52),Z4554⟩,⟨⟨Z770,(R Z5579 u93 93),Z770,Z770⟩,⟨(R Z1976 u104 104),(R (R Z7357 u28 28) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u127 (R u121 Z3056 121) 127),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨Z1032,(R Z6717 u68 68),Z1032,Z1032⟩,⟨Z2238,(R (R Z7759 u28 28) u104 104),Z2238,Z2238⟩,Z3647,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5077 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1124 u94 94),(R Z6751 u68 68),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u36 Z2259 36),Z3758⟩,⟨⟨(R u71 Z327 71),(R Z5206 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6863 u68 68),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2504 u104 104) u128 128),(R Z4154 u84 84)⟩,⟨⟨(R Z570 u28 28),(R Z5395 u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u36 Z1825 36),Z7075,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 Z2813 126),(R Z4696 u117 117)⟩,⟨⟨(R u1 Z817 1),Z5771,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2086 57),Z7495,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5107 u84 84) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1228,(R (R Z6783 u28 28) u68 68),Z1228,Z1228⟩,(R (R Z2316 u46 46) u61 61),Z3854⟩,⟨⟨Z387,Z5271,Z387,Z387⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6896 u104 104),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2605,(R Z4272 u90 90)⟩,⟨⟨Z663,Z5482,Z663,Z663⟩,⟨Z1885,(R Z7147 u104 104),Z1885,Z1885⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨Z882,Z5829,Z882,Z882⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7578 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3412,(R Z4915 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5149 u84 84),Z194,Z194⟩,⟨Z1369,(R Z6807 u68 68),Z1369,Z1369⟩,(R u126 Z2390 126),(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z456,(R (R Z5329 u90 90) u93 93),Z456,Z456⟩,⟨(R u36 Z1723 36),Z6939,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2659,(R Z4372 u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z5544 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1937,(R Z7267 u104 104),Z1937,Z1937⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4791 u76 76) u90 90)⟩,⟨⟨(R Z967 u84 84),Z6294,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2212,Z7672,Z2212,Z2212⟩,Z3505,(R Z4950 u90 90)⟩⟩,⟨⟨⟨Z289,(R Z5181 u84 84),Z289,Z289⟩,⟨Z1393,(R Z6832 u68 68),Z1393,Z1393⟩,(R u127 Z2439 127),(R Z4068 u93 93)⟩,⟨⟨Z531,(R Z5363 u90 90),Z531,Z531⟩,⟨(R Z1764 u100 100),Z7039,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u52 Z2677 52),Z4584⟩,⟨⟨Z779,Z5709,Z779,Z779⟩,⟨(R u7 Z1993 7),(R Z7401 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3060 121),(R Z4851 u76 76)⟩,⟨⟨Z1049,(R Z6724 u68 68),Z1049,Z1049⟩,⟨Z2242,Z7799,Z2242,Z2242⟩,Z3668,(R Z5052 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5082 u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1135 7),(R Z6757 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2269,Z3763⟩,⟨⟨(R u7 Z335 7),(R Z5225 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1558,(R Z6868 u68 68),Z1558,Z1558⟩,(R u57 Z2512 57),(R Z4172 u84 84)⟩,⟨⟨Z615,(R Z5406 u90 90),Z615,Z615⟩,⟨(R u36 Z1829 36),Z7082,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2821 u117 117),Z4704⟩,⟨⟨(R u65 Z845 65),Z5780,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2115 121),Z7503,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3352,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5112 u84 84) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1232 u87 87),(R (R Z6788 u68 68) u104 104),(R Z1232 u87 87),(R Z1232 u87 87)⟩,Z2334,Z3866⟩,⟨⟨(R u65 Z418 65),Z5279,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1672 1),Z6905,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2611,(R Z4288 u90 90)⟩,⟨⟨Z696,Z5494,Z696,Z696⟩,⟨Z1898,(R Z7158 u104 104),Z1898,Z1898⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5850,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2171,(R Z7593 u28 28),Z2171,Z2171⟩,Z3425,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5158 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,(R Z6811 u68 68),Z1375,Z1375⟩,Z2396,(R Z4012 u76 76)⟩,⟨⟨Z484,(R (R Z5334 u90 90) u93 93),Z484,Z484⟩,⟨Z1743,Z6946,Z1743,Z1743⟩,(R Z2663 u116 116),(R Z4416 u93 93)⟩,⟨⟨(R u71 Z740 71),(R Z5563 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1956,Z7295,Z1956,Z1956⟩,(R u57 Z3020 57),(R (R Z4796 u76 76) u90 90)⟩,⟨⟨(R u52 Z974 52),Z6602,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2220,(R Z7741 u28 28),Z2220,Z2220⟩,Z3550,(R Z4976 u93 93)⟩⟩,⟨⟨⟨Z293,(R (R Z5187 u84 84) u117 117),Z293,Z293⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z6841 u28 28) u68 68),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u127 Z2446 127),Z4096⟩,⟨⟨(R Z541 u76 76),(R Z5371 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1805,(R Z7048 u104 104),Z1805,Z1805⟩,(R u52 Z2681 52),Z4602⟩,⟨⟨Z788,Z5726,Z788,Z788⟩,⟨(R u71 Z2019 71),(R Z7418 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3118 u116 116) u128 128),(R Z4859 u76 76)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z6733 u68 68),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u36 Z2247 36),Z7822,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3708,(R (R Z5059 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5067 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1088,(R Z6740 u68 68),Z1088,Z1088⟩,Z2252,Z3716⟩,⟨⟨(R u7 Z317 7),(R Z5197 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z6849 u68 68),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z548,(R (R Z5378 u90 90) u117 117),Z548,Z548⟩,⟨(R Z1816 u100 100),(R Z7063 u104 104),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u52 (R u36 Z2686 36) 52),Z4644⟩,⟨⟨Z804,Z5754,Z804,Z804⟩,⟨(R u36 Z2036 36),(R Z7469 u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u126 Z3205 126),(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5088 u84 84) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R Z6767 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2290 u76 76) u100 100),Z3799⟩,⟨⟨(R u7 Z342 7),(R Z5233 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u127 Z1598 127),Z6887,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u121 Z2547 121),(R Z4200 u93 93)⟩,⟨⟨(R Z649 u93 93),(R Z5423 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z7096,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u127 Z2868 127),(R Z4745 u76 76)⟩,⟨⟨(R u65 Z854 65),Z5799,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2125 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3373,(R Z4901 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5125 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),(R Z6797 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2347 u125 125),Z3947⟩,⟨⟨(R u65 Z428 65),Z5296,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1698 65),(R Z6922 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 Z2623 52),(R Z4304 u90 90)⟩,⟨⟨(R Z704 u94 94),(R Z5514 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1921 u117 117),Z7203,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2955 121),(R Z4774 u76 76)⟩,⟨⟨Z935,(R Z5974 u68 68),Z935,Z935⟩,⟨Z2185,Z7617,Z2185,Z2185⟩,Z3446,(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5169 u84 84),Z247,Z247⟩,⟨Z1385,(R Z6817 u68 68),Z1385,Z1385⟩,Z2428,(R Z4032 u76 76)⟩,⟨⟨(R Z491 u90 90),(R Z5342 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1757,Z6985,Z1757,Z1757⟩,(R u52 Z2670 52),Z4452⟩,⟨⟨(R u71 Z749 71),(R Z5570 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1973 u104 104),Z7308,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z3047 121),(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R u52 Z983 52),(R Z6713 u68 68),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2228,(R Z7751 u28 28),Z2228,Z2228⟩,Z3608,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5073 u84 84) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1118,(R Z6744 u68 68),Z1118,Z1118⟩,(R u36 Z2256 36),Z3738⟩,⟨⟨(R u71 Z322 71),(R Z5202 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z6858 u68 68) u104 104),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2493,(R Z4138 u84 84)⟩,⟨⟨Z557,(R Z5388 u90 90),Z557,Z557⟩,⟨(R u36 Z1822 36),(R Z7072 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2744 u54 54) u61 61),Z4676⟩,⟨⟨Z808,Z5763,Z808,Z808⟩,⟨(R u36 Z2047 36),(R Z7491 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u127 Z3257 127),(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5102 u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1222,(R (R Z6774 u68 68) u104 104),Z1222,Z1222⟩,(R (R Z2294 u76 76) u100 100),Z3830⟩,⟨⟨(R u71 Z363 71),Z5262,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1638,Z6892,Z1638,Z1638⟩,(R (R Z2585 u54 54) u58 58),Z4248⟩,⟨⟨Z653,Z5458,Z653,Z653⟩,⟨(R u52 (R u36 Z1838 36) 52),(R (R Z7132 u28 28) u104 104),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z4749 u76 76)⟩,⟨⟨Z875,Z5817,Z875,Z875⟩,⟨Z2136,(R Z7547 u104 104),Z2136,Z2136⟩,Z3385,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5143 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1358,(R Z6803 u68 68),Z1358,Z1358⟩,(R u126 Z2384 126),(R Z3982 u76 76)⟩,⟨⟨Z440,(R Z5321 u90 90),Z440,Z440⟩,⟨(R u65 Z1704 65),Z6934,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2656,Z4342⟩,⟨⟨(R u7 Z719 7),(R Z5519 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1925,Z7227,Z1925,Z1925⟩,(R u121 Z2962 121),(R Z4782 u76 76)⟩,⟨⟨Z958,(R (R Z6010 u68 68) u104 104),Z958,Z958⟩,⟨Z2196,(R Z7638 u104 104),Z2196,Z2196⟩,Z3472,(R Z4947 u90 90)⟩⟩,⟨⟨⟨Z284,(R Z5176 u84 84),Z284,Z284⟩,⟨Z1390,(R Z6823 u68 68),Z1390,Z1390⟩,(R u127 Z2433 127),Z4056⟩,⟨⟨Z514,(R (R Z5348 u90 90) u117 117),Z514,Z514⟩,⟨(R Z1761 u100 100),Z7002,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u52 (R u36 Z2674 36) 52),Z4562⟩,⟨⟨Z771,(R (R Z5582 u93 93) u117 117),Z771,Z771⟩,⟨(R u7 Z1986 7),(R Z7372 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4836 u76 76)⟩,⟨⟨Z1044,(R Z6718 u68 68),Z1044,Z1044⟩,⟨Z2239,(R Z7777 u104 104),Z2239,Z2239⟩,Z3654,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5078 u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1126 u94 94),(R Z6752 u68 68),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u36 Z2260 36),Z3759⟩,⟨⟨(R u71 Z329 71),Z5216,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z6864 u68 68) u104 104),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2505 u104 104) u128 128),(R Z4162 u84 84)⟩,⟨⟨(R Z572 u28 28),(R Z5397 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z7076,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u126 Z2815 126),Z4698⟩,⟨⟨(R u1 Z823 1),Z5772,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2089 57),(R Z7496 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4878 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5108 u84 84) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z6785 u68 68),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R (R Z2318 u46 46) u61 61),Z3859⟩,⟨⟨(R u1 Z389 1),Z5274,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6897,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R Z2607 u116 116),(R Z4274 u90 90)⟩,⟨⟨Z679,Z5485,Z679,Z679⟩,⟨Z1893,Z7152,Z1893,Z1893⟩,(R u57 Z2945 57),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨Z897,Z5830,Z897,Z897⟩,⟨(R (R Z2161 u46 46) u58 58),Z7581,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3413,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5150 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1370,(R (R Z6808 u28 28) u68 68),Z1370,Z1370⟩,(R u126 Z2391 126),(R Z3998 u76 76)⟩,⟨⟨Z459,(R (R Z5330 u90 90) u93 93),Z459,Z459⟩,⟨(R u36 Z1724 36),Z6940,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R Z2660 u116 116),(R Z4400 u93 93)⟩,⟨⟨(R u71 Z733 71),(R Z5548 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7272,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z6310 u28 28),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2216,(R Z7678 u104 104),Z2216,Z2216⟩,Z3517,(R Z4966 u93 93)⟩⟩,⟨⟨⟨Z290,(R (R Z5183 u84 84) u117 117),Z290,Z290⟩,⟨Z1427,(R Z6833 u68 68),Z1427,Z1427⟩,(R u127 Z2441 127),Z4072⟩,⟨⟨Z535,(R Z5365 u90 90),Z535,Z535⟩,⟨Z1765,Z7041,Z1765,Z1765⟩,(R u52 (R u36 Z2678 36) 52),Z4594⟩,⟨⟨Z780,Z5715,Z780,Z780⟩,⟨(R u7 Z1995 7),Z7403,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3071,(R Z4853 u76 76)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z6725 u68 68),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u36 Z2244 36),(R Z7803 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3671,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5083 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R Z6758 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2271,Z3775⟩,⟨⟨(R u7 Z336 7),(R Z5227 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1578 u63 63),(R (R Z6869 u68 68) u104 104),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u57 Z2518 57),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z620,(R Z5409 u90 90),Z620,Z620⟩,⟨(R u52 (R u36 Z1830 36) 52),Z7083,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2825,(R Z4712 u117 117)⟩,⟨⟨(R u65 Z847 65),Z5790,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2117 121),Z7505,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353,(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5113 u84 84) u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z6793 u68 68),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,(R Z2342 u125 125),Z3868⟩,⟨⟨(R u65 Z421 65),Z5285,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1689 65),Z6906,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2612 u116 116),(R Z4292 u90 90)⟩,⟨⟨(R Z699 u94 94),Z5496,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1899,(R Z7192 u28 28),Z1899,Z1899⟩,(R u121 Z2949 121),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5854,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2173,(R Z7596 u28 28),Z2173,Z2173⟩,Z3427,Z4924⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5160 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1376,(R Z6812 u68 68),Z1376,Z1376⟩,Z2401,(R Z4014 u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1744,Z6952,Z1744,Z1744⟩,(R Z2664 u116 116),Z4434⟩,⟨⟨(R u71 Z742 71),(R Z5564 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1968,(R Z7297 u28 28),Z1968,Z1968⟩,(R u57 Z3033 57),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z976,(R Z6610 u104 104),Z976,Z976⟩,⟨Z2222,(R Z7742 u28 28),Z2222,Z2222⟩,Z3568,(R Z4977 u93 93)⟩⟩,⟨⟨⟨Z294,(R Z5190 u84 84),Z294,Z294⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6842 u28 28) u68 68),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2449,Z4104⟩,⟨⟨(R Z543 u76 76),(R Z5374 u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1808,Z7056,Z1808,Z1808⟩,(R u52 (R u36 Z2682 36) 52),Z4604⟩,⟨⟨Z794,Z5727,Z794,Z794⟩,⟨(R u71 Z2021 71),(R (R Z7448 u28 28) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3119 u116 116) u128 128),(R Z4860 u76 76)⟩,⟨⟨Z1076,(R Z6734 u68 68),Z1076,Z1076⟩,⟨Z2248,(R Z7823 u104 104),Z2248,Z2248⟩,Z3710,(R Z5060 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18990 ok18990)
