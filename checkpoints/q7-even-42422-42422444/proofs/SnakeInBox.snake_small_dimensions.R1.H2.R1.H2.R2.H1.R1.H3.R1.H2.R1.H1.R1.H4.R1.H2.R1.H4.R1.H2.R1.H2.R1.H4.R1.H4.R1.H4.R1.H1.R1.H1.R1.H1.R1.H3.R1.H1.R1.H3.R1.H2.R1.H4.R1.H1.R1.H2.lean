import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s27484 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008922871206674443) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 9150539918246993887276) (lf 3422871587) (lf 3422871587)) (node (lf 8781650092566125297862) (lf 118759604944904) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3260675) (lf 891817192172601406) (lf 3260675) (lf 3260675))) (node (node (lf 9664798854) (lf 1080958476085461016) (lf 9664798854) (lf 9664798854)) (node (lf 1062944631225090188) (lf 123152148201524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1558297154224209946) (lf 7674728317161321299980) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309873)) (node (node (lf 10805715081) (lf 1008892084880834588) (lf 10805715081) (lf 10805715081)) (node (lf 135252279607446) (lf 1144034160575987788) (lf 135252279607446) (lf 135252279607446)) (node (lf 1859683) (lf 972865490508840982) (lf 1859683) (lf 1859683)) (lf 3457393)) (node (node (lf 2214830101) (lf 139646432870440) (lf 2214830101) (lf 2214830101)) (node (lf 5167947843) (lf 9371999954911015813216) (lf 5167947843) (lf 5167947843)) (node (lf 1144046262788145326) (lf 972874287541518372) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 123151745089543))) (node (node (node (lf 1597575) (lf 1080983764853276683) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 1080958476085936172) (lf 94569074278532) (lf 94569074278532)) (node (lf 1080987069898670224) (lf 972891877848776712) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162383) (lf 999913478834339920) (lf 3162383) (lf 3162383))) (node (node (lf 81000834017453136196747268) (lf 1080969471201902616) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040468655) (lf 105558888251456) (lf 16040468655) (lf 16040468655)) (node (lf 15101305051) (lf 828750302298767380) (lf 15101305051) (lf 15101305051)) (lf 3162443)) (node (node (lf 10403111059) (lf 85767678951452) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 8634058127770183745620) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219142) (lf 8191237156723686408214) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3383707)) (node (node (lf 990878240020267148) (lf 128649974693928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436399685) (lf 5903624711100845686792) (lf 5436399685) (lf 5436399685)) (node (lf 16174948529) (lf 828759099599880230) (lf 16174948529) (lf 16174948529)) (lf 1080958476085461003))) (node (node (node (lf 2483200005) (lf 139646433280011) (lf 2483200005) (lf 2483200005)) (node (lf 1333091880732491784) (lf 1116998268757737524) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 186922681647124) (lf 7453151215494289850380) (lf 186922681647124) (lf 186922681647124)) (node (lf 3490073) (lf 8781587035567761784900) (lf 3490073) (lf 3490073))) (node (node (lf 647215) (lf 1117012562409111576) (lf 647215) (lf 647215)) (node (lf 62125695639569) (lf 105559962075200) (lf 62125695639569) (lf 62125695639569)) (node (lf 123710025195727) (lf 972868788909555732) (lf 123710025195727) (lf 123710025195727)) (lf 3359063)) (node (node (lf 116558232961156) (lf 1144000075715493916) (lf 116558232961156) (lf 116558232961156)) (node (lf 2089151) (lf 119853613269078) (lf 2089151) (lf 2089151)) (node (lf 1071986469458690218) (lf 828753601639006240) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 94567060045848)) (node (node (lf 14966595743) (lf 1144050653250650152) (lf 14966595743) (lf 14966595743)) (node (lf 1053962173398212746) (lf 7674521149379438624776) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8523800679) (lf 7674737338654227218470) (lf 8523800679) (lf 8523800679)) (lf 128651921014836))) (node (node (node (lf 319495) (lf 1144000075715018776) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1080980466318344244) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834326425623) (lf 7305658327697637818380) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211559) (lf 999917878491463760) (lf 3211559) (lf 3211559))) (node (node (lf 7600842271574581133446) (lf 1116978477548240924) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880016) (lf 1080969471202213952) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 193520556703776) (lf 7453367392674450538516) (lf 193520556703776) (lf 193520556703776)) (lf 3514795)) (node (node (lf 1269787) (lf 954857684640038952) (lf 1269787) (lf 1269787)) (node (lf 106115221553312) (lf 1144050653250650198) (lf 106115221553312) (lf 106115221553312)) (node (lf 69826438291535) (lf 7674728328156437577760) (lf 69826438291535) (lf 69826438291535)) (lf 85765396856843)) (node (node (lf 123705863954589) (lf 864785693300752428) (lf 123705863954589) (lf 123705863954589)) (node (lf 5302214727) (lf 828753600028393480) (lf 5302214727) (lf 5302214727)) (node (lf 2089087) (lf 936849889374634032) (lf 2089087) (lf 2089087)) (lf 1080969471201902603)))) (node (node (node (node (lf 548875) (lf 123154362794070) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 1080958476085805100) (lf 15235063971) (lf 15235063971)) (node (lf 62128917192783) (lf 972881982243979272) (lf 62128917192783) (lf 62128917192783)) (node (lf 3514795) (lf 936856486981271620) (lf 3514795) (lf 3514795))) (node (node (lf 221195) (lf 5771788312) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1144037459110920244) (lf 3288719399) (lf 3288719399)) (node (lf 122610379350171) (lf 7674755338759085572108) (lf 122610379350171) (lf 122610379350171)) (lf 3309887)) (node (node (lf 14027071633) (lf 1116978477548339228) (lf 14027071633) (lf 14027071633)) (node (lf 12819194011) (lf 139646433280076) (lf 12819194011) (lf 12819194011)) (node (lf 1859747) (lf 7010555464011580047382) (lf 1859747) (lf 1859747)) (lf 3359091)) (node (node (lf 88521223397517) (lf 1008911876090232872) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295802051) (lf 1117021358502264934) (lf 14295802051) (lf 14295802051)) (node (lf 202317723713616) (lf 118759605174308) (lf 202317723713616) (lf 202317723713616)) (lf 128652189450280))) (node (node (node (lf 1335443) (lf 123152148201483) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 9371999926323713490988) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5839167571) (lf 1071975467697684488) (lf 5839167571) (lf 5839167571)) (node (lf 3293455) (lf 972885284402790462) (lf 3293455) (lf 3293455))) (node (node (lf 6346382602072256233604) (lf 136347495530520) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 1116998268757835840) (lf 12819226791) (lf 12819226791)) (node (lf 15101304989) (lf 972865490374623252) (lf 15101304989) (lf 15101304989)) (lf 3342667)) (node (node (lf 1220629) (lf 1144000075715411996) (lf 1220629) (lf 1220629)) (node (lf 11732696719620923834398) (lf 8855446078252865290324) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1925227) (lf 972891878788300822) (lf 1925227) (lf 1925227)) (lf 3506559)) (node (node (lf 2214846487) (lf 1144034160575987752) (lf 2214846487) (lf 2214846487)) (node (lf 180325276237892) (lf 828743704423596040) (lf 180325276237892) (lf 180325276237892)) (node (lf 974899) (lf 882806693175001126) (lf 974899) (lf 974899)) (lf 105557411659787))) (node (node (node (lf 10000343173) (lf 1144046255204073483) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 119852807847988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 8781316788803793485836) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244315) (lf 7674755370644922777670) (lf 3244315) (lf 3244315))) (node (node (lf 1302673) (lf 131948912361496) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645491159056) (lf 1144019866924793920) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1144037465621479630) (lf 7010555462912068419604) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3391835)) (node (node (lf 47830836387863) (lf 9150566931048665137180) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 123152148201558) (lf 17114325151) (lf 17114325151)) (node (lf 16175177963) (lf 7231916398394055458848) (lf 16175177963) (lf 16175177963)) (lf 9060319256)) (node (node (lf 12819095703) (lf 981879282806980652) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921869) (lf 7674539163777948139528) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040055) (lf 8191291208715307974694) (lf 2040055) (lf 2040055)) (lf 136347495333899))) (node (node (node (lf 1368199) (lf 5100601368) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 123151745466420) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856248672278) (lf 972870987395973132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326247)) (node (node (lf 3288473613) (lf 774704902915325980) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 9150639008433912496192) (lf 12819308711) (lf 12819308711)) (node (lf 123710025179345) (lf 972886381095862292) (lf 123710025179345) (lf 123710025179345)) (lf 3359083)) (node (node (lf 10671595675) (lf 94564845453352) (lf 10671595675) (lf 10671595675)) (node (lf 5033746499) (lf 1117012562409209946) (lf 5033746499) (lf 5033746499)) (node (lf 110621361574202983892762670) (lf 972886381901168672) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 954848888546885643)) (node (node (lf 123708011454621) (lf 9371810775139363586092) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449731143) (lf 972868788104249352) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563509310) (lf 7305766433879904206896) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 9060401228)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912230411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1017906985415508131) (lf 8855419034664868462636) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 7584096337) (lf 972885280778911752) (lf 7584096337) (lf 7584096337)) (node (lf 3227913) (lf 909835988728627270) (lf 3227913) (lf 3227913))) (node (node (lf 1269899) (lf 128649974415384) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 139646433280052) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066907) (lf 999917873928060940) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 1543675923) (lf 8043645193033766928412) (lf 1543675923) (lf 1543675923)) (node (lf 1392794) (lf 1144046255204073548) (lf 1392794) (lf 1392794)) (node (lf 1941701) (lf 891813891356016662) (lf 1941701) (lf 1941701)) (lf 3424633)) (node (node (lf 121506572230797) (lf 116553870311464) (lf 121506572230797) (lf 121506572230797)) (node (lf 5839118407) (lf 9372026982006338224234) (lf 5839118407) (lf 5839118407)) (node (lf 16175194349) (lf 7453376408669798318116) (lf 16175194349) (lf 16175194349)) (lf 94561490010119))) (node (node (node (lf 1089541) (lf 1117015861950873696) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 105558217064500) (lf 11745419427) (lf 11745419427)) (node (lf 14698586323) (lf 6051198665889813790732) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 999917877283504190) (lf 3162391) (lf 3162391))) (node (node (lf 774704907278172292) (lf 1053958868151468056) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941189365801) (lf 8265096213702441074752) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332690034775) (lf 828752501322055700) (lf 53332690034775) (lf 53332690034775)) (lf 3457357)) (node (node (lf 46732801187861) (lf 8634031075386093895708) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575583) (lf 1080980466318491732) (lf 12953575583) (lf 12953575583)) (node (lf 1630363545428901930) (lf 7674566195271317061658) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9060319243)) (node (node (lf 4228112411) (lf 1144037459110920232) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 7453151213295266594824) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 118759605190694) (lf 2023651) (lf 2023651)) (lf 9060401204))) (node (node (node (lf 11074117765) (lf 85765396856856) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 131948912148532) (lf 15772000427) (lf 15772000427)) (node (lf 121510599237781) (lf 7453178237092054122508) (lf 121510599237781) (lf 121510599237781)) (node (lf 3440925) (lf 8191291226307494019142) (lf 3440925) (lf 3440925))) (node (node (lf 1433739) (lf 1144046255204073496) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 8855419045659984740416) (lf 106114751766673) (lf 106114751766673)) (node (lf 1144037465621381278) (lf 855785094202769428) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3277151)) (node (node (lf 10256777031044682629126) (lf 1116978477548748828) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1441187619047604256) (lf 128649974825046) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16175177901) (lf 891813892027105312) (lf 16175177901) (lf 16175177901)) (lf 119852807421963)) (node (node (lf 35736342749213) (lf 1080958476085526572) (lf 35736342749213) (lf 35736342749213)) (node (lf 12248998395249496195084) (lf 7674566185375712411656) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 25233924214) (lf 7305703380186586021930) (lf 25233924214) (lf 25233924214)) (lf 105562176667712))) (node (node (node (lf 1677860873) (lf 123151745089560) (lf 1677860873) (lf 1677860873)) (node (lf 130303739125901) (lf 136347495612468) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354476007636) (lf 7453277316283856453644) (lf 136354476007636) (lf 136354476007636)) (lf 3162411)) (node (node (lf 5435957257) (lf 8633850931400998748188) (lf 5435957257) (lf 5435957257)) (node (lf 16577405095) (lf 981901273039798348) (lf 16577405095) (lf 16577405095)) (node (lf 123709890961569) (lf 8191291198819703324692) (lf 123709890961569) (lf 123709890961569)) (lf 3506539)) (node (node (lf 10671579283) (lf 5100699688) (lf 10671579283) (lf 10671579283)) (node (lf 15235326147) (lf 9150666044325327929434) (lf 15235326147) (lf 15235326147)) (node (lf 140203907735759) (lf 1071975469308297248) (lf 140203907735759) (lf 140203907735759)) (lf 1080949679992307723)) (node (node (lf 1008911880453079196) (lf 1053936877918847020) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14966989007) (lf 828759097586614280) (lf 14966989007) (lf 14966989007)) (node (lf 140204243271902) (lf 8191237171017337569328) (lf 140204243271902) (lf 140204243271902)) (lf 128649974611979)))) (node (node (node (node (lf 1335429) (lf 139647037456470) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 8855446056262632734764) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 132506252353681) (lf 972886380290555912) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195149) (lf 1071965575314260038) (lf 3195149) (lf 3195149))) (node (node (lf 42334217805837) (lf 105558888153112) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1117024657037197364) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253867162) (lf 7305586274501646270484) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293511)) (node (node (lf 5570224147) (lf 8855301932278463594524) (lf 5570224147) (lf 5570224147)) (node (lf 532509) (lf 116555078352980) (lf 532509) (lf 532509)) (node (lf 129757540286628) (lf 7305766419586253045782) (lf 129757540286628) (lf 129757540286628)) (lf 3187075)) (node (node (lf 121506572181645) (lf 136347495530536) (lf 121506572181645) (lf 121506572181645)) (node (lf 113263053914246) (lf 7674476113383164837896) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507191877809) (lf 8191291207615796346916) (lf 132507191877809) (lf 132507191877809)) (lf 981879282806915083))) (node (node (node (lf 4630585349) (lf 131948912361483) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 1008911876090232884) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569875) (lf 828743704692031500) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 8781541999571487998020) (lf 3293463) (lf 3293463))) (node (node (lf 647179) (lf 119852807929880) (lf 647179) (lf 647179)) (node (lf 62125695672361) (lf 9150539929242110165056) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825498701855) (lf 828753600833699860) (lf 69825498701855) (lf 69825498701855)) (lf 3391829)) (node (node (lf 117108525670533) (lf 981870486714236956) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200686117039) (lf 9371999948313946046548) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407546245291) (lf 936849887898239002) (lf 131407546245291) (lf 131407546245291)) (lf 85770966892568)) (node (node (lf 6375858207) (lf 139646433280040) (lf 6375858207) (lf 6375858207)) (node (lf 129207314800843) (lf 8781316786604770230280) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023543) (lf 972881984257245222) (lf 2023543) (lf 2023543)) (lf 123151745187851))) (node (node (node (lf 13221798021) (lf 85768752300056) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 981901273039798324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990910679573217428) (lf 972865489837752332) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3277089) (lf 8781650087062056714310) (lf 3277089) (lf 3277089))) (node (node (lf 1695879) (lf 85767007567900) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 8634085138372831739968) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 193520556818512) (lf 118759605043220) (lf 193520556818512) (lf 193520556818512)) (lf 3408225)) (node (node (lf 18143619768329) (lf 9150666010240467468316) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288670369) (lf 1080992560946430038) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826572574827) (lf 1071957877122252832) (lf 69826572574827) (lf 69826572574827)) (lf 136348502523928)) (node (node (lf 53330676293657) (lf 7822284272944942678060) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436465227) (lf 7231862342004387381256) (lf 5436465227) (lf 5436465227)) (node (lf 16711884985) (lf 7674728333653995716650) (lf 16711884985) (lf 16711884985)) (lf 1008911876090232843))) (node (node (node (lf 79174032212100) (lf 139646432772120) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 1053962166686400564) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794139) (lf 118759604977676) (lf 1794139) (lf 1794139)) (lf 3326251)) (node (node (lf 9731940489) (lf 864776894657495068) (lf 9731940489) (lf 9731940489)) (node (lf 16577257623) (lf 128649974693964) (lf 16577257623) (lf 16577257623)) (node (lf 1013431976714764448) (lf 7305604289999667413014) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342703)) (node (node (lf 18143888236565) (lf 6845530152) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1080987063388258400) (lf 14161633475) (lf 14161633475)) (node (lf 1144046262788374734) (lf 828755800930730020) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 5100601351)) (node (node (lf 1335331) (lf 8043735273822407524396) (lf 1335331) (lf 1335331)) (node (lf 16040714443) (lf 882806691161735176) (lf 16040714443) (lf 16040714443)) (node (lf 1148553160883421374) (lf 8191246178216592326704) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 139647037456460))))) (node (node (node (node (node (lf 286725) (lf 116555078336523) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 9371900847131911159852) (lf 6644097059) (lf 6644097059)) (node (lf 1712209) (lf 999900281473581064) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 118760007991358) (lf 3318163) (lf 3318163))) (node (node (lf 9664798852) (lf 105557411659800) (lf 9664798852) (lf 9664798852)) (node (lf 1062946280693858444) (lf 1053965465221333044) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1558295504352788506) (lf 972885281047347212) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391797)) (node (node (lf 11879456905) (lf 85768752496668) (lf 11879456905) (lf 11879456905)) (node (lf 135252682260630) (lf 1117015860944044108) (lf 135252682260630) (lf 135252682260630)) (node (lf 7181492323) (lf 7305649325995941199894) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 2214830093) (lf 954868679756480552) (lf 2214830093) (lf 2214830093)) (node (lf 5704818755) (lf 9372026976508780085344) (lf 5704818755) (lf 5704818755)) (node (lf 1144045712696787118) (lf 882806693040783396) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 123154362794024))) (node (node (node (lf 1204363) (lf 1117012562409111563) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1116987273641771052) (lf 1368103) (lf 1368103)) (node (lf 1080987069898670224) (lf 8191291192222633558024) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3211535) (lf 1071971072872398928) (lf 3211535) (lf 3211535))) (node (node (lf 95117487743109) (lf 1144019866924613656) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452199) (lf 981890277923455040) (lf 11745452199) (lf 11745452199)) (node (lf 14832853205) (lf 7231844334202947633172) (lf 14832853205) (lf 14832853205)) (lf 3195211)) (node (node (lf 14161207443) (lf 1008892084881031196) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956063) (lf 9150566961834990714964) (lf 69823350956063) (lf 69823350956063)) (node (lf 13208400242012121219110) (lf 7674737329858134196246) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408255)) (node (node (lf 990879889489035404) (lf 131948912230440) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4765294601) (lf 6051198663690790535176) (lf 4765294601) (lf 4765294601)) (node (lf 1085498367919390896) (lf 7305703377987562766374) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1116987273641295883))) (node (node (node (lf 4630683653) (lf 1117021358502264843) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 1144019866924613684) (lf 1400875) (lf 1400875)) (node (lf 1531270608053633044) (lf 7674512144379207122956) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522841) (lf 999917877686157380) (lf 3522841) (lf 3522841))) (node (node (lf 81605370723245044590002182) (lf 1144034160575987736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 1053947873035206720) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 140202833862875) (lf 8781397857995132813332) (lf 140202833862875) (lf 140202833862875)) (lf 3424599)) (node (node (lf 954848892909928580) (lf 8265123215508996046876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17114325167) (lf 1080983764853276758) (lf 17114325167) (lf 17114325167)) (node (lf 1071986469458493610) (lf 7231871362397781671968) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3489857543)) (node (node (lf 10671579287) (lf 864785690750517292) (lf 10671579287) (lf 10671579287)) (node (lf 1053962173196812426) (lf 972859992011096072) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8523800663) (lf 972886382303821862) (lf 8523800663) (lf 8523800663)) (lf 128649974415371))) (node (node (node (lf 581639) (lf 94560953106456) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1117009263874179124) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 972868788372684812) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227943) (lf 1071975472529522768) (lf 3227943) (lf 3227943))) (node (node (lf 1187857) (lf 1144000075715117084) (lf 1187857) (lf 1187857)) (node (lf 1080969475564863632) (lf 1116998268758048832) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123710025212121) (lf 7674728321559367811092) (lf 123710025212121) (lf 123710025212121)) (lf 3539297)) (node (node (lf 10404098780955983101962) (lf 94563771711528) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1597507) (lf 8855446081551400173658) (lf 1597507) (lf 1597507)) (node (lf 110620845065368920025317422) (lf 972885282389524512) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 864776894657298443)) (node (node (lf 123708011454623) (lf 8633941012189639344172) (lf 123708011454623) (lf 123708011454623)) (node (lf 6375989323) (lf 7231871349203642138632) (lf 6375989323) (lf 6375989323)) (node (lf 69826438225983) (lf 118759605272624) (lf 69826438225983) (lf 69826438225983)) (lf 1116998268757737483)))) (node (node (node (node (lf 286739) (lf 6845808651) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1144008871808516140) (lf 11476983971) (lf 11476983971)) (node (lf 6510223437) (lf 7305793433487435923464) (lf 6510223437) (lf 6510223437)) (node (lf 3383707) (lf 118760410644548) (lf 3383707) (lf 3383707))) (node (node (lf 352267) (lf 119852807651352) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 128649974825012) (lf 4228259887) (lf 4228259887)) (node (lf 121510733439179) (lf 8191264172823892541452) (lf 121510733439179) (lf 121510733439179)) (lf 3326271)) (node (node (lf 14027202705) (lf 1144000075715215388) (lf 14027202705) (lf 14027202705)) (node (lf 1556650) (lf 1080992560946430028) (lf 1556650) (lf 1556650)) (node (lf 1859781) (lf 7305703369191469744150) (lf 1859781) (lf 1859781)) (lf 3252619)) (node (node (lf 121506840682651) (lf 105559961894952) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295801989) (lf 1117024657037197414) (lf 14295801989) (lf 14295801989)) (node (lf 202317723713584) (lf 1071957877390688292) (lf 202317723713584) (lf 202317723713584)) (lf 131950455947304))) (node (node (node (lf 1597587) (lf 1053965465221333003) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 9150666019036560490540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 5534689831825006821388) (lf 6107603027) (lf 6107603027)) (node (lf 3326223) (lf 8191237178713918963774) (lf 3326223) (lf 3326223))) (node (node (lf 702640716170477700) (lf 116554004594712) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 1144019866924712000) (lf 16040452263) (lf 16040452263)) (node (lf 14832803997) (lf 8191075026037589147668) (lf 14832803997) (lf 14832803997)) (lf 3375437)) (node (node (lf 29139004497941) (lf 8043735265026314502172) (lf 29139004497941) (lf 29139004497941)) (node (lf 1432213954964602910) (lf 9150593983432754987092) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 61030076604459) (lf 8191291199919214952470) (lf 61030076604459) (lf 61030076604459)) (lf 9059893259)) (node (node (lf 4228128799) (lf 1053965465221333032) (lf 4228128799) (lf 4228128799)) (node (lf 180325276237832) (lf 7010429355525432049672) (lf 180325276237832) (lf 180325276237832)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091)) (lf 5100699659))) (node (node (node (lf 11074084997) (lf 1144050653250650123) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 123151745384500) (lf 11745468587) (lf 11745468587)) (node (lf 121510330785989) (lf 7305586270103599759372) (lf 121510330785989) (lf 121510330785989)) (node (lf 3277083) (lf 972888583474593862) (lf 3277083) (lf 3277083))) (node (node (lf 1433745) (lf 139646433280024) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 8265123235300205346880) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008928926708908190) (lf 7231916391796985692180) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440987)) (node (node (lf 10256524826167014998022) (lf 9371927859933582409756) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581121) (lf 1053965465221333078) (lf 1581121) (lf 1581121)) (node (lf 1941739) (lf 7305703374689027883040) (lf 1941739) (lf 1941739)) (lf 116557292929048)) (node (node (lf 14966579351) (lf 1008900880973856812) (lf 14966579351) (lf 14966579351)) (node (lf 42336231399437) (lf 828750301493461000) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089207) (lf 999917875672891430) (lf 2089207) (lf 2089207)) (lf 139646432870411))) (node (node (node (lf 1630343) (lf 116553870016536) (lf 1630343) (lf 1630343)) (node (lf 130304007577771) (lf 6845808692) (lf 130304007577771) (lf 130304007577771)) (node (lf 136904298930389) (lf 828759097855049740) (lf 136904298930389) (lf 136904298930389)) (lf 3424553)) (node (node (lf 5435957261) (lf 7822194192156302082076) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 9371999937318829768768) (lf 12819308695) (lf 12819308695)) (node (lf 123710025179297) (lf 8191246162823429537812) (lf 123710025179297) (lf 123710025179297)) (lf 3391851)) (node (node (lf 10537361555) (lf 1116987273641295912) (lf 10537361555) (lf 10537361555)) (node (lf 13356277955) (lf 1144034160576086106) (lf 13356277955) (lf 13356277955)) (node (lf 140203907735787) (lf 972891879459389472) (lf 140203907735787) (lf 140203907735787)) (lf 981870486713761803)) (node (node (lf 123708011454609) (lf 954857684640301100) (lf 123708011454609) (lf 123708011454609)) (node (lf 7449862223) (lf 7231889363602151653384) (lf 7449862223) (lf 7449862223)) (node (lf 140204310388959) (lf 7305793455477668479024) (lf 140204310388959) (lf 140204310388959)) (lf 119852807847947)))) (node (node (node (node (lf 1106053) (lf 136348502523990) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 9150566939844758159404) (lf 1351717) (lf 1351717)) (node (lf 7583965201) (lf 8191237149027105013768) (lf 7583965201) (lf 7583965201)) (node (lf 3260681) (lf 936857586492899398) (lf 3260681) (lf 3260681))) (node (node (lf 1400971) (lf 131948911951896) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1080992560946430004) (lf 7449468971) (lf 7449468971)) (node (lf 122610245001371) (lf 1071975467966119948) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 1812111379) (lf 8265006121918684200988) (lf 1812111379) (lf 1812111379)) (node (lf 12752076954) (lf 1144050653250650188) (lf 12752076954) (lf 12752076954)) (node (lf 1941669) (lf 936849887629803542) (lf 1941669) (lf 1941669)) (lf 3449251)) (node (node (lf 88521223348365) (lf 119852807847976) (lf 88521223348365) (lf 88521223348365)) (node (lf 6912860231) (lf 5460866824533992112136) (lf 6912860231) (lf 6912860231)) (node (lf 132507192107217) (lf 7674737337554715590692) (lf 132507192107217) (lf 132507192107217)) (lf 94561490010123))) (node (node (node (lf 872488965) (lf 1117015860944044043) (lf 872488965) (lf 872488965)) (node (lf 95668720124038) (lf 954868679756480564) (lf 95668720124038) (lf 95668720124038)) (node (lf 14295916739) (lf 6124985642184786214924) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 7453376426261984362564) (lf 3211543) (lf 3211543))) (node (node (lf 253969) (lf 1080980466318344216) (lf 253969) (lf 253969)) (node (lf 35737416622121) (lf 954868680964603968) (lf 35737416622121) (lf 35737416622121)) (node (lf 69825498701915) (lf 7305649324896429572116) (lf 69825498701915) (lf 69825498701915)) (lf 3490125)) (node (node (lf 83417800140907063963435012) (lf 8855392004271011168284) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 17114341567) (lf 1144030862041202772) (lf 17114341567) (lf 17114341567)) (node (lf 1630361895557480490) (lf 828753601236353050) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9060401163)) (node (node (lf 6375596059) (lf 128649974825000) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 7674512142180183867400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 999900283486847014) (lf 2023635) (lf 2023635)) (lf 5771788299))) (node (node (node (lf 13221601413) (lf 864776894657298456) (lf 13221601413) (lf 13221601413)) (node (lf 11745452195) (lf 136347495530548) (lf 11745452195) (lf 11745452195)) (node (lf 119311307415701) (lf 7305631306099873546252) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178785) (lf 8781587036667273412678) (lf 3178785) (lf 3178785))) (node (node (lf 1695883) (lf 774704900767809564) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 9150566950839874437184) (lf 132504104607917) (lf 132504104607917)) (node (lf 1144036915530023070) (lf 882806691967041556) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3318163)) (node (node (lf 86871553228934) (lf 1144000075715624988) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691389105) (lf 131948912361558) (lf 106115691389105) (lf 106115691389105)) (node (lf 1941677) (lf 936849888300892192) (lf 1941677) (lf 1941677)) (lf 123154362794008)) (node (node (lf 35736342732825) (lf 1116987273641361452) (lf 35736342732825) (lf 35736342732825)) (node (lf 1495239061920104460) (lf 972865489569316872) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 25233924214) (lf 882806693443436586) (lf 25233924214) (lf 25233924214)) (lf 105558888153099))) (node (node (node (lf 2751602697) (lf 6845431832) (lf 2751602697) (lf 2751602697)) (node (lf 97318390243469) (lf 139646433148980) (lf 97318390243469) (lf 97318390243469)) (node (lf 16644776148) (lf 972874285930905612) (lf 16644776148) (lf 16644776148)) (lf 3195179)) (node (node (lf 3288604689) (lf 8855211860285916020764) (lf 3288604689) (lf 3288604689)) (node (lf 16577405079) (lf 1117009263874179148) (lf 16577405079) (lf 16577405079)) (node (lf 123709890896033) (lf 8781587009179482718228) (lf 123709890896033) (lf 123709890896033)) (lf 3162479)) (node (node (lf 14698111123) (lf 116553870114856) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 9372026973210245202010) (lf 13624729795) (lf 13624729795)) (node (lf 140203907735727) (lf 828753601907441700) (lf 140203907735727) (lf 140203907735727)) (lf 1116978477548142603)) (node (node (lf 8265006124671624773776) (lf 1080958476085723180) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16040730831) (lf 7305703361494888349704) (lf 16040730831) (lf 16040730831)) (node (lf 140204243271870) (lf 7453376415266868084784) (lf 140204243271870) (lf 140204243271870)) (lf 136347495530503)))) (node (node (node (node (lf 1597573) (lf 139646433148939) (lf 1597573) (lf 1597573)) (node (lf 10773096719422698307588) (lf 9150593961442522431532) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 131956429430990) (lf 8191246156226359771144) (lf 131956429430990) (lf 131956429430990)) (node (lf 3244301) (lf 936859785516154954) (lf 3244301) (lf 3244301))) (node (node (lf 80999653353768227677749252) (lf 981890277923356696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1144046255204073524) (lf 11879702699) (lf 11879702699)) (node (lf 999920078253801626) (lf 7674521155976508391444) (lf 999920078253801626) (lf 999920078253801626)) (lf 3342663)) (node (node (lf 10134659219) (lf 9150449837458353291292) (lf 10134659219) (lf 10134659219)) (node (lf 434221) (lf 1053958868151484500) (lf 434221) (lf 434221)) (node (lf 56631493189671) (lf 7305793441184017317910) (lf 56631493189671) (lf 56631493189671)) (lf 3219847)) (node (node (lf 720662262378037388) (lf 1117009263874179112) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113263053914246) (lf 972854494452875272) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175177937) (lf 999917875538673700) (lf 16175177937) (lf 16175177937)) (lf 1008900880973791243))) (node (node (node (lf 1409392645) (lf 136348502524006) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 105559961894964) (lf 26940786647049) (lf 26940786647049)) (node (lf 981901281160872082) (lf 7010429357724455305228) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326231) (lf 972888583340376132) (lf 3326231) (lf 3326231))) (node (node (lf 385031) (lf 123151745466392) (lf 385031) (lf 385031)) (node (lf 62126769446957) (lf 9371900858127027437632) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825364451415) (lf 7231871355800711905300) (lf 69825364451415) (lf 69825364451415)) (lf 3424597)) (node (node (lf 85771907383428) (lf 1008892084881113116) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200686117023) (lf 9150666041026793046100) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407411962027) (lf 7674737332057157451802) (lf 131407411962027) (lf 131407411962027)) (lf 85763786211339)) (node (node (lf 10805829787) (lf 1080992560946429992) (lf 10805829787) (lf 10805829787)) (node (lf 129207314768067) (lf 828744803935240200) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523817079) (lf 7305793449980110340134) (lf 8523817079) (lf 8523817079)) (lf 123154631229492))) (node (node (node (lf 1105927) (lf 1053928081825431576) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 1008922871206674484) (lf 1417261) (lf 1417261)) (node (lf 972894631594852500) (lf 828752500785184780) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195173) (lf 8191291228506517274698) (lf 3195173) (lf 3195173))) (node (node (lf 1433759) (lf 954848888546983964) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 8855446067257749012544) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 193520556818464) (lf 7674701299961603538964) (lf 193520556818464) (lf 193520556818464)) (lf 3440993)) (node (node (lf 18143619751945) (lf 9372062967922403770396) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115624272048) (lf 1117021358502264918) (lf 106115624272048) (lf 106115624272048)) (node (lf 69826572574823) (lf 7305766425083811184672) (lf 69826572574823) (lf 69826572574823)) (lf 136347495104523)) (node (node (lf 87045020344130017658339344) (lf 864785692227010604) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5436465223) (lf 7305649318299359805448) (lf 5436465223) (lf 5436465223)) (node (lf 136905708208312) (lf 7674737340853250474026) (lf 136905708208312) (lf 136905708208312)) (lf 105562176798784))) (node (node (node (lf 79174032212100) (lf 94561490010136) (lf 79174032212100) (lf 79174032212100)) (node (lf 792728653582860428) (lf 1080983764853276724) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232909840411) (lf 7453340366678639755276) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 10805715085) (lf 954848888547082268) (lf 10805715085) (lf 10805715085)) (node (lf 104465954029718) (lf 136347495612492) (lf 104465954029718) (lf 104465954029718)) (node (lf 1013431976714698912) (lf 828750302432985110) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375473)) (node (node (lf 18143888236557) (lf 128649974415400) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1144037459110969440) (lf 15235375299) (lf 15235375299)) (node (lf 1144046262788374702) (lf 972870989006585892) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 9060319272)) (node (node (lf 2617548835) (lf 8265096202707324796972) (lf 2617548835) (lf 2617548835)) (node (lf 14966972615) (lf 891813890416492552) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 972891880533131312) (lf 3162371) (lf 3162371)) (lf 139646433067019))))) (node (node (node (node (node (lf 155659) (lf 1117009263874179083) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1008900880974135340) (lf 11208532131) (lf 11208532131)) (node (lf 5436465229) (lf 1071957875511640072) (lf 5436465229) (lf 5436465229)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935))) (node (node (lf 1138699) (lf 5100699672) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1080987063388209204) (lf 1433647) (lf 1433647)) (node (lf 12765570287405265141786) (lf 7674737324360576057356) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244351)) (node (node (lf 14026940553) (lf 1053928081825628188) (lf 14026940553) (lf 14026940553)) (node (lf 16711688377) (lf 1144037459110920268) (lf 16711688377) (lf 16711688377)) (node (lf 1925347) (lf 828753600967917590) (lf 1925347) (lf 1925347)) (lf 3506545)) (node (node (lf 10477894764999764770828) (lf 105558888153128) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5704884293) (lf 9372063005305799114848) (lf 5704884293) (lf 5704884293)) (node (lf 1974385) (lf 891813892295540772) (lf 1974385) (lf 1974385)) (lf 9328967720))) (node (node (node (lf 1335435) (lf 1144034160575987723) (lf 1335435) (lf 1335435)) (node (lf 56627600613411) (lf 8855491092258906521644) (lf 56627600613411) (lf 56627600613411)) (node (lf 131956429430928) (lf 8781587002582412951560) (lf 131956429430928) (lf 131956429430928)) (node (lf 3244303) (lf 122060287705182) (lf 3244303) (lf 3244303))) (node (node (lf 95118293082253) (lf 123151745384472) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 1008911876090331200) (lf 12819226795) (lf 12819226795)) (node (lf 14832853149) (lf 7305631310497920057364) (lf 14832853149) (lf 14832853149)) (lf 3244363)) (node (node (lf 14161240211) (lf 85768752693276) (lf 14161240211) (lf 14161240211)) (node (lf 1432179870104141854) (lf 9371927890719907987540) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 2040049) (lf 972886381230080022) (lf 2040049) (lf 2040049)) (lf 3441023)) (node (node (lf 1302559) (lf 136347495612456) (lf 1302559) (lf 1302559)) (node (lf 5436399625) (lf 6124985639985762959368) (lf 5436399625) (lf 5436399625)) (node (lf 974947) (lf 972874287675736102) (lf 974947) (lf 974947)) (lf 1116987274916986924))) (node (node (node (lf 4630814725) (lf 1144042956669141003) (lf 4630814725) (lf 4630814725)) (node (lf 58826892337187) (lf 116553870311476) (lf 58826892337187) (lf 58826892337187)) (node (lf 186922681532436) (lf 972858892767887372) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162395) (lf 1071975471724216388) (lf 3162395) (lf 3162395))) (node (node (lf 1187979) (lf 1080987063388209176) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 1080969471202082880) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 140202833862863) (lf 6494019607249497178132) (lf 140202833862863) (lf 140202833862863)) (lf 3490135)) (node (node (lf 116558702747780) (lf 981870487519576092) (lf 116558702747780) (lf 116558702747780)) (node (lf 17114325151) (lf 1117012562409111638) (lf 17114325151) (lf 17114325151)) (node (lf 1062978719843958954) (lf 7305658338692754096160) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 9060122648)) (node (node (lf 12819095707) (lf 94563100688428) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478159274122) (lf 828747002958528520) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798679) (lf 8191246172719034187814) (lf 7986798679) (lf 7986798679)) (lf 128652189450292))) (node (node (node (lf 1122439) (lf 3489988632) (lf 1122439) (lf 1122439)) (node (lf 3288702989) (lf 1144030862041055284) (lf 3288702989) (lf 3288702989)) (node (lf 65426780905495) (lf 828755799320117260) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260711) (lf 8781650092559614853200) (lf 3260711) (lf 3260711))) (node (node (lf 1140957193) (lf 774704901304713244) (lf 1140957193) (lf 1140957193)) (node (lf 3557072917) (lf 1144019866924924992) (lf 3557072917) (lf 3557072917)) (node (lf 123710025212113) (lf 972885281584218132) (lf 123710025212113) (lf 123710025212113)) (lf 3424615)) (node (node (lf 85232590831888008332066826) (lf 981879282806915112) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 9150593986731289870426) (lf 4765294659) (lf 4765294659)) (node (lf 110621361578709332567638062) (lf 8191237162221244547104) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 85767007469579)) (node (node (lf 106113677893777) (lf 8855301941074556616748) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449731147) (lf 7305658325498614562824) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563640414) (lf 999900284157935664) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1144019866924613639)))) (node (node (node (node (lf 548883) (lf 9328967766) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 8265123224305089069100) (lf 15235080355) (lf 15235080355)) (node (lf 7583965261) (lf 7453367386077380771848) (lf 7583965261) (lf 7583965261)) (node (lf 3178761) (lf 999906881764573252) (lf 3178761) (lf 3178761))) (node (node (lf 614411) (lf 123151745187864) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 131948912361524) (lf 7449485359) (lf 7449485359)) (node (lf 121510733373595) (lf 8781559983183671934988) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 7822284264148849655836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1556634) (lf 1117021358502264908) (lf 1556634) (lf 1556634)) (node (lf 1859749) (lf 855785094336987158) (lf 1859749) (lf 1859749)) (lf 3375481)) (node (node (lf 86322065875085) (lf 1080969471201902632) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561454579844) (lf 1144050653250650214) (lf 116561454579844) (lf 116561454579844)) (node (lf 1657386792661942320) (lf 972881984123027492) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 136348502523944))) (node (node (node (lf 1597603) (lf 1080987064931844192) (lf 1597603) (lf 1597603)) (node (lf 10847144907794660253702) (lf 9372026947921477763116) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6107619411) (lf 5682263784414951669772) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 972886383914434622) (lf 3195157) (lf 3195157))) (node (node (lf 774698310208405636) (lf 981901273039798296) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 954868679890862144) (lf 16040583343) (lf 16040583343)) (node (lf 1008927827197329564) (lf 6272631656766815633428) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3391821)) (node (node (lf 46731190542357) (lf 8265096193911231774748) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581247) (lf 9371954912317672259668) (lf 1581247) (lf 1581247)) (node (lf 1630363545429098570) (lf 999917874599149590) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85770966892555)) (node (node (lf 6375612447) (lf 1080987063388209192) (lf 6375612447) (lf 6375612447)) (node (lf 180325276221448) (lf 7231790284410349322248) (lf 180325276221448) (lf 180325276221448)) (node (lf 679987) (lf 909828290939273254) (lf 679987) (lf 679987)) (lf 116557292929076))) (node (node (node (lf 13221568645) (lf 85764591550488) (lf 13221568645) (lf 13221568645)) (node (lf 11611234467) (lf 6845726772) (lf 11611234467) (lf 11611234467)) (node (lf 117112149942421) (lf 972859992279531532) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293467) (lf 8781560015069509140550) (lf 3293467) (lf 3293467))) (node (node (lf 1695889) (lf 1080992560946429976) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 981890278728876096) (lf 132503030849709) (lf 132503030849709)) (node (lf 1144037465621479582) (lf 7305703368091958116372) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3473755)) (node (node (lf 84023517438318590189256710) (lf 8855446047466539712540) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592289) (lf 1080987063388209238) (lf 4362592289) (lf 4362592289)) (node (lf 15906726061) (lf 855785095008075808) (lf 15906726061) (lf 15906726061)) (lf 9060401176)) (node (node (lf 14966841503) (lf 94564845518892) (lf 14966841503) (lf 14966841503)) (node (lf 44535388872717) (lf 7231844327605877866504) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 1071975469710950438) (lf 2039929) (lf 2039929)) (lf 954868679756480519))) (node (node (node (lf 1122313) (lf 5771690008) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 128649974693940) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354476007636) (lf 7231916387398939181068) (lf 136354476007636) (lf 136354476007636)) (lf 3457321)) (node (node (lf 2214731785) (lf 8043555121041219354652) (lf 2214731785) (lf 2214731785)) (node (lf 16577454265) (lf 9372026958916594040896) (lf 16577454265) (lf 16577454265)) (node (lf 123710025113761) (lf 7674755343157132083220) (lf 123710025113761) (lf 123710025113761)) (lf 3441003)) (node (node (lf 120407060603027) (lf 1144008871808172072) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 9150639022727563657306) (lf 13624713411) (lf 13624713411)) (node (lf 132507192090831) (lf 8191291205416773091360) (lf 132507192090831) (lf 132507192090831)) (lf 1008892084880637963)) (node (node (lf 864779649745649808) (lf 981879282807177260) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14027448523) (lf 7305676339897124077576) (lf 14027448523) (lf 14027448523)) (node (lf 140204310257855) (lf 7674728336952530599984) (lf 140204310257855) (lf 140204310257855)) (lf 123154362794060)))) (node (node (node (node (lf 1138821) (lf 136347495612427) (lf 1138821) (lf 1138821)) (node (lf 29140078338083) (lf 9371927868729675431980) (lf 29140078338083) (lf 29140078338083)) (node (lf 101553901350691461298487312) (lf 7453376393276635529224) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293449) (lf 118760544862278) (lf 3293449) (lf 3293449))) (node (node (lf 1663115) (lf 136347495333912) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1117021358502264884) (lf 4228243495) (lf 4228243495)) (node (lf 120410684874907) (lf 828744804740546580) (lf 120410684874907) (lf 120410684874907)) (lf 3227975)) (node (node (lf 1812127763) (lf 864776897207730204) (lf 1812127763) (lf 1812127763)) (node (lf 532533) (lf 981901273039814740) (lf 532533) (lf 532533)) (node (lf 1613989) (lf 118759605059606) (lf 1613989) (lf 1613989)) (lf 3473785)) (node (node (lf 121506840682645) (lf 123151745384488) (lf 121506840682645) (lf 121506840682645)) (node (lf 6912925767) (lf 7231754255613330292744) (lf 6912925767) (lf 6912925767)) (node (lf 16175194321) (lf 972886382169604132) (lf 16175194321) (lf 16175194321)) (lf 864785690750451723))) (node (node (node (lf 1409359877) (lf 1144037459110920203) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 105558888153140) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 6272559594774731063308) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 972886384317087812) (lf 3227927) (lf 3227927))) (node (node (lf 385041) (lf 1117009263874179096) (lf 385041) (lf 385041)) (node (lf 62125695688745) (lf 8634031095177303195712) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332690001999) (lf 7674584206371291693076) (lf 53332690001999) (lf 53332690001999)) (lf 3342673)) (node (node (lf 83418980732527781374738436) (lf 9150539909450900865052) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575583) (lf 8855491114249139077204) (lf 12953575583) (lf 12953575583)) (node (lf 13355938164155175485482) (lf 882806692369694746) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 123154362793995)) (node (node (lf 4228112407) (lf 131948912361512) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 972858892499451912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 1071957877524906022) (lf 1859795) (lf 1859795)) (lf 119852807651339))) (node (node (node (lf 11074183301) (lf 954848888546885656) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 139646433067060) (lf 15772016811) (lf 15772016811)) (node (lf 121510330671253) (lf 7453205258689818394636) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211553) (lf 999917877820375110) (lf 3211553) (lf 3211553))) (node (node (lf 1302663) (lf 85765396955164) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 9371927879724791709760) (lf 132503030833297) (lf 132503030833297)) (node (lf 1843297) (lf 891813891221798932) (lf 1843297) (lf 1843297)) (lf 3342687)) (node (node (lf 18143619768341) (lf 8855491083462813499420) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389089) (lf 136347495743574) (lf 106115691389089) (lf 106115691389089)) (node (lf 1957999) (lf 118759605141536) (lf 1957999) (lf 1957999)) (lf 9060532248)) (node (node (lf 53328528777241) (lf 1144008871808237612) (lf 53328528777241) (lf 53328528777241)) (node (lf 1495239061920055308) (lf 8191075019440519381000) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3080313) (lf 118759605223466) (lf 3080313) (lf 3080313)) (lf 981890277923356683))) (node (node (node (lf 2751668233) (lf 131948911853592) (lf 2751668233) (lf 2751668233)) (node (lf 130304007577765) (lf 1008926169741606964) (lf 130304007577765) (lf 130304007577765)) (node (lf 16644833497) (lf 891813890684928012) (lf 16644833497) (lf 16644833497)) (lf 3244331)) (node (node (lf 5436088337) (lf 9150359765465805717532) (lf 5436088337) (lf 5436088337)) (node (lf 12819161239) (lf 1144030862041055308) (lf 12819161239) (lf 12819161239)) (node (lf 123709622460577) (lf 999917874464931860) (lf 123709622460577) (lf 123709622460577)) (lf 3285391)) (node (node (lf 8043492070650799079562) (lf 119852807651368) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 9372063002007264231514) (lf 14161600707) (lf 14161600707)) (node (lf 140203773485263) (lf 7305658340891777351716) (lf 140203773485263) (lf 140203773485263)) (lf 3489988615)) (node (node (lf 1008911880453079184) (lf 1116987273641558060) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893198023) (lf 7674638242969750470664) (lf 13893198023) (lf 13893198023)) (node (lf 140204243140798) (lf 7674737344151785357360) (lf 140204243140798) (lf 140204243140798)) (lf 136348502523980)))) (node (node (node (node (lf 1204359) (lf 119853613269003) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 9371954890327439704108) (lf 11611185315) (lf 11611185315)) (node (lf 123159329751184) (lf 8781541966586139164680) (lf 123159329751184) (lf 123159329751184)) (node (lf 3293453) (lf 118760813297738) (lf 3293453) (lf 3293453))) (node (node (lf 81000833945388945089052676) (lf 1008911876090232856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1144050653250650164) (lf 11879702695) (lf 11879702695)) (node (lf 990912328639266970) (lf 972859992816402452) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408201)) (node (node (lf 10403094675) (lf 9371810766343270563868) (lf 10403094675) (lf 10403094675)) (node (lf 434205) (lf 1144030862041071700) (lf 434205) (lf 434205)) (node (lf 61029808136231) (lf 7674728322658879438870) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 990879889489084564) (lf 1144030862041055272) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13356253318) (lf 5534689829625983565832) (lf 13356253318) (lf 13356253318)) (node (lf 16175177905) (lf 1071975469576732708) (lf 16175177905) (lf 16175177905)) (lf 94564845453323))) (node (node (node (lf 2483134469) (lf 136347495743499) (lf 2483134469) (lf 2483134469)) (node (lf 1333088032240467976) (lf 1053947873035026484) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1744981) (lf 7231790286609372577804) (lf 1744981) (lf 1744981)) (node (lf 3424537) (lf 972891881875308612) (lf 3424537) (lf 3424537))) (node (node (lf 385055) (lf 139646433148952) (lf 385055) (lf 385055)) (node (lf 62125695672337) (lf 981890277923536960) (lf 62125695672337) (lf 62125695672337)) (node (lf 105785658228184424664121374) (lf 7305658332095684329492) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473749)) (node (node (lf 954848892909928580) (lf 85768752775196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564847) (lf 9372026969911710318676) (lf 1564847) (lf 1564847)) (node (lf 131407411765419) (lf 972886381498515482) (lf 131407411765419) (lf 131407411765419)) (lf 2684551175)) (node (node (lf 10805829783) (lf 1117021358502264872) (lf 10805829783) (lf 10805829783)) (node (lf 981897982089117834) (lf 7231799291609604079624) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 7674728331454972461094) (lf 8121147495) (lf 8121147495)) (lf 6845530123))) (node (node (node (lf 73735) (lf 1080949679992307736) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 116555078336564) (lf 26941055131685) (lf 26941055131685)) (node (lf 990909030104334484) (lf 972867688861040652) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227941) (lf 999917878088810570) (lf 3227941) (lf 3227941))) (node (node (lf 1695903) (lf 1008892084880736284) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 9150593972437638709312) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1585320401457250336) (lf 8781505944386189901844) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473761)) (node (node (lf 1261025489527685128) (lf 94561490010152) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115624272032) (lf 1144042956669141078) (lf 106115624272032) (lf 106115624272032)) (node (lf 69826438324327) (lf 972881983854592032) (lf 69826438324327) (lf 69826438324327)) (lf 139647037456408)) (node (node (lf 87046200935750735069642768) (lf 8043645201829859950636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6376005711) (lf 7674584199774221926408) (lf 6376005711) (lf 6376005711)) (node (lf 1941725) (lf 882806693846089776) (lf 1941725) (lf 1941725)) (lf 105559961894923))) (node (node (node (lf 79174032212100) (lf 864785690750451736) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 1117012562409111604) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1558297154224275530) (lf 972881982512414732) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211569)) (node (node (lf 11879456909) (lf 85767678754844) (lf 11879456909) (lf 11879456909)) (node (lf 135252682408102) (lf 139646433149004) (lf 135252682408102) (lf 135252682408102)) (node (lf 1013431976446263456) (lf 7305631311597431685142) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408241)) (node (node (lf 15944730714125) (lf 131948911951912) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 8855491120846208843872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080995317913600174) (lf 828759099465662500) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 9060401192)) (node (node (lf 2885984291) (lf 8634031084182186917932) (lf 2885984291) (lf 2885984291)) (node (lf 16040714439) (lf 909828288926007304) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 8781587024572645507120) (lf 3195139) (lf 3195139)) (lf 116557292945492))))) (node (node (node (node (node (lf 286731) (lf 119855827861590) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 94564845797420) (lf 11476967587) (lf 11476967587)) (node (lf 7583965263) (lf 7674701293364533772296) (lf 7583965263) (lf 7583965263)) (node (lf 3482023) (lf 909834889216999492) (lf 3482023) (lf 3482023))) (node (node (lf 106507) (lf 116553870114840) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1117015860944044084) (lf 3288719403) (lf 3288719403)) (node (lf 122610379350219) (lf 972886380558991372) (lf 122610379350219) (lf 122610379350219)) (lf 3277119)) (node (node (lf 11879587985) (lf 1080949679992504348) (lf 11879587985) (lf 11879587985)) (node (lf 16644571321) (lf 136347495743564) (lf 16644571321) (lf 16644571321)) (node (lf 1859779) (lf 7305658333195195957270) (lf 1859779) (lf 1859779)) (lf 3539313)) (node (node (lf 88521223397525) (lf 981890277923356712) (lf 88521223397525) (lf 88521223397525)) (node (lf 5704818693) (lf 1080992560946430054) (lf 5704818693) (lf 5704818693)) (node (lf 62129856716849) (lf 936849888569327652) (lf 62129856716849) (lf 62129856716849)) (lf 128651921014824))) (node (node (node (lf 1597579) (lf 123154362843232) (lf 1597579) (lf 1597579)) (node (lf 56628003282983) (lf 9150638997438796218412) (lf 56628003282983) (lf 56628003282983)) (node (lf 1728595) (lf 999917873659625480) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 130856380727406) (lf 3260687) (lf 3260687))) (node (node (lf 95118293049477) (lf 131948912148504) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 1080969471202000960) (lf 16040452267) (lf 16040452267)) (node (lf 15101305045) (lf 7674566191972782178324) (lf 15101305045) (lf 15101305045)) (lf 3293515)) (node (node (lf 945840594210685075) (lf 1116978477548535836) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11732696719620923834398) (lf 8634085149367948017748) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 2031856) (lf 8191246163922941165590) (lf 2031856) (lf 2031856)) (lf 3473791)) (node (node (lf 2214846491) (lf 1117012562409111592) (lf 2214846491) (lf 2214846491)) (node (lf 5436383241) (lf 6493920521460625080328) (lf 5436383241) (lf 5436383241)) (node (lf 974931) (lf 855785095410728998) (lf 974931) (lf 974931)) (lf 1144008871808172043))) (node (node (node (lf 9463472261) (lf 1117024657037197323) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 5771984948) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307530437) (lf 8191020978444014092300) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195163) (lf 8781650085962545086532) (lf 3195163) (lf 3195163))) (node (node (lf 1187975) (lf 1144037459110920216) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 1116998268757917760) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 140202833862815) (lf 828759098391920660) (lf 140202833862815) (lf 140202833862815)) (lf 3359067)) (node (node (lf 1237015) (lf 8634058096983858167836) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 1144034160575987798) (lf 17114325167) (lf 17114325167)) (node (lf 1071985919098699946) (lf 7305676353091263610912) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 105562176487448)) (node (node (lf 14966579355) (lf 954857684640104492) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 7231817306008113594376) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114800375) (lf 972891879862042662) (lf 17114800375) (lf 17114800375)) (lf 131948911951883))) (node (node (node (lf 1237127) (lf 105557411561496) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 119852807929908) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104422856248672326) (lf 7453250294686092181516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309863)) (node (node (lf 2214731789) (lf 7084324429206577840156) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 8855491103254022799424) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025212065) (lf 7674737328758622568468) (lf 123710025212065) (lf 123710025212065)) (lf 3457383)) (node (node (lf 10404368998033136959498) (lf 1008900880973791272) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033730115) (lf 9371954915616207143002) (lf 5033730115) (lf 5033730115)) (node (lf 110621361578709332299202606) (lf 7674737335355692335136) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 954848891969896476)) (node (node (lf 123705863938193) (lf 9150449846254446313516) (lf 123705863938193) (lf 123705863938193)) (node (lf 6375989319) (lf 7674593206973476683784) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640382) (lf 1071957878195994672) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1144019866924613643)))) (node (node (node (node (lf 548899) (lf 128649974693899) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 8634058105779951190060) (lf 15235113123) (lf 15235113123)) (node (lf 62128917192781) (lf 7674728314962298044424) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 1071964475802632260) (lf 3211529) (lf 3211529))) (node (node (lf 1155211) (lf 6845530136) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 136347495743540) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066955) (lf 972891878117212172) (lf 122610245066955) (lf 122610245066955)) (lf 3440961)) (node (node (lf 1204243) (lf 864776896133988380) (lf 1204243) (lf 1204243)) (node (lf 12752076954) (lf 1144042956669141068) (lf 12752076954) (lf 12752076954)) (node (lf 15235326117) (lf 882806692101259286) (lf 15235326117) (lf 15235326117)) (lf 3408249)) (node (node (lf 121506572230805) (lf 1144019866924613672) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 9150666053121420951658) (lf 1630279) (lf 1630279)) (node (lf 202317723467824) (lf 7674728330355460833316) (lf 202317723467824) (lf 202317723467824)) (lf 136348770959400))) (node (node (node (lf 7158066364012550996100) (lf 1080987063388209163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 9372062976718496792620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839151123) (lf 5903624713299868942348) (lf 5839151123) (lf 5839151123)) (node (lf 3227925) (lf 972891881472655422) (lf 3227925) (lf 3227925))) (node (node (lf 774704907479523466) (lf 116555078336536) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1450033) (lf 8043735284817523802176) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 6493992585651732906004) (lf 1826911) (lf 1826911)) (lf 3440973)) (node (node (lf 46732801155093) (lf 954848889755303964) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575599) (lf 1053958868151615572) (lf 12953575599) (lf 12953575599)) (node (lf 1630363545429098538) (lf 7305631313796454940698) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9060024331)) (node (node (lf 2080595991) (lf 1117015860944044072) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 7305577260705321746440) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 936849888703545382) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 116553870114827))) (node (node (node (lf 10000375941) (lf 774704900767711256) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 128649974612020) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510599237829) (lf 7305604284502109274124) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326235) (lf 972891882009526342) (lf 3326235) (lf 3326235))) (node (node (lf 1302667) (lf 1117021358502264856) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 8634058116775067467840) (lf 132504104607919) (lf 132504104607919)) (node (lf 9371954918371161129118) (lf 972874286467776532) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490139)) (node (node (lf 10256777031044749778950) (lf 9371954881531346681884) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 35738356162593) (lf 1117015860944044118) (lf 35738356162593) (lf 35738356162593)) (node (lf 1974509) (lf 882806692772347936) (lf 1974509) (lf 1974509)) (lf 119855827861528)) (node (node (lf 1318945) (lf 1053936877918650412) (lf 1318945) (lf 1318945)) (node (lf 1495239061920104516) (lf 7305631303900850290696) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 25233924214) (lf 828759099868315690) (lf 25233924214) (lf 25233924214)) (lf 954868679756480523))) (node (node (node (lf 1677795333) (lf 119852807553048) (lf 1677795333) (lf 1677795333)) (node (lf 130303739125925) (lf 131948912230452) (lf 130303739125925) (lf 130303739125925)) (node (lf 15034163412) (lf 7305703363693911605260) (lf 15034163412) (lf 15034163412)) (lf 3522857)) (node (node (lf 3288473609) (lf 774704904660156444) (lf 3288473609) (lf 3288473609)) (node (lf 12416508055) (lf 9372062987713613070400) (lf 12416508055) (lf 12416508055)) (node (lf 123709890961617) (lf 972891878654083092) (lf 123709890961617) (lf 123709890961617)) (lf 3457387)) (node (node (lf 14698127515) (lf 105557411659816) (lf 14698127515) (lf 14698127515)) (node (lf 14161584323) (lf 9371999951612480929882) (lf 14161584323) (lf 14161584323)) (node (lf 132507192090799) (lf 999917875270238240) (lf 132507192090799) (lf 132507192090799)) (lf 85768752300043)) (node (node (lf 1008894837821505680) (lf 1008900880974053420) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027448519) (lf 972870987127537672) (lf 14027448519) (lf 14027448519)) (node (lf 140203773386943) (lf 972885283463266352) (lf 140203773386943) (lf 140203773386943)) (lf 6845726731)))) (node (node (node (node (lf 1204357) (lf 136348770959446) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 8634085127377715462188) (lf 29140078370853) (lf 29140078370853)) (node (lf 132506252353743) (lf 7674737322161552801800) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178765) (lf 999907981276201030) (lf 3178765) (lf 3178765))) (node (node (lf 1155085) (lf 139646432870424) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1144042956669141044) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253867210) (lf 7231799298206673846292) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260743)) (node (node (lf 3422740499) (lf 8633941003393546321948) (lf 3422740499) (lf 3422740499)) (node (lf 532525) (lf 1008922871206690900) (lf 532525) (lf 532525)) (node (lf 15906414757) (lf 999900282413105174) (lf 15906414757) (lf 15906414757)) (lf 3506553)) (node (node (lf 121506840682637) (lf 131948912148520) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 7305541231908302716936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194289) (lf 972891879727824932) (lf 16175194289) (lf 16175194289)) (lf 94563100622859))) (node (node (node (lf 2483101701) (lf 128649974824971) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 981890277923356724) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569923) (lf 6493920523659648335884) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 8191246189211708604484) (lf 3277079) (lf 3277079))) (node (node (lf 385035) (lf 1144030862041055256) (lf 385035) (lf 385035)) (node (lf 35737416605737) (lf 8855392024062220468288) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701911) (lf 972867689397911572) (lf 69825498701911) (lf 69825498701911)) (lf 3375445)) (node (node (lf 117108525670547) (lf 9371900838335818137628) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114341567) (lf 9150639019429028773972) (lf 17114341567) (lf 17114341567)) (node (lf 131407546245347) (lf 891813891624452122) (lf 131407546245347) (lf 131407546245347)) (lf 9060532235)) (node (node (lf 6375596055) (lf 136347495743528) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 8191020976244990836744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16510632146) (lf 7305766428382346068006) (lf 16510632146) (lf 16510632146)) (lf 123151745187847))) (node (node (node (lf 13221666949) (lf 85767678558232) (lf 13221666949) (lf 13221666949)) (node (lf 15771984035) (lf 116554004594740) (lf 15771984035) (lf 15771984035)) (node (lf 990910679573217476) (lf 7674566187574735667212) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3244321) (lf 1071975471858434118) (lf 3244321) (lf 3244321))) (node (node (lf 1433735) (lf 864776894657396764) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 1008911876493148224) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332689952801) (lf 936849887495585812) (lf 53332689952801) (lf 53332689952801)) (lf 3375457)) (node (node (lf 13745439023113) (lf 9371999917527620468764) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691323553) (lf 139646433280086) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929895) (lf 999900283084193824) (lf 62129856929895) (lf 62129856929895)) (lf 131950455947288)) (node (node (lf 53330676293661) (lf 864785691555921964) (lf 53330676293661) (lf 53330676293661)) (node (lf 1695823) (lf 828752500516749320) (lf 1695823) (lf 1695823)) (node (lf 16712130745) (lf 7305793452179133595690) (lf 16712130745) (lf 16712130745)) (lf 1008911878707740736))) (node (node (node (lf 79790579942186610048679940) (lf 136347495235608) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577741) (lf 119853613269044) (lf 130304007577741) (lf 130304007577741)) (node (lf 136354476007636) (lf 936849886958714892) (lf 136354476007636) (lf 136354476007636)) (lf 3309867)) (node (node (lf 5436219409) (lf 9371720694350722990108) (lf 5436219409) (lf 5436219409)) (node (lf 16577454231) (lf 6845808716) (lf 16577454231) (lf 16577454231)) (node (lf 1013431976714764496) (lf 1071975468502990868) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309935)) (node (node (lf 1286173) (lf 123151745187880) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1053965465221382240) (lf 15235342531) (lf 15235342531)) (node (lf 140203773485231) (lf 972868789983297572) (lf 140203773485231) (lf 140203773485231)) (lf 3489988619)) (node (node (lf 1008911880453062800) (lf 1144008871808434220) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14966972619) (lf 972874285662470152) (lf 14966972619) (lf 14966972619)) (node (lf 140203706269886) (lf 972886382974910512) (lf 140203706269886) (lf 140203706269886)) (lf 136347495530507)))) (node (node (node (node (lf 1335431) (lf 1053962166686400523) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 1053936877919060012) (lf 11611185285) (lf 11611185285)) (node (lf 131955422773392) (lf 7674755336560062316552) (lf 131955422773392) (lf 131955422773392)) (node (lf 3326221) (lf 118761215950928) (lf 3326221) (lf 3326221))) (node (node (lf 81000834017446539126980612) (lf 105559961894936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 954868679756578880) (lf 12819243183) (lf 12819243183)) (node (lf 999919527894007962) (lf 8191029990041315360788) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457353)) (node (node (lf 14161191059) (lf 954848888547278876) (lf 14161191059) (lf 14161191059)) (node (lf 368669) (lf 8265123246295321624660) (lf 368669) (lf 368669)) (node (lf 65427854647335) (lf 972885281718435862) (lf 65427854647335) (lf 65427854647335)) (lf 3359103)) (node (node (lf 990879889489084556) (lf 119852807929896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13826056326) (lf 5682263782215928414216) (lf 13826056326) (lf 13826056326)) (node (lf 132507057660081) (lf 828755801064947750) (lf 132507057660081) (lf 132507057660081)) (lf 1053936877918584843))) (node (node (node (lf 4630618117) (lf 136348770959462) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732508168) (lf 1080969471201902644) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 186922681647172) (lf 7305577262904345001996) (lf 186922681647172) (lf 186922681647172)) (node (lf 3473689) (lf 8191291225207982391364) (lf 3473689) (lf 3473689))) (node (node (lf 647199) (lf 1008926169741606936) (lf 647199) (lf 647199)) (node (lf 62126769446953) (lf 1008911876090413120) (lf 62126769446953) (lf 62126769446953)) (node (lf 105785658228184424395685918) (lf 7674593213570546450452) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490133)) (node (node (lf 116558702747794) (lf 1116978477548617756) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564831) (lf 9372062998708729348180) (lf 1564831) (lf 1564831)) (node (lf 1071986469458690250) (lf 7305649331493499338784) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 9060024344)) (node (node (lf 12819112095) (lf 1144046255204073512) (lf 12819112095) (lf 12819112095)) (node (lf 1053955576127045770) (lf 7305586267904576503816) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147479) (lf 8191237165519779430438) (lf 8121147479) (lf 8121147479)) (lf 128649974415367))) (node (node (node (lf 188423) (lf 1116978477548142616) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1053958868151468084) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573102740) (lf 828753600296828940) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3162407) (lf 1071975472126869578) (lf 3162407) (lf 3162407))) (node (node (lf 1695919) (lf 1053928081825529884) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 9371954901322555981888) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1585320401457250336) (lf 7305793440084505690132) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490145)) (node (node (lf 1261025489527668744) (lf 864785690750451752) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115624206496) (lf 1144046255204073558) (lf 106115624206496) (lf 106115624206496)) (node (lf 61030076833839) (lf 7305793446681575456800) (lf 61030076833839) (lf 61030076833839)) (lf 85770967089180)) (node (node (lf 87046201075363972919787536) (lf 8265006130714777223212) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7449747535) (lf 972867688592605192) (lf 7449747535) (lf 7449747535)) (node (lf 1933532) (lf 891813893100847152) (lf 1933532) (lf 1933532)) (lf 1053947873035026443))) (node (node (node (lf 9195012228) (lf 954857684640038936) (lf 9195012228) (lf 9195012228)) (node (lf 1062946280693907596) (lf 1144034160575987764) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1558297154224275482) (lf 7305793435686459179020) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244337)) (node (node (lf 14026940557) (lf 981870486713958428) (lf 14026940557) (lf 14026940557)) (node (lf 135252682408086) (lf 1117012562409111628) (lf 135252682408086) (lf 135252682408086)) (node (lf 1013430876934635680) (lf 7674566193072293806102) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3441009)) (node (node (lf 18143888187405) (lf 136347495333928) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 9150639026026098540640) (lf 1613893) (lf 1613893)) (node (lf 9372026984762365821102) (lf 7305703376888051138596) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 119855827861544)) (node (node (lf 2886000675) (lf 8855392013067104190508) (lf 2886000675) (lf 2886000675)) (node (lf 16040845519) (lf 936849886690279432) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 1071975470382039088) (lf 3227907) (lf 3227907)) (lf 1008922871206674439))))))
set_option maxRecDepth 524288 in
private def p27484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c604780b0815b023c05643bf812a0efa1e1c095078508ce034823284b3024c12c40a9811e02a2057c08f015d054e03381529cd702447354175812205d21cec06b07390e7e035839e9d370dcc74d4fc5809a07da7e1c65703b519c633882489f83141c1be4f5b9eb601da7dfc089022605e40b14f2b81de3caa7ccc0fb0157023c0554677851603cc1a782c28ce7092433986770e361b4c33e861d0586026c1a58f989d2713b47494fbd8b2a3eee27a84229f73070427581ee9f6f13ac0f846898da61a22354c68d0d51191638c86449f6b021c0748263007a026a7d9c11102aa052a7d8c091038e3e9a7d7c2a70b053a660238e988c4f012c73d40c38c4e030a773c04700ca3b9a7d6c04b03ed3eae0258e888103032406a80809f53042c1f780e09f4f042c7d2c3f101c13e8e791809e9f43040c7cfc065010101ee0338153002e01ea041c04d01053e760458f309f37191c3494f9982ee07b27cbc069073d3df61b48f7c9e1f3c3c0614ef3851e3bca7cac10b1f213e4e34986a38e361a8a7c8c093053603821e0c09507813c4616a80e09377030c788814c878b02541e249b5936a26ec2ae89be9f1f01a414e80e09f1306c40448f889f1b086418a82c29f170fc42694f89822a3cc27c3c0cd05c13e16019809e9f07184433a462b8c56030a7c0c45308ed3dfe02e815902993df629583b69ea705647a946218c42030a7bdcef504553de62d082e09eef017411b803700ed3dd60ac80ed04720a243334eff869e0b22333c05d1e3e1b4c33382290016000c77f4f1f80ba185431c8f1e9e1f3c3c1164f738bc60ca2343c6f50d0d3dc62d082dc9e03030c78081de9edf096c16c4f6d8c6a19227b5c6d30ced3da606f84229ecf019c0e581529ecb165c742469b8d1a1a6a7b1c3530b2e0b82791cf2301853d86028826d1ebf081c11046238c46030a7aec359060d3d6e79981da9eb3184430d4f57885a12c423f4f55885610fa123c08b048d3d4e02e80ed0352076c0a586350cad3d462ec83068d6b1ad4346861e9e9f19dc369861c9e9b03f413982d89e53023c07e82731e511a3e388868e8c0b181435a48b19162224452f812d120922c6458812b025e24c2458c8b10262216a336c7030cd93d2e2158ee08c13182435f46c98e3a1b227a4c4db1d4b10942e947118e261c42314c62901851ae638e86b88ce319c475282c29e8f07a41af4f458b8612dc2f4471f8e421c7c76c4f43802a3aa27a0c3f301c13cfe1aa810103d9158603086270cca030c2b0822e9e0f09240618f070ce53cf638c86709e770c544f44f3980963aa279bc065020a020279ac1ff0a3a08ba331c70b0cc53cce32b86118e161842795c06104723caa03fc065009201fa798c05f01863c440a84f2f821213d40fa4f2d809207da795c03500ed186638d86189e53014405448d1811601840ff88d104921984793c71b0ce53c3e78786629e4b01844684f238c421c6430b46058186181431546258c4a030a34ac70b0d293c8633386d30d3123460ff822a919b0da4231839691932324468855d11993c7e03b800102953c760258e869e37026c1618f198c321c6c33e4079809201e278bc0951e2b0fb40704f139e22030a340c681018518d638586349e2318d4787c70b0c491a063138e9f0295180e30186808c631c643184f0d80be00dc07681591ddf01dc0618eef0c19192e37a864a9df7156c50f465f9df6197a785c1af02953c2638c865e8c8f1c6c3234f078e36188a782c65303b93c0e07981db01863c0677786528c6f18dc37a86649dff052c03b8efd8c623bee38c860c8c5b1c6c3164ef98c06199a77bc7230dd71c743754ef58cce030c30186289de707fc1144ef18586030c33d8eef8e321882776c45302811c0603482a9040a08ca303c6070e013bae00d802d04413ba60268e7a9dcf03e403e4e718b7639c2772c4111d6d3b8e10685b69dc3110476fc6bf0ba6182630487168c17182c38f4edd83aa136a76dc5bd0b9d3b662dd85e88d071c74341460b8c161c342e94ed78b8a0e542334ed58b920c142ed4ed38b76174a768c209005d3b3e35d84409d9b136435c871d0db13b2e21584409d93156c1ca8e528d771c4c35d4ec78b8e17ca320c6090c813b1603a8bc28d6f1adc363c7210d8d3b0e08382d88d831c843604ec186be3afe16b82cf01c13af610782a704b13aee15182589d7317942c4871f0e421bea75bc5cf1d6b1364212c7110e261b6a20dc41b019a1092759c429087d3ac600b802b07193abe10383109d5b0c341888093040e0a9412c4eab86660c32754c06500fd3a061b98e809d4f197c752c7190cf53a8e06680dd03dd0e66035839880f7040403d4ea18d2e3a7e37a86369d3b034c06c802e841308242db4e9b80d60fd41cc4e9980ca042403d4e9787fe038274ac11f08753a4e1f88e918382132a747c1bd03dd07de0808e8683e307dc06481f09d1b171c2ed4e8b89da0fc42114e8980ca040c03e4e8780ca01f2742c10706b20b82741c2a10b013a0604a83f5077939fe27985de9cfb13942ef4e79838207bc27385de899b02541b68e78873701ac1b5839a8993133406e84c89cf70194082807a9cf30fb41de4e7787de0e6273ac3b10a6139ce1d884829ce317442f3870d1cdf1c8438f4e6d8b7e174a735c12502e939a62198435005d399e258842d08f9) (q (ReplayFast.packedGroup 6 0x682830d06120ed41e61288310a0ef156429850738a0a14fa834c1e906b9418636a86aaa0bb1b6426c4ecf8966120241ec089011a40fc2158ecf0d9520e6252816f093120de0ec84e08fbb1424283802e8f7b10c424b47378f7a177c41c87370d9a1ba43658711011a022c2a58553106e1e7429983170b4a1f7441e90428f7b1ef4788882890731ef441488391e2312a483448398e6e1b343748555107220dc82e85de90730234045853090170b3478847378112023483084270e6e120c40e473790721ef4414880b20c216cc2f8856b0ae241bc39b8085011a021c045843720e60efc24d50738b6617c42b885730bea12540e280e108320c2427d903918cd07860f381e101c1418641c87bd1052202c83785df20e6154440e879d09320c7c0b7876e9017022404684af09862074405842d090920e641c87bd105241bc0468087011641cc40e84c30fde418424d84970b6617d42f8855520ee20dc29890758de21acc83a5077838a0ab43de88290e6e02140468087011615d407085df0a72319c07f903909f541863de8829098641842a585dea0c30234045883720c215541fc85310afa1bb415687110bea16e441ec5c70ba620f2830c5f70bbe154c830879ca0eb10341e9507381120234241842d101541be044808d0942129c83750718112023425584a520df207481f8802a0db0b4c1af505184a215023dec7bd0de21acc046808720de1fba3ded051106e172c046808b0a6215543de85f2a0a341b482885dea0bf094418547bd8f7a0c5482f506d81120234043906d0ede12ac2528803103a1fbc81f86cd0d6241be20583d2a0db41b418c87dca0db172c19985f30ad620e48369069a0d21dba836c089011a12ac2528803103a1fbc81f906520d71ac43665069863a1ef2833c2d30b45414682888390aa2416a831c20704b141462e5905120c541960468087209d418e046808b0aa6152c3ce88370a6215542f99061862e417e19987dca0bb153482d5051811a021c37886b320a1416e3ce905986361ef282bc33320ab17d42f9830b054e0ffc2be50538e221bb2828c7ef209f103c1e9504d855e073c1af504b9eae412682286caa08f04c43de50458e22174a821c3330be541061f8841901c140fe21584828d33018434c86951df240f63128007045540ee04683e50c4140e604780fb01c140de00b8220a06b014c0555033838204247d24ea180be118c3848ea102a140c60bf809aa05f0a2c1a78324a05b0a2c815c34f205318a4813c6890649409607483cb007e2342811c4a9034540866fb83a31bdd407e14f83531ef1407602380aaa03712447354fdf81363f7c0ee50198206020a80bc1ab1eb540560da814aa0270dac72f4fd98a963f62808c2dd201f037c20f500d89e2177a805c1bf03e9402627785dea00f013c05550058956177a801cee7033540060df81ec9fff0bcc1bbc37706ea16da7fec4f508353fee13b80ac9ff315c42f84ff785ca04ca7fac1fb1eee197e32f82289ef3042c7bc4ff386d639da7f8c4ed03e93fbe2c285629fdb0a842cb82dc9fd7167c2ef4fe99cfe10727f3c1b102c53f9614f81cd1f4d3a5e0e68e969fc715b40704fe18a9a0a027efc6190ca93f5e1ff8fd69fbb0bdc2db4e97855a3a5a7edc3fb073d3f6628285449e673ccc0ee4e5f87f60e6272ece5f07d639727ebc5ef1f953e1601980e51f093f561e6809c8023053474f80109fa70fbc20e4fd18b36177a7e7c5130bbd3f3623181509e0b18847824fcb855a16027d9ceaf04413ea600f82209f47096c056467381de0a1c045825f006619ca7ccc3fd07353e2607f80ac9f0b026c7a782488ce3022c12e81fd0ce13dfe08481ee86e3065c2ef436f86e20dbc2db4f7d80ee3bf4785404980923a1a7bdc6df09b13dd614482351dfd3cd60a084ab033d3bfe074803d04c63bfa78dc10908393c3e2158385087d3c3602781931f3119c614386709dff021c78d48d1810e3e8a466c0611ef51c860308f0e8ac30a5c2b0471d83523c3238dc28b1dfd1c660468f7c8e270a547c4470b80c63cd2384c3e311991c0e0d48fb280fb01ac03e46f980d63ea237bc1a91efd1bd60d48f748de7021c7c246ef851e2342372c055044101de02e807682c702240b1422980c208a204fc087013d028604380a08493022c1244165811205920b3c08902cd026e043809a876b02341da439780c60e5a117c061045d08ae030822a845b0184116415180be05420a6c05f0299053e02f814e8297017c0a543b3811a0eca04ec08701390ede04683b680f3019c03c46e18e261b92361c7130d8519ae389866a8c7b1c4c31e46ad8e3a1ab22ffc70b0bfd1976385865c8c5f1c2c31746218e3218822fdc7190bf51a8638c86f28d231c64350466f8d2219ba321c6910c851b7e37086de8d9f1b8436746c58dc21b1235fc6e10d7d1ace37086b28dd31c0c37746e78e061b9a358c7030d611a7e381869e8b5f1c842d746d58e421ba2346c68d0df11b4e34686d48da31b4c37b465b8dea1b4232cc6f50cb117f638d85fc8c031c6c32d45af8e1216ba008c601002117fe2ff80108bfb17f400845fb8bf600427adc0ed00ba3d6a7e4c1b105220c92779c0611de53c2e08a805f1e153efe0d38fbe9f8f0fbc7cb4f3f837e3cfa75ec0931d793aee0498eba9cef01ac73b4e8b82123a2a1dec0950779) (ReplayFast.packedGroup 6 0x19c67e8157194945ee3978620a2f316ec2f25177846e1cfa8bac06b226601948b48c18a2e71e2c23b513387420e940329133182245a63c58474a2c7036401087d0a2830da41d950b9835e42e2899c02100260e3428880d901aa44cc8b184cb226b128c2ef51338a2232ae22785de8fa315241df478b99561f448b485d9226a035c063806b00d245046d585250f160b84899514181ae031c0348065074a0e845f08bf90a4a1e2c28a82e1228144d62ec806501aa031c00e801303ea1d4c6509135074a0e847768bf8a2e345745fd4ed788523b5a8b7c2d306c145b61ca8cd4a2d70e9c68d51698fa201a403385d9065a0bea8b3c06517f145960359165074a0e9c66f516580d601945d783a1175932860338065194145761d283a71c09456e6608237196d1f6e09784448fa332ac76a80d5018e07d43e8915d0a4a456a3e8c06b00ca30643aa80d5018e07d40328bd300d630643e88395104e07643ed516380d601948afcc27074a39528aec06b00ce0e9469281591ad1456e3a984110ead1e2e29284110f154566035806900ca2f946bacd750476368a898c235046e2fda655d1311956457c032915d0e7e035c063915b047245646fd91618a4a0b828adc06922b5457e06a9131018e07d4655915f22c245646b5516180ce05648ac8d28a2bf01948aed1591841456e6e3915981b2031c2928422a2630c14898515180ca309a898ccab1c4a036406a85db0b8e1342655d13122a232aa650cc9519422ea4033806519f705545dd4ca180ce32540328bca992b32840ac815b19293286650815719f5455e117863702a145565e081551765454e00e80130281454606c80d509a1453e0ab8d1299571764655514d88a2177a655d13d1c411ff60ab815919551ec63fe812f0f61452e2ad8e649e233c4436b4f7b8bd23dec394514982b2056c64d47d1901207643e851318bb244c28a3c5df0ecf12ac1c6475f8ebe1d9a8a2c4a50bbd450e034806706820c0a89ac06b00ce01946888bfb02b235423aac755072a1d32898c0d9018e01a40338525084644c489a514197ae08d45f8513f80d201945f08da1047635ca89ec0d92277031c20e5139847208dc6be513580ca2ffc0348daf01ae035406381f505c244d46f0913784721cfa89ac06700ca344c5ff81591aa544ce035806517f608e46ef50f381b2031c8795131866e0bea817c1ab205d44be2da8210a25b070c0a9512b83f60a5c1155129809a3aa2893c01b0042009c0168e6908b5449674e8398a2470ff41cc512181ba03340fa511f86da0ef288ec5cb0be5446e23d8166a23306bc08a8150a22f017c0db8628a22b0dec2db5113851e08ba603c5e10bde301c1a783268f5b054c18147678e721d2c09887448ebf1eb43af812f0ecd1eb6096812b0f5944460348233004a0382887c4a909f544362e5910b866e17d2883c4b3220e16ac2d391098a5a3bdc2f2510789660b8c88151058bba067c0ce804f0159440e259847ca203155c281852ca1ff014c0584e0f9c1e30141d18e18a1fb2f846d490fb874636aa87ccd9f1b5a14ac6da4c6584c6319287bc40d0b1143d604a8091094a126a879c595084543c673785e6a1df05040d050ed8a9e177a875c3b11ccd151e2a285470a921602874c5550be5439e04780930aa609fa86cc08f01260b4c86c50e5811e024425481e9033d438e1d8852ca1c30ec42994f35811e008c00a80911e6a066a86fc5dd033d437600a80250441436e019807689bb1ca436f84dca1b3154413f50d781a2031417050d5896611fa869c56b0b45434615190cf841608ca866cefd0295432e14e90c0a193014c05650c7841e16da862c6c90db2136a861c08b050e18a2860c20504653e4e1f08369072e3e4c1db50bf89d613422fdc06103f617ea85ec10706b20b6285dc3e506d214741cb50b9822a26ea85bc08d07c6188285ac2950372189210cc23703f60862859c0fd04d202b2858c52904b142be2e085e6a15b041c855c1bf01c142a608381c101c1429e70583a71c3d42961fe839ea1470a6c12c82dd0a9214fa850c5a107de107a84fc35906aa37a238fc71f0e19427684380e101220c4284dc3c9078e30f284cc58b212f181c38a5095821203ec621509380660f2404e509188f60eca847c3a71a3d423602a81409e9f07fc04d8f4f048d422e0d7811502c53d667ac809aa11314ac2b2508781260a9407050858222045461649bb80be26ea7c1cf83048d420e12f81ff048d092614381fd04ba092278cc3c904c6027c78c82c49e2706a4789814e8d9b14bc2d2c32104860c2a171c6cf0e521b3437485590a5a16942f242db85c6032c16d505b865a0c2a82cc55b0b153c4673785e4908310a422048038852200a414c4b71e8a136c40ec6df0e51200e7a284410d761c923f7c4a70bbd05162538456827f051400b813e8f3b15642f3476f8a92177a39bc7371082022404680871e2220a43ce876f1006128c3f7908310391e7682c90710f393c4682d8f1120e3154c2ef506f8a9a177a823c05306da0e323b7d071105241bc25084a90d961fbc40e876f0d760e142159047088541c60468087210a41c43b787ef08160e141e886af0d76411c2225085811a021c36686b10fde102c1c283d0a107102c76786cd0d620f4a840c4b309b541fe251843108b1121625d8484a0fb10c422e507b82de))) (q (q (ReplayFast.packedGroup 6 0x2e7e022800d00d601945cf8c1900ca30841d08ba318211c7e38f8ed297471d148bf4ba180ca30025cfc5af008a454428fc0c701b2147a5cec4e521d920b60098f89104f15442ef474f8d3e0eb23a2c021002611541c640458b5e0114100c4ef0a350116022800d00ca1d143a78c230742080460947f981ae031c170474f801a16bc022874509d6138c3a783a10ff201a4032820117c51fe63fc85df018e019400982010aa6144c0568bd9007a2e523fcc06700ca177c1008bbd179a06a407a87f587b6019402d87f517d6022c14786210c2e152c06c80c700ca008400985530a2602b41df8bd9172a303413083c9013d1fd606b801f0aa6152c12c474f8b5e138c2ef804500ca00342d78bff22a6114c60784490bb2138c275874f0986019400e801302761fd43fc8493031a307c1e58b988ff303640638021093a44142a683be8feb1fd43fc8ed30e1a39bc76c83210ebb05bc186474f8e9e172c8a1474f81b20354269474580ca0114035800d17f616bc60d85d909c60c1c00e80130276177c1c985a9865a3d1a022c5af001a01ac0348067008a0e9c1d1915308d6129c28d8e511b82348c2758d6701da05640d487590e9a16fc2e7870f0e1a1a0c73786c10b52119c216874f09861d742f482950cce08dc17387448f1b036406380b98b36107a022c00d0b5e011405c84e909c61e348a984530bbe144c06b80c70026007c2a785530a961d243ab80ad0e8209642068c811bb209846c748199aa60e946a844619abe0e946b040b9817211841d282010ffb38fc27a8d6488c301ac71b820188a6454a05cc06b003a004c05c8eed1c6d02e6076878d00d2019c02d83a50ffa454c23584530e9a1cac3ac8d211c1a36fc1ca83910b7e11842e7870d0172080414a8289102738ac80f8df08ffb03b40348067003a004c71f8d2b1b92114c0d48515027a36640bb87ed9e663dda3c6c01d00263bb403580670f1a0e9471b8d1b09d646023c6c78d1c7e347427581591ac11e3627484f51a4205646b247539c1213a470645af8b5e01144138395101119960108013071916be02280d9018e01ac03480650cca16bc8b98c191b8638d41d38e4f0846168431e8df68b5f16bc0068753008a01ac03280d9018e1e34211882d182e10343f6478d88a243b23a9c06b00ca306433280d9018e01ac71a83a723111996022866500191a5606a80c700d607bc0fa817703260d2c7ba8c868ccb0084009838d08a6045c03580651832080e28a82031b29045e03580691b85003608b800d00d601945d785af808a16ba08bc00d00d601945d7811719ce33a46758067193213ac652815900d601945d7916500d232f428a91771965045e035800d19d6036406381170a3f139426f4117808a0034032806b175e01a465e80d9018e108c2d0863d199900360068045022e44f428f463d84721e0a28fc3a3074a147c67145af8ea601d43c1451f8a3e145465a451f80d232fc101c2370f05045e00683a3074a019c08b820319ae33bc2ec84eb194e03b48a48069197e019c64d805b0e9a1cac3ac839508c211941c885cf0e1a02e41008297052a33cc66d8e71230d080e03384e909da339464e8ca902b2080a28dc0d9018e137e7e8841e840701a428a915b0e7d045e0338cf519e2327c27a87fd0ea900360328bb7001a1e2c23a8bb4801b01940348ba500ce2e745d480d900b6137c5d081a9176a13a45d9916507b603d42ec800d072a045c1018201011a02245d88b9f0926447a101c06500d22e9406b80c7052e0a541448bb917563d8c5d34201835218a477c822e822f01940348ba503f614545d140b9840608042d7400d80ca01a45d28067173a016c39988130cca02e414a86251e621a54006811702320e5c28f851b0c7902e603280b91771199628e82970c4a1a541cb800d1e6118f62e785af0e19137e2758bb481732eac73885ef1031011603284d522661e34022913d1765011626a878d226601ac0328045227a305a022d1330f1a0114032801d227a2f74610908d08a23f3a022c78d22661e2c02284df0db61c4431e815f0baa1d62022c78d227a44cc0328c2100ca44cc611878b1f02303c23b8365008a114433280b917ea1cb62ef839381ae031c2ce855305b902e60338065178206a40348be703f608d407980b907251996032808701121cac5cc8bc903aa063439643938512016c3148ef9045102e6034806517ce0a240338bc10352036406a805b01720fa41c983e1184a08ac60f86610cca17f434381151792124c60384ce8f1b45a48998eb50f19460e351866090770a54333478da3060e8c899878b01b2031c034883b0846371c71e85151b2e08dc3c64eff80d2371c144823700ce34a406a80c702b235ac0f781f502ee064c1a58eff191d20ee8c183a322661e2c034883b2316463c28a918ca31f38f48798e44a31b1e348c682370476371c2d08da4a31b35dc6cb82390b4236028c5c0d9018e01a428e841d1b8d460e899878b01b2031c03580691c9e370c21185a1230637da8c4c41d1c9d461e2f7875ca30708e48c1518581aa031c0fa51838f1a3ad675a85d4a2eb384c89fc3a31c1134be89c913e989f313c697817d18a5313e0bf8179189d44ce8ba83a72266102c3c5806b08ea38d403580691b8614546ca82370ef516a62d685a908cd46060ac8d5ea2ff14442ef517d80d6) (ReplayFast.packedGroup 6 0x56c076803500b6183430786130c62188431686590dee04d40ee843d09aa12d48b945af8a360114006815b01da031c035806900ce004c0bb817f02f216bc6e08d23190a34ec0d480a904b62e5c79482691b26376c7bb81fb051e3e0a5cbc06700d6348c0348dc11bea2e5c11c86668b5f00340bf817700d6031c03380130b5e02ac62545af82ee00340bf806b018e01a400985af015631822d7c00d02ee01141d3817f00d61d5c63f8c870b5e1cb437a8c6e8b5f008400985ae972f01ac1448295051e37a41848dd08a370364063851b083920b65d3806b22b21fd611b8d7e8a370114006851b0fea056c06c80c70e7212a4416451b808a00340ad81292046146c39c4b9580263ea228dc0d502ee0074035800d0fea313c0ba84a10a351fd60bb8757818e004c055474b89ae44ca369c08b03fe17f2022c06500d6011460c4591a2fe080e0108013094e0e32022c06500d6080c0068067177e2fec0228155179e13c42ec85398bbe09be2a78526808b080c13784a700ca01ac0228c170bbe1d24206854f0ead09be3a5806b00ca00840098749071a0e14605404581b2031c20f8203008a13bc7e8420380ca01ac5fd806500d62e8c60c400d801a44f41378ba500d601941018bfb17f20e845ff44bf80d601945e68bd107422f3a101c203001a2e8a1d4cb9907422e52006c26f174a080c00680d700d6019c032805b003e13541d48be7180e2f8c25f8c0b179e2efc5d784f50bbe06dc60b8f0d07ba2e5c043803f01d60f3464d8bf305121814468858704b6097c60e8bed0a72096225fcbe300ce019425f8bad177a2f340db84f50bbe303c7868b9501d61fd401e851317b112fe25f84f517c6202225fc36507420f9c5f184d501b2035c032805b17662f045e881b708c6177c7868b9919362fd464c869b0da60e5c25f851d0bc230942c88580993716747424c99810e0a24074862a980f2f9c1378ba5040601ac0328bfb17f22f2c1d084f517fd20262578808905b20b420f4be7801a12bc0e78203174a09bc5f188099012177a5f1c01d002613bc25384a9027a2eca5e0c06700ca2ef41d08bc0976701948b28bb2901317743c684fa8ce7425c2c443a984de2e94101806b00d201945f28be3074208045f3426f840601ac034880907520e9c1378dab197a37042ec8c070a3509be101826f0ce6402406c913b0ce709bc1d483a71012080c035867319cd301e00e801308a204f425484768ce70074009914d028109be1d483a7101201ac00f8c07193219cc0ff81fb0f1a376c1378d92993301ac3c68ce6980f0ea41d38ba501b2031c03580b922e919ce10183a9074e2024006806b0bb20e4c3c68df5193208e43398c069933177425784fb08e9325e131809e990313d489e467381ae0354063806b0026007c2cd85490aa216448b18672980f036406b80d5018e01ac0108013003e152c2a9841f077e15f4339c259015a39247298ddb0ce632121d4c809174a080c006806b1c0a0ea42ec8ba3180e357c27885df00d601a46dd83931bd608e4640852684df09bc3724c8180d601a46dd80d701aa031c009801f0b3a15242a8859122c637ac12c80ad1c7238cc6eb8c7f03fe19ce2958672980f01ac70285d919be12bc0e7847308a213ea5d1c5d908e90ea689e8ba5101201ac0338d1b040613d46af8159080638141d485d90d3e1d6438a85d490130e941d18ba50406003406c80c700ce301c5d185d908e61144404874d08c63202404c00d04062e941d183a5180e2e8c2ec847308a2036406380671012320626f8d1c901301d4404800c97470e941d18ba504060364063806b00ce45d46878ba3083a056427a8d4e980f019c64b8463180d2e8e1d283a3174a003406c80c700d601a403391751a1e36a420f8ba30b423772603c3e701b2031c034806700b6338c64b8cbb227a107c0db84f509de16844168ca3199630f40ac808700012e961018b9f802600843bec51119560e32302c60508291cd60c480aa8e67156c290471d840244f234acba919aa0e9466b45af889e0e32101c6950042007400982030952129c1c681430b5d1826304843e840744f410145af80d601945da8ce907463392101c695001a01ac5cf871d0e6616bc02281171c9e35a41d384d7040638d22d7c71d0e6601a403385af07460e9471e8dc71a5214542318d97046e1df2399c0d5018e06540f7471d803a004c25484a702791a56006806900ce0194396851b173e1a5402283e717ee30845e18be901ee0a241d0846318221ccc28a911717be3be40fd823504511a565d2806b022e12bc0338e4f1bee34941d383dd04720a2471a85151b2a13dc34a8d6909ae1cd438e4ba5895e01a403383a3074a38f46e38d291bf614545d18d9709ee3bfa5d1c3e700b606dc2318733000303bc11c82890c4226ec306800100ed2e861ac8f78973f01ac5cf8ce9074a33ba5cfc06517692026231877c8ff301ac5d08e15074a387a3a2c54f0ff116be033806517a630845e184d708c62022022c06b00ca3062006c00d0b5e01145cf8ba3074a0e8c3a28ba497d7168420f47458e8a390c2728e3c974b2e7c5d180450a360e8c1d2917f1c792e8e0068045173e2e945d14bdda2ee364a5d1c06b1c9e0e9c5d18e34976f0a3c7924bb1a0e21b925d2c5af008a147c5d24bab846e3fd25d3c2af047245625d2c06b1ca9)) (q (ReplayFast.packedGroup 6 0x2a602283a500d601a405480bd22ea36bc7bb85151b0d02f600680a9008a0e8c06c80d7018e01a405e8e0b1b523ddc7958d831bba3dc42d0821984ea04d68048422817b003401a80a900ee02f428a8d2e817b03640638bea815302a405e8b9f0ff102f605e80d9018e019c09a85af1a2904d606c80c70b5e011489e84ed1c4a045e231874c817b1834318800d00ce016c05e871d1aaa1c0c68a40bd801a019c3068631008a0e9402d8d530e06344a05cc1b708c60532054c60d0c6201141d283a3001a019c7058e091a1e044405484f50ea6353c23186f6815301141d180691b520e9470486150c0618343508f0901b2035c063806b00ca007c21190f30b0a16847078ddd07d214741468239058a3c942b1825b2162374a022c0d9018e01ac02280a9017202f408b915d0b5e384a08bc0bd001a019c03580b91a2201140ab80691b5602a46408e1301e2045c3068218822f02e4022806700d6344405480bd1902384c078811709d6385c0db83dd026a13c413b8ddf06ae1d142ef427780d601a46d5805b04720a248bd411781720114006806700d634440ab8111022e385c0db814b008a02e4035800d0152019c6888157017a320470980f100d236ac74f861304333ddc28a8d84826b019c03482fa822f02e403580a900ce02f46408e1300d212bc3c591331062045c09a832105f504d60358ddf039e38041ab87d706a21a3c2ea4117808a01ac05c80a9017a320470984af226601a431e8daa817b01ac70a80b981520114006806b04ee02f46fb80bd017200340228035026a055c0888219022e3cac307862d018e008400980ab071a05dc39c4219826a055c01a806b022e08e4795860f0c0214546ca8c8703f6098c10d413580d6019c69240bd8172003402280a904ee01ac0338c810a2a20b409a815700e2348c6858d03017a346410c8c4b0eae146c0c4811319f10866033806b00d2055c6838035018e016c0438263080a05dc0958fb90432349c32e83dd216910160fd8289080a186c33182288a37019c03580691a0e0a246408d23018e016c00987570312146c67c864d0c9602240d886030186101c7d182c48a37019c035817703123f9c67c40bd86aa144405e440584c6026a09ac045001a02a413b806b01721454416803500ce04d407880770c1a18c420291371a16044480a909f230a13ac6fc81b702951016035851504ee00d403480671a0e368c088806700d601a468380f10e56016c41680770c1a18c428d8db7051606d431084050e91146e033806b00d2341c1aa918509d6052c0db8dc4826b003402280a900d6320413b80691b8244dc6fa40b98152011403580b9026a176423a804500d602a405c813509e2177c022806b001a02a405c813509e21764094851b06aa07a423980d5003a117421881750619146e0548045001a02e428d81570e8e154c18b87408a3701ac033916b1a4502e606c80c70172146a2fdc1e90ebd16be27a841c8a3703640638fe884ef09dc1ac8744896b153c2a982de84ef04a41ac80d71eca3de47a880d900d600840098117026a0e3483f85150a160ef46ca853f046e1e1c3bd877f0762392a09ace35074e393a05ed00d230902a6022800d00d601a405e8d511a8a02a46a58135096a09dc1398d3f046e031c00980ab00d603642ef877b095210743c1840b1acd12d6063801301590e062ef859d05b904d6035806719fa04440348d45025245f401a805b0042004c629808701ca12d428d861b0136027412d8b951a7e3ddc0fd860f0bfa18b41c081351abe10f41c6451b80d6314c072806719fa04440348d45025245f430886351eee405469f8d5b0a2a407c6af83a71acd12d60358c5301ca019c67e811100d23514094917d006a035c0638c4f0a36356c0da8295202a199c31c82370d1234fc192834b05b2096c13384b51a8d146e06b80c700d60d4c1848d471ede12d6034806b1a8a07fc14780e5010e016c12386751ed618442ff861d1eee1bcc69f83810a2a357a054c00d00d6019c05e8cfd022201a46a28129008a45f479582890c1a3cf431890151ab612d40548c53189e0c248418d468153003402280bd00d612d40bb812922fa01a46a28f2b0c2a180c144823901de031c00980a904b60c6416144b580d6019c67e8111025245f40348d451e561834307862d0c3203bc01a805b026a10f43328d5f070a0e0c04e86d318a6351c7b08d3f0e6217ea05ec00d008a00d4035806900ce056c28d85af0e5a12d405e81a91a0e348c68583a71e5608e468d860d0c1e3c243168665087a04d40058228896b0114006815b00d601a4033874b1b82348c6fa8f2b04720a24727872f09691d2e022800d02b603b401a806b00d20e9c3a581dd0cae184403b882d0ece3cac28a8dba8ecf01ac28a8dea8e7310f409a472d972e1d2c02283a70e7216bc006815b01da016c39681a903ba195c31a87028e9713543a5472d80d6019c01080131a361d9c3964b978e7216bc28d8045001a01ac0338d2302222e5c1a58f52972f01ac5cc8d3b174a035c06382d905c21544034806b1b82165c2ef8e5303220a5c6428087172d2e960358e4e973301ac0348dc102b604a406b816103363d345ee47398b5e0114006815b0e712e5e033806b1a4601a46e0815b01da00d4009801f096a3ddc6c9822104b609cc1338c851e9e376a25ac1a90222) (ReplayFast.packedGroup 6 0x12cc25b8b1490c304c40978860979f15642ae8a8c979b10ac8814bc98856440c2dd904888cf10fc23383a109b12f1e0f684fa8d6f10ac81f86b7087d2f062ae8e70977f04c40978852977b0c644804bbba14e30025d9c6c70dad2ebe0968f4a975b0fe42d14425884a1752599c55716652e9e1ca85208a6b140c2ae8534974b081c28c4ba39da6173c2df8a72973f15647384829952e3d145364803947223e451a8803030220a25ccc90b0632290a5cbc21f0a312e563888ed29263156c857491783760382486c05f1e2520c62dd855d0a061c7429a482d863a24c2409c29b05c12026404831d062a2432404c8fb063228ca403c905063228f23fec1d910a11bde37b85f68ff3171c2fa47f5952e2a4c5458a6d08223b223f4cfaf0b451f5e0dd81f28f8732a467784d719e91ec618a831d122d15fe153857e8f4f039c7ef47338b821cca3cfc1b71d410cae148832a81ab153406a479b807a325a3ccc559220d06ce0d9911a8f2f03ac7ea4795821642823c6c29f21591e2e0e090be8f0f042c7b84783807640c2242c42d0909091e14882468e3703cc38d471987c21c62385c2930e151c2603187088e73128c39c446587b21192100c1c704011dfe1508f648efb06f40a9477b824244b23bbc0ff1ff51d9e2a590728ebf071c80d453b8a763af23a4c7490eae02b23acc36d08b91d5e00c801b0eab096406f83be8ea7140c299474d82de0c423a4c0cb019a096401683be8d671acc3a4872c8e970ffc15380e08e930c6c2a9854f0f411d1e1908f468e8b103c26c46b38e5a0c6c35986f08e830c5418d87948e6b02344078e67103d1bc62a9854b0f3d1ace39a831b0d66154c046808701161e9c83a90768d670c5439a831b011a022c2a9879506661d0435987170de21d1487485308d6712bc044808d0d661b3c83284810f36130c3cc47458b72171c2e887a28e83023404585f70bea15542dc85c70a621c743d1473f83d2443a39cc16f0a351cd62a9831b0f2d1cc623585da8e5b153c3e3872d0aa61e4c15c87768e5f4124733472d8e5a153c3e3472d8e5a1cdc39786eb0dfa155c2c5472f811a440439b472d8a961f0a395c33722391c7682985d28e07163c84b85d48cef097433b46f787f20a9c29e857c8de707fc889414380aa050a369c31d063e274a350cc9518011a3e2e285bf0b862e3233ac10b020e13f2333c10305c1199618882671d59101601984048b2307ec14a82288af703e480e45798942146e2188498897f16ec305446586ce0f1c1d9446184163aea202c0e51eb201da1c9cd7504721fd21c8c1011f3d08061fb8493099d04d608381ed03ea0b6417081178952209a06bc57901be15ea06ac25104f902f62d885b51dc602a614e823280e71804330405b9f3e3aa4066804580360e62006c05b001a011403380730746347c1d280bd1a5101ce03380651785016e006804500e603640638021002610743be805a80e70804022800d0b22016e0338bc107460e9468e400d808a01ac054866501aa0e8c1d2807301ae003423084eb022e1ff2006c0d70152011406a83a3074a199403980691b7a00340ab805b0722045c6f68e3f0726138c2ef40d78152011406a800d02ae199a039c0a919020364063841d001a03540ab872b008a0e8c33280a9022201cc06b806900b61354274813501da045c6df83910a36119208bc00d01aa055c08b8044826b01a402d8d651a8606dc1f38463026a00046a440d5801a04a4022807301521994202815501aa2e8a1d4c3a1184503562ec806508e6129c22e84310cea12fc27580d50742304c23188070742036406380650042004c3f483bd181a0f2423d83a90e6a2f1a06ac4eb01b203540328021003a308c6078463100e1fa41de8c1f08f60f2c5e483a9031205d233ac06509ea13a44048bd48ccf11d408b878a8c17182c2f24665973e02a232ec4e90c7b11e426545fb834605d22d7c1a901e626ea2b1c2210a31147e1238f6b218504d606c80c70b420e4c09a44658352044423286350cae07740ef817f06963de4636451b89aa06a407680c7002602f423286350cae07740bb80aa88cb02e480a8812872306a407681111e5608e4144860d0c2218c478486f7072a0e4481e435188561822101c43b0b6d02a6232804506a20e941d180a91c7a080c006807301ae13fc28f851b1bf5147e0348dc702ae44da054c04508ca00341a88157022e147c02283a31c861e340544465801a0d440ab8045022e11941a8800d02ae1e2c3ac446581b2031c20e804506a20e941d18e3d00d2371c2b1846308ca173c38b86df0a2a365c11b84d90f05158e006835102ae1d3228dcc9b0bbd0d461a884058eaa01121a8c065008a003409480d5018e05545e9835118220e84610840503ea13cc276845f184e118c3d84405825244f4279845f0bf50d46032800d02aa2f4c039812901aa031c01080130b2207bc0fa8355228e01a403385dd0cca116413bc5b3060501ce006806500e609dc1a8815718010d4613b80671a2909de006812900e63284032804500ce09dc5dd83a51902453a13bc00d00e6055c5cf8065001a04a40398ca1008a459c1d08c8117fd01ce032807304ee1fe45ff804507422e7c5fc427781b2031c20e806500ce01cc5dd80450e9a300423184e9180502f63c680d9018e1074054c2030bbd01ce05480730e7d)))) (q (q (q (ReplayFast.packedGroup 6 0x295a2f2c7571dee1792575cd0b139d20c62a788308c13339c30448e791ce1d563aa8d0691cf0c5418e88e68c13153c3044acf86360c7447846098a4a083c6748609041e2b3c5754b7f8a122e92575c3af1936327c6b08d8315d62dfa6c1cbc91afd35866b08c9e9aff0c6c50b4c9f941e0c6c53c4c9b952e0c6c5144aeb97920c6c5134acf841e18241e083ed07f2419c1d78aeb1afe2b3c64f8aeb1afe2f2464d4d7f94f2358654a8bc915052bae5758a968c131494107860919d333a46adc5df09520f041e180dd175a00ac1bd836d19b6351613385189a7f0fb41e04ceb862a3582304c20f0c1233a62b183c291db0c6c47646c584860c42357cd5b147118261078d450c121abc3628d3f041e0ebc1e083c307da0fe41b68ce9179a12cc36787290bca0c5457145e58aba17042f24ce996d22bfc2ae838508163902362cce9075e3b4c18a870f0d8a2b5a674c20f075e2f24769870f0dd60c543ab8acc8d5f182410783af07820f0c1fc836d0d5e29f45438a5319d212cc1c28e468d5f1abc5408c9799d61d5a357cbc91da629dc362870e8c13182464b8adf075e35fc18a8ae50b7a0e1420590450d5e0f3a6bfc315155518261078a7f153a10ac52a8a91070a182476d4d75863628326b3c31b1439359618d8a149ac30c6c4f34d5f862e274a6adc3171395353e51b83171391352e6a38d49862a0c6c4f44d4793aa0c5c5214d4585a6350e5d683c09a7f0c5456e4adf862a2b7a69dc0df005a0962418c56310620f12697c12d112d349e1e083c307da0fe483385629a4730fc2318c46841f153c1074d2186660c2a68fc24320b5347682d832d0b920c1423082fc9a370c5c5184d19896e1792688c31f12051b16375875688cf1b7c36286bf0b8610a425b8466892b12542db4d0f81b607b2685c317147933e6153830a99d32a742ae8a8e905b20b4521448b8b8e17c2107c48b041e33e46878ce9228a342a473c31b11cd343e8a28ce91a0f239418b88f899f3122c107831d19d21d525e0c9fd0636297a48dc0510161083e107874d0916246c6838cf90916083c3a6891b1a0e14945e088f5863623d25e0c5df091a0c3c190831b11ee2f044774d0b86360c544734d07875e242c48289030aba1d5c3748727215e0c84186848d0bbd246e245891b063a33ca67ec3792229246e18e820f0916246c29286d292370c7c4ea85df091a0c3c1908bc11399158e016801b0ac520c606f80cd12351d5e281855d0a591d5618c88308e931d543ab874919f9340e18a831b13b133f60b790ee841f122c3aa820e99f30c6c4784cf3863e273a625c31b13c5256e213844092370b645d64831863e270a3aac02900561d52107c757041e00b42b1c37b06da158a107c3bf1d3a083c1038803871a146229ac0510155122e2928535228a122c6748808891714d48a2848b1896202229acce70a69179e1f684f68a6b14d48a2848b1896179c61288028bcf309418c8535228a122c62585e68a6b122c8a28c4b09aa14d4418891d123616ec2e9870d1cde256a625c2d3175a09f413f80510156032c07f858320cd256e18583211e8a243a418c831062a2422418c315121616ec2e9870d1cde0c2c1908f4511f914d6245914506320c7429a8a42905b157451d480392261fa618a89008bcf0c7451c453586160c84401448b99ce451429285350bbe122c2f3871d905a297a2f3c5250bce298c18e89348bcf090c1d7880905a62eb41df837b0b6e16e42e8870f0dd614cc2818a5d063a24ba29ac535228a177c2468c1d0f6114d66129145075e14d42ef848b10620c7438e82d3175a0efc3f4837b08061074084835f064216dc2dc8cf30e1e1c8c2e8895b0bce254238ec31d1896090c1d7831d0e3920c612183af063a20c4493471d8e3a2e6618a89148e3b140c2de871c906324a441889248a6b30941d7853517320b4c2ef8bad09160efc3f4837b08061074084835f064216dc2dc8cf30e1e1c8c2e88a9d151e179e2ae85e699e71ab41c283ce8a6b090c1d78a5514a616ec2e785351499309625085de9733090c8a283af173230944188c6c975b0fb45d64ceb8dda1c4476d4ce98bbe12347554ce78682172c2fa4ce588160f3a66fce2f1c5a0e847144cdb82ea0c42666c33f0615332e188830b038a05d265fc5950be132f618e8768997704c441e4cb5812a39a422b845906da04dc0174cb3989e30923acc095005e04ec3ac4cab8ab212ec25f4ca5823a04ea650c6c920b91b5654d8a891522155c88086d5194114d638786eb0a69328e18a8ad0994310442c44c6f804231ba64fc31515b12bae18a8aea99370c545744c99825e3d2a64bc31515dd1c7638e8532990b0c545694acf862a2b3a640ca99182e2a1a36ac6d50df531fe015801b028131be06c83c48bf30d042e585f897db29645f68a5e98db240c18c8a3a972b2fd45ca872498c3070c09081748b5b16b422046f786661bda627c31d18970c5448d4c2592120c645204c1f82c23076196830c97db2fb45324c1794fa1e6454e4c0f8e2217525eccbd91731303619081610619302e18a8ab4980f1bac37e858897cf12ec5f34bf58b82156c2f24bed94c21e6452d4be397c62cd2403c10b05c11ec63d8880697bb0c745ee4be7872a39625f1c55b165d2f7618a891097b30c7418a891c96f315642ae8b7897ab15642ae8b30962b) (ReplayFast.packedGroup 6 0x17e43ab81e502c20c34190882899e729d45348a4b15062a2454283b119e532ae4b78c81862e257260bc47508ad20a66408cab17461c3c38686c91cde20a460b8b9f14fe29548758a72982f29bc7a28a9a948f274418b8a3e83cb07942d984270bf21d5c09b8a470bf21d5c6de41e5895636fc0f28161182d0796488819d034200640f280ac982f17e43ab8dbf0956117421a85b3084e291e6558c171746291c190830d061605a42308a189b7f12ac22e87570bf236ec0b08dbd9902109c518870f174536ee3d6830d037e06726dcc29b01fa0b72523c70d1cde1c3c3648829148e299c7a28a7e948f3d5c7398a46982f2a6454a8a7d14a60ec460b4c81952a29f452983b1190132ae53a8a6915062a245438cab150928c63648db9062e28f45188e73146d36e64e789c51ce627226dbc4ab22fd0c3e0488093061d244e567816b159e244c0b481529b4703342654d999aba38bc26b8e3084231424108460b9aba38c46dc8c09035a1fb22fcc60b0bf2363e0b78ace8bf317e43054d6586660d723d6c19d034203ec0fa45f98682172c567830b02d217e412c90c70f5a339a2fcc3410616037c15384cb0bf1344614d82589943071c6904a258b8e442a50fc2a70be5244e1a085cb12260c0a3d6c4350b660d04567830b038e11843d6453b861614ec2db460b8956182c50ec4310e7205bc24e83f71a421342505c36d077d28162ac91788c17132430549f387621e6237bc31b1435182e3058a051aca1d5c18d8a29145a27dc20783b1141612c46508e668d9b140c2ae86cd215d182e30586f7062a0c6c4ee8d1d14251bde3058a050dee1d5c18a831b143a27cc3cc83b113ea34744eb49f3896627cc1d88a24943b0c6c4bc8d1d144d182e50287570c160c6c6888a0e8c1716ec2598a1f143a15643054a1d863627cc1d88a1c944b106c2058e5a943f0c6c2598a2513e2103c6c78a1e9b2707941af4d8f8b76359a6bfc31b1421359e2ad8eb89abf12dc55e4d4587621792502cd67140a35d250cc32d0f5928166bf8757063628644f783b1140934ee84c8ed29a4f156c2c446f78dee0fdc10084cf1a4307341864c9f8ce63b4a37bc7390dee28ae1e1837906f633a250ec4b30f32179451046f786361ce437b8c9f1e751bde18d8a1d0e721bdc2dc8a2b1426344650885bb0ab227b42078d078ce6174a515c3af0f3228ac2dd85d30e1e1b247338a08943b1ce437b85b9075e0c6c5068a19143a28165028cf3885a12ec171847c996b08241104c9fa0b60f0469d83c293bf0c6c18a89de98df1724185830d08c205a40b587ac989f04a40e7819c98970584567c34106192456121875986820c2a37bcacf0dee1d643a4c4a50e921d323acc3c10786037c016825920b625e237bc7590b7235fc1e083ed07f21bdc48a8c4b063627c4514840f0966452c50f4c4b8636289237bc6f712f1245618d8a0e8def1bdc69045b99a4e0f041fc83ed122a2e942a885b9041e177c25587b0969f38fc72883a3184525e618a8c4a92a32b3c67989048eb31ce456745b98a4a083c6938c6f0b72129c69f84fb078600b4015801b06f20db43ac845d030e177c2a889108b73339c69385b9075e254453e8a87153a12cc2f28a8e92a3349c1e1801b005a31bc1078c9f1a4e0f041fc83ed12f22e944a849799a4e083c5a783c3095600b4637801b12f12d3e2dc88f49483357c52049518b72313a3aac31d12a11cbe25d84b3169d16e6693820f0b720f041fc872f0bee0ccc1e183c10eaa1d5e25590ec8eab0db41bd802b01ba05d43aa8551062235145d6472f9a4e0f0c1bc801b005600b41e083ed0b7231bc10787570e5e327c1e083c307f20fb45d2802b01ba0ebc0ba830d064227546838bc79a2227324eac9d5063e242a3abcd2707860db41bc802d07820fb406f820f178e1d5a64fc4ab12f311d465a47578b72349c1e1836d06f20f041f680dd019a083c64f84ab08ba04a40fa8d8f0b760ebc2e7870f0e2e1bac320875714762a04447897903b201d40af4d8f94862954544889703b2102c1838d52993f349c1e083c30056245406e8cdb07860db41bd83c107f20fb42a8851904ce168a48acd270ac60f0a489c46106152446188830d054a09622dccd27193e16e2397c4a70e7e1d622dccd27041e0c741e083c301be0fb4016837906da24545e38ff90b720ebc39784ab0bbe154418a85d30e1e0c6c36489df13ba399c4ed472f875e0c5448989110e5e243a48acd2707860db41bc802d07820fb406f820f122a2f1e25384fb178e11740c385df0aa2096418849159a4e0f0c18e820f122a12ac41385629b07102c26c4d619b5e08e45ff4915875e0c54489891d122212cc2f289149ab703740ba4bc781ba129c5e346d38da6242247ac31d11e9349e10784a321d9342e1268280978f03341f68bc6981b0cf41854c0b8aa244d25e0c4a30862016402a845c906312cc36587251d9e18266068ed88ac7153c2b1420f8c1220c45e0820f0c1220c41e083f907da297c2a89067181520c629288309a0f15743ab8ef7215d33a62e485b69063083c64f883096ff2dfc12c4c9b94b2299452d8c9b14b9327e2a78d26974b1544833483199ce18241078831174a2abc55d8ab109660ebc2f28ab2993712cc2f24ba5862a2e9410788318a9e356c4184ba58c12298c1078a59075e296c52e85bd0e5e)) (q (ReplayFast.packedGroup 6 0x396e555838515752bbe57785d516ea2cfc5898c4f17092bbe38787170d721b7c5728f5515ea360c5964ae596ce360c58044059802101463c4ad59d5a396a1a8caef15ca2aec56a83511db53b2644584bb11112c5e58b84bb163d35160978ca8917f351445f84bb11753b064618ebd896222f275dcda122722fc275cc28917553ad602b81409d5b2b4c2598adc9d43102c588411f823e16da733c1c109a1399625284969cb72aa45698c4f157139662598b2315fe38fe2058e3e9ca710e424c4e51897e28dc25d8a349c9316f45ab4e4785420b824c6c31513190086128874d0a0a153412885410a8a0fe401083bc9c83102c5284e3f870a38f2010c02104a215343ac8ccd06160cf47e5909d0b2e029413f4e3b8b9a149a71ccad5062a29fa718ce151c160e8c6004e2b8322177a714c54d1c0312a42ef4dfd82de12726fcc30705f537d61b5839c95f70ec457d4df1863625ca523c0190282408a371ca470dc52e9e2ab8ba68d6b0c5453244158d6a10526f6c0cd09a5287e1a2816906190d0e1a18a1f0615182625d860892bf0c5418d895e9bd710ac304c70f0e1a1b24737860908fd37a614580f71de1375e6eb8a12990b321453e4ddb93020c6c4b64a0394060c6c5324dd7863629f26e4c6910c2d28ce18d8a328a3f0a1c28f4db78636296a6c9c31b14c5363e6c980e09aeb43c437d4b799aea29d24efc7f914aa132a357c9df0d5d283e5bc8a0f1705357e18a8ab09a9f43147334a47862a291a371c6e3147d351e78884da968712cc25b8b429a8b12cc25b88b89a4312cc6af4c83862a2b824f2cbcf0aae2a42371c31b13c9190e32186e295d704040d14a559d8e0ffc3fc4979805a10ea3a4c97915d513761bb8398879f0e1471e8e3b0792320a0f2c3cf1b1e29540f2874909ba12942ef816f1a42079426880cd07ee0c34882849d06aa16cc23785da945316fc825457181ba10721e7c1e5079e28a42b84d1d80ea308268dc2bb0572260a675c2bb0572261a64dc58b0dfa271437d46cb87ee0f021e7c3cf0d951c0e15c870297db156469d49c58dd639bc36643cf9a3a0f3a3faca4514b2297c1d88bec879f149451481e50d5e106c16d80d70fea27141e78d1a98df00640148140989f0e142058be79d9a3d5258ec4b717e928a626e8d1d1451290636f8704945328a452084dc92cb0afc4b24afd80a6068252ac16f09ba12940f28db714aa33a2508cf5715fa284458e4bcd85d20c2a514ca2909ba0794292831b062a35244bc89e513c2156420885c11d7212bc259874913b92ece1d8910094ab10e448880191a8929061a08c6e9453137468e89de941f155c5bd44dd8d9605bc60e8a0f14821b2c0b78acf14520794365816f144e283c2528749183a12bc2ef8a55039e351c57589c5148e103c26e8a0494ab34848828a31819a1342514c6cb02de30743578a0f8d9605bc60e8a0f19d5289e25290ec942f0fdc1df4a0f8d9605bc25281e521da277c68183150636275c4f289db081e16fc2e990450e1e1b6c35c84e1189e21024fec3851d651d260b784a50e92126a4fbc12f1d9527be1038d10879f10ac1c2840b079e3d541d886b917ce41724f5c16903163b023a7c42b0e9d0f3e1c2840b079d1d3e1c2840b07620f3e21f83cf0d631ac435e46f7870a3b7c7aa46cb8dee07943658571959e05840b4816b0ae2339c4fe84af0e9e27bc6a7842b14621b6426c8411148d1d3e5228a5914be2ecc52d46cb8dee27ac4f786cb14a62a7453e8a9507620e142058bcd20d60f3a365c6cb149229fc1c2840b0b76174c44589750e2a01d43a746cb981e1b2c4fb8161183a351c57589c507622f324fbcdd3207e29541d88a9693df292c53a8a8307620e1435b8c1f0d5d27ae0f28a4514b2297c1d88c9a8def27ac37b8acf02d205ac4fe8cea8def33ac60e81610dee0c6c5178a13144e375c4fa49eb9b9227ac0f28c1d02d205ac4fe816120b627bc18d8a0f0a9e27da507c31b142e032c06f829b054e10742d189f78baa1c3c38a86c90c0e283c51489f7142a28462158e72941f374c5078a1113da36f62078a198ab2162250bcb7f04b2283600c802d071927be60e8161063627bc5068ddb142d27ae6e48c1d02d205ac4f589fda0b611842e58a1893d707946e48c1d02c236f418d89fd13f2280c4f58dd789662eca6e4cdd7159e05846e4831b062a25e44eb89dd1bb70ec46ecc3850d6d15c61a08ce7223a15c42654aa3870a2a8a6ebcdc91a920c6c18a89df12f2275c4ee83b11791374e21590d49ba30e145824dc983ca340a6e2cceb148137066818d1a9b7f0ae469d4dbd863627ea6dbc509122135160a08dba9a37271c18b8a328feb1fd453d4cf38d6e2d9260bc15305f507966db81e497cf2a5c2598a7892270ec436a41e5922607925d9c3b108161b524e2cd1b1389287628185570a5d1fd64e48a79146e29dc15d84110aae37f236ac4d9176612020f2c4ab143a07922fcc3f709a107962fc84ab03ca43b426487f50daa115a414cbe714fe12c453946d5883633cc2ec80d710521b5406b8a4f152e102c545855b1c4520a65378a5114f62a4c54d8a8d096235123fac4ab21da17e42648433083633cc06b839d0fea20a436ac411182e29fc52a83b10da9305e2ac8e6517cf12dc2598a66905329bc53d8a9b151a2f3c5f34673881a19ca0f2c4ab182e) (ReplayFast.packedGroup 6 0x3aa4577827f21a211f42028e2b0d4111f623b847c880b11dc1838ed30e1e1ae470e8c791c56382c1e5840512e2264c4fb899095df004c56a821f1d520084252820f01d612a423b830704b602940bb82672196165c6ea8e1d1b6231e46008e27051e07fc2958f8495ab284c00984a908ee03ac18380a50a9e0a0c16a85a11f3e2eea509c01301d602942a785151d623ad418382810506092c16a8f9f21a23ac42548a13033604d42b890d1095211dc509819b22420e6c4e04a1382d20c2460b472f8e5e2c5c5b24a03862a298a4fcc509087d083e365820e8d1f1a3c72449ed992a2f2c67d8ba893d7153c700499d8122024c188443f8a9e10fa45ccdcf18ca35e23e1c0950f8522b6456825d04c631a2456cc5d04be35ea418c3f109a11fb606280d105b115960b68e5286a3037c2b242f385360a842a04013a1da004c07584a9095612941a88ad516260c5c509401389520794009818b094a03ac74e82551d860bcc72d87670aaa352c738879786420c321a8c7ed06a115c606485708c170c8473840138c1612a40f284a505e6396c3b38595095207942528e9d04aa182c17980a510621e5c009805502d2066a418c4a5095612a430581e505e6396c74e90d1106202942c284771b1231e46aa8e1f1b6238746f1803d01ce08d41448f1880273a7404987970026012c08680e0906303ac18347979ebe3a72305c0eb094a12a40f2860b1d3a0a6c16c80cd0f2e3d7a3f6c317145d1e5e00d83bd0d6f165c3b3460b8a0a153c28c85970ece15041b6829b077a159606682d881d7153c700854f200a03aa25cc03f0f2d03ae2a785df0c1603aa23ecc011b62378c11c899c85e7153c2b68bad0ecd0806014903681d703ac169832d06bd06665a28afb16b503ae23b81e50a0a14a425280eb069602942c28f351d3a3d7c103801300b20154025819b02c20c241ae835f13d60b5c2d0859707ae428c1d7820105e612e423e819889732cb45b38dd10d6d11f62ea8d9908fa1c3c0dc86c90aca280c5778e4485e711dc17989f91cb2398461383a71c850bce769870f0d920bcc5bc903f162a1202179ced30e221c5c41889ed115a0bcc2db84270fda12e2456c6d5115a119c45c4a03a07e280a577cb25070a2c024fccb2b16ca2c0c35b49ed93f238fc4f647ed863629641c28a4881d7153c07585de8f870db4017468b86da2eb41de40eb81d6182e0c58c1c8907003407040eb8a9e029471280eb06ba0d8416b84a50a9e07942828e9d0a32095c18485972146066c2b18057100510fe00c802d100503ae252854f014a38941a5858502ee079429485050a320dfc74e90d1183a0cb40b0818f06be40642d085970ece0ebc2b18201071a0ef401883d708ee03ac34584771b32267457781b90aca367461482371b9903ae075860b0daa0bcc2db8427087e1c3c7698cf2887f1ae4364843f09062c7a36acd0119522ed40ac8c9c8c171f0c68082f30b6e109c25c860b09661adc36a840b15e5182e53e812f164512e6769870f0e221ab435c8831087e339457840eb897203ac30581b9035635ba305c60b0bc632446138d9b1ade372c3f68e608c1736746148d711b9a3abc64940eb98fa363471780eb0c1512e66cc84b9184e366c6b78dcb046e405a25cc4b90bc636746148d711b9a08dc7ad468b965a1adc5b3456585320c9c2b2868d0d1533ce6798b2a8fdb03ac3f64eaf81ce1fb2756c11102993a76282854f0a8215142b68e5b8ac60ef2712c2d3050534067128bc302b63402712c15502ae2f4a581cb2b070a2c0a052c0a50a9e177c0c88c1c942727d45098a011d76313a1bcc379077902963ab80a49bb30c0417e8b3f8392054a589c3171435066659f8b131bb22dd2052c1991c4a02942a78e011cb63f4c23b8ee71ccb0c1c7184e5b8332153c70084771dce0c1c5dd4e2b9802378c11c8db09c4b153c70081e50a0a146402882211c563aba6f6c0c91bd9380e154823295eb17e424e4ae5855a160a4d7c46321711a864cd89bd0d4226ba1a8ce5b06a111f638786b91c061c5c36f86c915ca136423e842b08162bd2701cb67165a37447aa481990322f2a1dfc4a5077d345e7018e250bc6389a1dfc43902da0efc50b849c877f12947328499077e05b474e46a1934e1d3c4cc41998a9e40140cc42f79a2a30046f18db10dea35520ccc54f1c02345c0f28505208e1514868876700a63b9c7b085970bbe02b40cc819703220e34071830706de0c3423b82f70d4236c46008d891d72378a68bc053071a0084052854f1c023b9c28a8ead1fa2168477684a50332065c0c8827d060e43444dc836f061a0bdc23b8d17133a1a8445f4ead80a63ab42d190b30bbe06441884ead80a60e340168e011dce05dc2cb85df1bca09f40cc819703223ebc1ff8477061a0dbc1768d551c4a06b475649b993722f5c89c8d729e270c04788c1230b6d3c2677b85a29dff014c7c44ef7819603342c14ebb943612cc50949b993723aea776c3f108393b7e18a8a729bcb0aac119400180c2000256fcadf1511345e6d98c031bca345c37a8d569db3102c2704b17896e2d1258acb15162d270670f8e15074a3002416c82d147926e611d823517c126764e0899d137226a44c08879025e16f47a54add895639a4017813708b12b5656a8adc9d5b378c66c8db11aaa38946c48c011c3e056c07984d70fd9))) (q (q (ReplayFast.packedGroup 6 0x1c4c07780f1186e2e84621471381ba1c4c2319031873e30fa195c3e907ca40c2038c159185e017c03881bf18760a640e08c470bc60fac0dd8c2d01120694061868721a20cac61a44dd972603b461d80dd20fe30c411d8c3718723f84624908909ba30fa7f0c0dd0192036c2cb8fed0afa43447f05089834a0a641f4908908c6311c0e38c2d210a02243405089921a022c841d0d1186941fe06d90c0a09737ac618401f841630d41028c31005a009400f9123187e118c6238c4507fe3a5c2f781cd20961e2c816810c9ff30a2c14c8c371892042c1f98f8e9d4f00dc01c8c310a2a30f2005c1b500be001c3128f310cc6002c1174007800a001c8ab42c58b0e03dc14282a9054a30cc61a8ff91ff630c45db8ea7058941d61178637223141ce344902ea0cf06a40d5905198560bd461d504b81c6040c5c98107185e412c61980cb20ce30fc8288232a0cf040c5c9810b20bb0e946215051805a03341cc504b82b20a3c5d54f75839a17bc29e8f7509a54126032810301c1411e1d28c4309d23112822c1ab0516188281ec08b0522189281bc3db07b240c67b68c3e9f2b0a241478c371f2a30d2816c3f30bde13a42685029846e30e480ec2ef1865406e0348deb00ee30c40188205007200bc1b78c3ca02f30e480ac2ef18554036894909a9f530a141438289186a433c6194f27874244a461e4e3d86a630e2654c3e71952311a33ec1bf026919e61ac8c3880f706f403d45ed802e07da248c3a507422e4c7e28c3c858b097411a82c486470bbc61c42498a560a1c045824904ba19e4793868d0cfa188c7d48323058d08261748c3880cf01640d281ad035606a40d38c47187630ac61683f109d2019c048812109a2132c2f68491041238f27fdc235047230c45c98ff90c4e310a7fcc3a51feb3ce45c94ca987c20f6c6208c43012a32a27f4c08b011230d47f2c30918593f7e74d8c3e9edb3a6c6204e3d86de00ba1b2c51d06ca0fa41cb427384e63bfa475d1191eda422a472c8e518220e9471e48e587420e8c61048b790c222da43fc87f1fbe23ac09788e49fbf04ac09689c690ff21fc427813110f5338e84d8ce299db3f7c67683cb18853f7e1e683c71881053e0ac814e887f083421f4f8181163e027eac4c51ff13f361f586209f972194435813110993ea614990889a5f2164497812f120521864308d2f12153e9611983029f4704140244f9b994213427c6c4871c553e2620784e09f0b10ac09684409f0717340094f8185221a02657c26104be32ba7bac4d1094212727b8c09301220d04189454781a6034404a80930a8d3dbe0bd81dc8e131c247cd81b29b7f15646df4f639ec63d96126830a9ec700bc0b9830c9ec31414015825116ce3f6418883f902e60ef27adc093012a3f625cbc55307162e5a7acc25101aa3d461408f4f81fa02aa05ed0d1017a15027a6c4931d213d2e0b78c1c9b1f2bc46c74f3d81fe0fb420f4f3b83d213e279ac25120b5108626a84209d8306d47564d6594d20c5455f4935840e33ea484c935025e2422455c0ff09fd215e4448857026222aa45fc8bf1d82231a23ec33314aa1fe423e8ec68a771d7c29d447d88fa3592799c2fd0602072478981529e5709341884f29881a163a202c3ff080927fe4b082bf13fd3c9602e80ef050e030a790c48b1fca3b1a78cc4b322f13c5625084a902e934062558d009de301447c44ed180ae115a75dc5590a5d125624a83108c03198433186010cfe3e3275cc4ab08b93abe06b857d07fe17d274ec3ef073d0cee19d85f49cb713dc08484f8996b012c65a4deb806e37aa72cc23305e23b8a729c0290275045608a814c9c93046c0a94e458caa191c7df4e3f8ef63072715c3f7223d3896253917e9bfb11e40ba4deb847601da6f4c10b083d375606480dd083d37461f68a0a9b9f3e4482d4671986e30c43388c349b97223444484b7112d003e08081f48013002400788cc9b370a847c38e829b3302f486585189b1b0fac1ef84d898cb152c632456987d615a22f3c4c10bce125a6c4c4b109b535ee096844486f716d424c849d06f6285a6bcc3f7077935c60dc83dd205134067348456975b2eb42b6853e8dcf0f740dc8de88a3f15642dd85031da639c425f8dbf0e1e1c540dc86eb0dce181c29080630a3d301e07b83dd1de1182e2ac860b06be0abc69d452d980e14b267dc0590f8533ce033830d024200ba672c1bb0122042478a44dd85e21372654c10500ca07347d24c9d81260a8c0704c958226069c0b24c93836e3f3263ec10518d313a47764c658a0a150228dc4a30a3510be088842f08d1317641381e4823304640888440982f12cc6f54c019b56118c6d94b7997c214745fd451f8ab616f488085030a5e349c69d83e30a4607fc28f4b678a9a414228fc0f70a3d0cae0d8832a962705545894b25894a37f23cdc0e90f351e0e07387828acb12942b24b1f82361df2340c05f0d012c5e0d5902c962b147485d8f2104592c4e0d48eac9607012c7684afb9c020792578c2d10596038209ec0571d6204f2577c5c70be20ab43fc4ad5872a01d460c4a138aaa16224c9c057071925c626384fa8d4304247a0447d86b6101615090a886770cec19c80e0841f416c196826706bd03ae17685b6814b191c30740138eae43b4254847701d61294183801304b602942a781770042083c5098ad5043e) (ReplayFast.packedGroup 6 0x30bc621815907b61a020b3c65b1892192461f83f302c702ec6214127986e059c0938c330c9230fc2328c2b003a008c00f8163187615dc1eb83db1952091c0704577986e058c61d832b0cb631242328c2b035e02243248c3f016e043c00e8023003e3cc42318c47188a0ffc74b85ef205a1e2c6218f270219058e0b3832b024e30cc0b18649187e1194615801d0046007c1eb83db01c2310c0828247a12a2e4c37a8c2e82cf0cac32d8c49024e30cc2328c2b035e192461f80b7021e00ac00f80df055a0a9c61d8c35048e26bc0b383e707c211e46238c41078a15dc269465b8cb630dc1958ba08cb71c2406f8649187e049c6198465185606bc087801f053630d40ff865b0e162e846238c450cc203c43238c430cba059a384c649187e049c619851d08ca30ac087801d0046007c5d080e301e2038462183f107da311c3848c409743192461f83e908ca30ac0d780b70112017c3148ef9024e30cc28e810f0d021c841178ffb03f630dc61880750f3f3eac5c946a18c9230fc2328c2b021e0074011801f01c603c40708c4307e20fb4623879f1881049e014812701530cac0548c36824f058409383b705460aa414e8c35187626bc61b41278c9230fc2328c2b003a008c00f83d707d20f9c1ed8c49188e310c15586a11f4e03840828127172610e430a8dec82c7192461f8465185602240d7810f016e3cc46228463188e017c31486890c46191c58b832502c630bc1a581771f6d26be3248c3f08ca30ac04481af021e02dc7988c4508c6311c02f86290d12188c3238fe71f9205dc58b834b1f6e30ba3cbc0171d5119367548b928c9300ac1ce46378c6e1bca123c64d0d123dac324866303fe091c11482b71f9101f611c8ffb172601f461f4665a0ba2e4a232c46518760bac61c464f803a008c00f80e301e203841f98c4288cb04843cb40b7816e0a141dbc029046506ce62180c1987e02ee1d28f27172502de142801d004600a400f8c33052e0a241478c49186e30d405b80bb04b2202c2be40bb98660a3c61a829518760c2405b82971892007c05d8c470bde3dd421c84d2817730cc1478c35052e312429e8c410a520a5461d8309185a0304087802b08f606cc32786a9076e0da48918c3e816f30cc14b8c4907f231041fe8c3f06d20ffc623801d135e310c1478c35051230dc14a8c3b018202ec05b810f061230b423d81b30c92193c35483b708ca14a461e8665186207ec2ff803720322e4a4d7c2971892007c1f98f948f0f06e41758c3a8e37007c0a9471382a630aa33bc02d0739196e14b84630a3a41d2318c3df07d20f946218c3f1882025437c46158bc230bc0d480e3018a30dc155801f00da05640868c3905d230ec7fc834f06521a1430890c1209515e61d28c3e8ad30e9c61e836f074a15861ce8c3e89bb0a6c30a44bd811a3db2210c2a11e81020677c86f2803f12f400f8c43010230fc06e8323874e15a2078c0f101ea0c8a040c01f18860e9425e40718b42375200fc4bd003e30cc03081a500e230ec0df81c5039a15e46178c2d188e03b40448081187e137461c901f1fe630dc61e8289047200e4777408180e230ec0e28c2d011206fc61780ed039a311c0e48c2b210a15e400f8c33034a036c1f38463017200044d78e9f186e0a3c3098c351eee18546184071803e30cc0d280dd0192036c14a80811856070c0e581bd185a311c617808901da01c43188c370b42196c2b086530842077a2b0c01f186601840d285608cb70d2c7bc463180e2020461581bd185e03b40e18c2d0112072c623801f1866069406e80c904720d3c31881df09aa108c00f8c33052a01840d285850b2a1c6c6248fcd0cf518c60408c2b037a30bc07681c3185a02240e58c47003e30cc14a8061034a194c2b0c62104330f9c26e8c3e80e301c462485951ba9020606e80c9010201c4622815918923ef46174081803e30cc14a80dd0192036c2b08081185e03b437a8bab186e30c43c385a1043231122b0c01f18660a540d280dd01b618e474f86891df218c411b8239186230dc61c87870b423de47428267069630bc61a832901da022c0ff85e10ac23a0c6244631803e30cc0d280db1076164477980ef186230d461b861584ce1e1a2bcc1bf039230bc0ac8c2a8ad30e6c61e44dd87c63db2195c0f301de0c8e6178391172505360778dea810306f40dd8c2b1e1630b200fc3230cb6032400c8e870102007c6154081985e06fc0dd820b0625007e5c9808101da05641958c490cb608141058c31186a00dc03b860d0c2a18c4301801f187619dc2b4401f834a071400f908502990cae5c9832b09ba00dc83f8c3089bb056404080ed034a137403b800521991376038805d010206940768f7d1dde30b414c81c5187502060408b9300ea069406d8b93218243446188579186a08ec8148c4901160a4c61b8c2b18721c4c1748f7909ba310c617903701e206ec84286808e272e4c61c823b186e0d641a984dd185d196e06d82328af330c411d85699fc230da25ec081172501c662284bd00e230ba25ec159185630e480e80dd065605646158c390bb203b40d2805d039230ec14c81c3185a0224061865b0c521b440e58c470bc61c4c2b48529188e30b40d280dd08ea11cc26a8579097a11ec1e08c408e27147481840718656036c0de81bb038206fc6158c2d188e30ec0388c391866)) (q (ReplayFast.packedGroup 6 0x2e4c17883970d2e3a7c3438247012a30ac0a78080812b091c04a82f5053230ea10dc25b03f6086a10cc2f918660b2c1898c490a3a30fc1b282cb0626312417c8c330a3a30fc1488b93074e0862189c5971c8d0b2e17c8c330596165c2d082cf1892310c14b851d187e03c400f863106960a445c9805d06263a6c1fd8c41188e023419442cb85f230cc1658fed05ba312406f851d187e0e6c61e833906cb1e54621433985220e9c5c942cb85f230cc165833918860a445c9857905f230cc19c8c43003e3a6c18983fb06ca0ff46244365988e31041ec808d01e20d2c1488b9300ba0a5c194ce3d1876178c0dc86290d120ca2189c06b0626038219cc01f016e312428e8c3f07de1be4189c02707310be614e90cb21a20be462185a105ba154c14042f9858a0302178cc3908c64052162c29d024d0a96771823285230a4462482a5187e448c00d8ea8854b3cdc7938c4285230a9479b829118850a9625e82a51e6e310c07883df00fa30ac02f8fa1186e3ea41c88c2f0352161c26b86051eda3cdc8068c4285233c9c61f4247836e06e482842199bea30f2093c6770465002e61c8219186e0a74148808b045e419c0768069003e0bbc0938c2b1886002c4868f81210a02447d886f91a45002e085801f07ae002c7c742198522090c045906701da01a402e8007055e091c11d8c31205608141eb8219187a01643e1839b18820f8461f42198746086461f82a59fb6311a123cc37041230ec12380910625091e11790670656001c81786850d12184478f901b05f230aa117c159202d05b60858c4302a330e4093c2f10ad104962828518816f165461c85270bb23112059c1090b2a0fcc7dd40a98b2a0fcc6f440958b420bd44038c3b06963dca040c679185d01f6003871a803b042c2104009801a002c00f800905423e9a005c007004a0054013809518820f848928c3e801330bc5c98c3700120f5c00f80e10dea30cc30a800b20821602005c3d7003e1342004c2ab0dea30ca003c02b0c9230fc0938c2d000e0f5c1f383e10152311a003c127185a119461580b7021e0074011801f000e311c03e800b0012312412383ff01c2020462190951f6204146178c37172605642d740a9824a3102040c649187e005c1d2864c8013001c623800b024e30b43248c3f002e00740048c371f62310c1d28e89172500263248c3f076e30cc28e8007188e002c054807d08ca30ac05b801d00463fec00481a9185e0e448198664801701f41db8c330c9230fc2328c2b016e05b4040822f189214740058c3b053e0a9461b8c351ff60b145db8c430cd21a6c85d83651882133461e408180fa0edc6198649187e1194615810f01660cac61b82a1053605446248c350c721474040422f80fa119461580b7021e0ab41538c3b186a06d47ce416d80fa001c6238127185a119461580b7021e124c620808d02da08bc62482ad187606d4798422f82da049c6168007188e124c620847900fa0edc6198649187e119461580b70a3a002c7c98c3b0a560a9461a416d80fa001c62384651856043c059832b186e0a8414d8151189230d431986a30aed01f61db8c33000e311c3248c3f003e311403e80f1065602a46218c3701be13a4150829b0996312461a851d0de6460c2bb407d8c9230fc2328c2b188a001c6238127185a0074011807d035206d46178c3b07222e4c0b6903320b905b627580cb01be1e2c748833902da1f5a03ec649187e01f46248247072a119461580b7021e1a0402f86250cc60edc6198721045e07ec61880751fe901f603e83b71866001c6238127185a192461f84651856017c05b801d0a3a14f431287210cc63fec1178c3703f63ec46188c43074a1e7a29ec649187e0edc29e8c3280fb0edc6198649187e01f40458c35054e312429ec51d0e6d01f629e8c3701960edc61984651856017c05b80170c4a198c31b8c49054e30d403e8ef28c6f192461f80b70a3a3fec116453d876e30cc3248c3f08ca30ac02f80b705420a6c6248c350a3a022c77a86f2876f001c62383b7054630d41558c49011602dc14e8c3706561194615805f055230ec0da862b0d5215dc314868901be007c29e8c2f069e06d426985e1065115de0938c2d0c9230fc23c84930e32310229ec3b7054630d404580b7053a30dc19584651856017c1548c3b036a18ac35482ab1892037c0038c47024e30b43248c3f188a13ac0b38e91188211e438c416787ee3d32092c493077902a600e8023003e038c07880e107e2310a003c007186602a415483b68153001c6198029015230ec0928649187e043c2328c2b036e118c05b8f31048e312417f85cb0bc6206a092c649187e043c2328c2b192618d40038c33036e017c092903d210504960938c2d024a0cac61b829d1cb1001e0b38c370c9230fc29e8c490a3a15dc2328c2b036e118c05b810f0d42001c79845778c9230fc2328c2b021e0a6c61a8637192514f60b38c3708ca30ac0db8649187e118c05b810f0542193c7988247824e30b4015824682cf005c326832b08ca30ac0db8649187e118c0938c2d016e00ac11c80090a3a31240b382478116023461a8c4107f214f40b983c482cf119461580b7036e192461f8463021e3cc2004c69900120e5a093c1270cb631242328c2b035e02243248c3f016e043c00e8023003e0a84327816701c24124083810b1726) (ReplayFast.packedGroup 6 0x297214ac56b0e550a461f683bc851f0f8c8484275833e013c0ce41a180aa01440d0424984a23d840108cca848f3ebc572830a823b04740ba422f86ee0e72116c4b31a8d08ae2a283f9223d08a63978b848437153412882808433103c2c4420b86662952104c56b0be506ce60e905b065a0484868830282db15bc7f141678b4e11020b1c02b003604ea0a8c151025a04bc4834151926604ac530414f8962353a0a5cd1319ae055c5ff412789622d7a078cb6316862dca070ceb11e2903666f28540818f0b4c1ad40bf91ca0e9c60c40bb8b921dec17f40b78aa2107a04ac3b105c61202040c5530a3101f6216860880d712ac838406990722c9465085f880cf073426840378a9a09442a2401f8b620bf2005c2ad2155002609f89ec800b0a842cc82de8007035c2c083f90a89000614880030002002c0028c37021a0a340404005800a01ac6194005987201f461582911726000c61781590016038c0048c31006e000414a8c3b051e30d40028f7d1fc90026000829518760a2461b8353051e30d414b8009189100160008291172600146198289052e0a541478237186e312461d8c35186230e41a980098b2e001e13382da800b00041048c3b05160252001c00b020e30dc7d480018016000400190372129000e0008291000e002c0868003188200147ef400380fa30ac14883e507c6000a003c001000a30fc005810b18860f647b6400580fa30ac005829107b60fa41f38c43212a000e6248009188d00060028001041230ca000c001186207ec033865f000230c41488b93006e019c03e8c2b0016038c066806900ed000603e8c2b0016031c1488b93000e00040ac8c2f212a0e9c61e80031df2007c045808d186a24d4620401f85222e4c005807d185605646179095074e30f40719117188e404c2bc400380ce002c03e8c2b05222e4c0008159185e42541d38c3d00b208a41488b93074e30f400580c7018a001c0fc802f074a0dac61f4001800a3fa4000800b00fa30ac0d48c2f212a06dc623829117260e9c61e8491202630fa000c01f186e019c03e8c2b0016038c0668291172601743128eef0002198c001822b072a40c200fc067000a3fa403e8c2b0016041c61781a90216310c07180cd05222e4c02e8eef0072007a033c00b05222e4c11c8c370216310c00580cd0522019c5c94095986e01ae1488b9302da002a002c07d185630ec0da800b01c6031c1488b93000e01ac61980b7011602340028c351882082c05d8c3d19f630c404a8c43212a042c6178c3702b202fa060c4eb02cd02fe0a58efd1bd502ee0058291172602ec61b810b074e310a05dc0b7000a01f461581b500160a445c98339212a30bc0ac814b20e618e205bc0950016038c1488b9300ba310c84a810b185e2c5c61b4095852205445c9406b80fa30ac61d81b50016038c1488b9300d620ec5d58239186230dc005810b036501ae03e8c2b001603341488b9300d30564617909500cf0e9c00fcc3d073615e2005c01f18860a445c9814f001630fc1b5800b0ac1007e0058e9d187d002e00580bf00d5002e03580bb18860a445c9800b00d230cc1448239012a02dc62483a3187a08b4334868d00ce007c58a8c4107da374420f85291fdd007e003801f02921c4a033c069186602ec621809505222e4c0058239051208b4334868d00d60cac05b8c49074630f46228007003e2eac6188067185e054c61581b7188e0fc4745878b0b0a17842b340958a3a020605b8c4880d7002c0348c3305120a445c98239065601ac624851d07d21cdc390406b817602dc621406985222e4c0358c430af201ac621806901be0a441918b9280d701ac7e38c3e80d701a415182ab00d602046208c651ba1020603482a3186a0aac624852b00d60fa41548c3b01be002c19582af05222e4c02e80810a2a30c43388249069e161404a8c2e81030a445c9823b010101ae1488b93074630f2034c06900160a445c9801f00d6310c78b8c4101b230fc060823b218230c206cc06b188601a400f83ef01c2009c73b40c180d6310c034801f075e030462383f1193a038461a80b7189214ac06c83f105222e4c823842281b302dc2cd85430f1103060358c43001602dc6228c49048e0a3419582911726017481d867b0c1a007c8608c311bd603041178c2e81830a3427a8f2f06960b242c2841a80d7049c060400b986e002c03582c5186501ae1488b9300d608dc61880d902c6310a035c0d9188603c461b800b00d6086400f8c3904ea3e4410d83d707f60fd41fe8c31188e310462481fb011a44ac14b8ef90596233213acc3901b2310c0788c37001601ac10c82911726017400f8c3501160a3c5db8ef904ea1e1407083d707f618a462382cb8f0e445c6154275853e0c2a10dc0d90367310c1488b9302c714540a7c3a71879036661b87950017002c5f581b2812b108c27a8c44801730fc06f800b012a3de40b14095812a0b4c05d8c43000e007c20d8f151839025606f82dd05222e4c2d0905c80e71b442b3400b81be01cc1c080df05222e4c2ef859d096a09ac13a8c35186208dc6198c391d0a0d4c617800b187501ce61f82911726417410c83d701be036406982911726007c05b85a11f4e0fb462482dd188e3104753807281031454618407384b6020461980731862137461a852b0ddd01ce8958073043502061b48f790522))))) (q (q (q (ReplayFast.packedGroup 6 0x19f61ab867c8e43041c40946738ce6173a38dc10b1f1d1c6678881528e27140c5d34711894e11ca385c76f03c91c262a685408e0712843b746f9894641f237bc5bd0aae0f5a379c4531d691bbe25384f68dbb155c2c446db84762fa236bc05715f91b462188e6a8d8723cc18e89d0858b0ccc18782c48d83434417e46bd9afa17646c046a18762325a34cc69902fa05ec6534699800205e462b468f928624ec25d894e8d1b024448b464d9052193453a46878942129c21d46858506239a340c10106c1097612e8c5a891f021c0468c5086f3123c1fb83788cf328b415b8aec8ce306a481246698b6e199621c8437005d0f6e55b831514c10f661ed83df07b23932331c50506010d962fa84f906ca13da0b3c6b902cd198601b83f916cd035606a821b024a03f481a465f8832168a32ec453027d029623f80a500ed196e5078b7c8c9f024c3a5464d951212ec53446379db6414c50e46319ece0c0a312c5b908f918560a8885d0262224a304ccaf0001180625084c1093510162f984050be901de01a80ed02b601da2fcc2db1bc10a1e04582870c4917a607680e518a5179e1288c648987172c26185f48b4f170425985e88b3b103c2c7427b811e09ea2bcc23321a20a7413d457790c222dc49b812b14c915be07290da8ad303ec0f645678ace2424096812b14c5159e45a885f0262225204fc0e7013d15862ad82188a8733446a681551a19075e46288a103ae217229ec315008514ae3978b748827069c209436582120d92189c5c10625148e0e6902c89bb170c68c44db81163c92268c1c11fe112f625085e6896b15245d643bf80520efa249c3e1228112461348db8800b042c002447f82f23252217c5cd085d11f625187bc88d303fc81a406580ca2c0a232c54f100511060798b16877f005c1df442f8b761a3a214c3ef05e1108e07d90348827039c7b74115835e04521dbc055005e04ec84683891a0102fe47280bf1c690dde8b88e128647129c23584f6826b16c411740c7884a3b72021c04306ee2a4a021c89106462a5409a8a83008628f40ec85d50e2e1b7c0634323808604d419187b1076e104c21143b795160ddc54981351506104454b855b076e1622209c377152604d42098a8286ef010c51e87b1026a0c8c5418551228a293c8028a7914be0e147aa86b90db20ddc76c442380d6297a209ca4f081e0e142098a79189e3d5425786bd0916181c5094413826a010c3d88323080f129483843b7826a2a0c0218a3d0e0a1b7c270837783b2224219cc4a518b90ca625b8f7a85f31544802404385f22a5c5368043152604d454184b7149e103c26c86d71cde2c7454542f9949e0ca425782f9144a2a52194c1351506010c549840f09b21b7430382f9152a171c10c855520850be617c8a6d0b7e04d454180431526293c20785cf0e2e1b7c26c84af066617da17cca6d0b7e04d45418043152615542088d06818f10442704043826a29b45418043095e12dc8868a96808704d41918043018e41b40e78a6d1506136c36d87111cda0be2021ca6d026a2a0c1908043120a0ccc54b84b71e8a1ca436f8edd1121010e0218a79026a0c8c17ac5512289010e5368135064615441a58a8309620bd46c481cf22de010c17cc3051529010e0bb81351506010c8028a5e85eb29b409a8a8306421b5c7378f45066e2a5a14dc55b05f1010e21485bf0ba63d24387870d0e2e1ae436086df10823acc234842f09b2010c0d48155026603d43178fc283ff17646a94135826a1ec41bb8a95112204d419483051daa13ac2358423027e27b47d08360829301fc894845e826b0edc09a8377152a1f043e2830508f904d65458a97026a12a41bb8a95065212bc19c8a9317ea1c943618149080613fc2358a5f1dae29b20a4c33915260ca42578a970b82359a09ac1e9147a22440f38329038213ac276833915261efc4bd82bf14da108c7cf80751d8a2fdc610814905b604d414d829d080e104c12d828517de2fa40ff82f48847108c2208329039629b444881531516005c0158e5f12f63aa456a444189520ca4275877b1ece046c0ce44239c7e1ec2210cc6106190dde19484af06ee2a5c2618a7914da10b42df85d10e1e1b24625847e87af42642e8437786722a4c19484af084612fa194cce7152e0ca454a889106ee1084482437787020ce45498329152a0ddc4e7870312f50ca61eb8a6d08d6297c22083290df9110619c8a9306ee339c54b85890847156c54543f580ea2ed21ebc3d7147a0fd476a8a9487eb22441eb8a3d07ea24146738a97084316ec18f89cf0aa6177c2e884a709421c3c52f8a790d723e121fac4a91e750f5e1a587b1076f1d241c0c5531c010dde19c8a93081a293a1b2c3f300150ce619c852515290ce68768a4f151616f425384a114be1bdc53c432b894e43b2194c6b913fa293a05fc0bf1c9d0c8e4e7831f03ca24120fdce5b083e13da01ec23503f6098c074803d0c010c4e281855d0a450c062a2853f054e160217ccd750b110bd60458f0685e313d478d41438402050a0a0c05708a63ac40a042e38a96079205dc305065a02ec60e42a985fe0c0415482a485973504682815917c10b2618a887a858b0ccc12fc25f221504962a58124855b10a42df8ee084bf0d741ad84050be5025e04b825f11710a8e0658d0e852f34bc14b812d0262223a14bc8af0256) (q (ReplayFast.packedGroup 6 0x23fa62cc1030505315e092844f0edd314e18e88dc83d707ac0b646818d023e7a5c2c5850a4d272e2a587ee9203272c480484f970a0c7418d884e970b21ec18f885093970c7c18e89ca84372e14029821a989b15ac6264c4f875e313a628d0d104622182627c5550ecd2f368688bcc989b1d9c2a58bf30b460d4488f4c4984de14625f9c595099a1d9a5f2cd1106a60c2a127c4a1093108ae127822a95d3165405f49998fba19a24b5c0c91b45230646083b1115109ae1358f46813323844cc809912d52b4e1c98be5046a2fca554c41110e919c65548ae907622b4a144cde31c2a35547058e1d1b6231e468a828900c60f843384c478aae0ec42964c458a92434a621cb4306bd2906520858c98832bbc2be4c3f873e0df217fc5cb05fe3d9c2fa4591a292455201ec03d0b212e6e65f84fa837f06fc2fa46f598b231cc5cd8c630dea313261ec6091959080e1b782028aeb0ef4715857486030ffc1804c3b81b6096466641c983920c3260dce9b1f3214fa609c3ff09a5229e4538b9a97c7160c2d14bd588fa22fa42fc17f10bd003e0df800e8f1744843c54b3396662f545f1437d8b6616c41be4c09819603342c04b33967a2ccc59c4af5941e2e024d6cf5104f9151e2da85470f0d1cbe7178c09074a38b216fc0db01920b7a2bac5750bed0a6e2e0829a8a572bd424c42298e5e08a429584b116c1229e4538c8e932f33b46718ce0932b26542058411132d26564d6840d13292f0e694908f178523165fb8dfb074a37da453c3a5190d229645388c5081a2292533ce9b214a1d9a4b3cc1317c11c063808a66914f102c20888a6921b25ac4b38963121a25b2609cdab074a36ba2a0c0030a810ea660983a918351b6e36d913117be08e46c046db9b4a1b6c6bb4c3997be365c1d28d94986f145405f4c359cfe3dfa619cd85074a361a618c0e71e012e0e5f48dc3074a371a5a6cddf1bba0e8c5f84b438196036c0f749ef84ce27ba0efc0ed03bd190e1f884f886ef042c808412786ee190c89f8bfe81e3049c0784b259fb6429424549a793320ec44d340f1969a2e0c25d80f0824f2d0c09380f08c8745741d08bf88c030a842be43d583060f52270c4e10c86057a13acded09f907860b784a9164a180433281e104e9130e1a084c2884b109476c4c2f8b6a116a616c4a502de0dea10cc40f04323e243a2858f1b1a0a340d68f02811f024c047828098573b9c5f04bef8aa644d25f5c55921ed2efe51a831b13b51fa618c87e8976f0c5452d4bad8636010a5d5c31511a92e9e0e9837485930c5c1644a09856e28225d0c2b913b52e7e1c086c495d73e7c773807f15d52abe00c8ea8953f2efc40448b38632235209bc139026e1f72373c55917da2e7c50286e70b11185654f83b1155d054630a81511165253620886dc92331b34570490f946a0c7448747498f0e09348974375923207644a6417186ea115a011c02302e110fe87a8748840b081421f44d1894a41ea247c10909a10efe01583be88a302242474195832a114409f403d851200f2115c22b0a812e6602e8eee812f0abc04b4b9381e641125c2c54d1eb129a61878cf290530c3c41447138b8a1c4a3fec3190ffa24024afca69123a0c7c4f446c592be32aa299c6c50a652d8e76590811f7e374a5afc55909b910b65af842d16e52c76636831d173105c6185830d049605c424148d3863a0c6c4694b1796062c56469831b11a92c0e18e831f12b929a618c831711ed23be534827c8d071a0c47740fb81f609fa4bcca0520ee12bc4bc4afd894e41c2578cded09f5273607f85348d871b0c4e6831f120d04c6098800095bb0c7446b4ad583d20792536d0d114d92a5e09182fe952b172c47985f305560c0a1a3c3470ae644724e6c31b0d8523be4e6831f03ca240a341c31b063a079447745ad94a2010c1d88a7a85cf174c38786b90d0616b41734a6d94da08ca549c0cb1ed12a2e34384fe81b3434406c4a838ada447a53cc989062a25da536c29d04f9297e52f8abc94d314d413f4a67a1960d6a448c5cb0eb2118449a43498b960d2444840b181620432531c0c9019a133a518c0c91461297e18a8a66947b072c6fc433d867a28f2527c33f061928f619f8482945b260418a898e944b1dec1864a139a2605645ff49cf9da211624d7c5dd09fd25ee2dd84b31d6d25e61d7847c929f44341ff872a92871084181493b922e0c3249acacf0682245e3bd830290770ffc41d490d896e12fa3a3c2af0e8d24262c4828b01ee35c2482c55105f20c2c186913521a23184181453b8666172c886853b0e551c2e17c84ab0e1523ce75785f291cb1e1c22c48cd8bba0a0a45bc0cb201d22be06680dd03d9224626385f486cb171c1b2848a90c309f414080fd05c102be07e80ae8c9f0794473400d801a193a346c00d0d1919a600686688ccb003433242c5801a0b121b2c00d06c91016006840484bf003412f43b7801a0eda0b6c00d02d921060068f16803b003400e400b801a002a41dc00d1b1d20a60068f628fbb00343ee4813801a373a19dc00d0675202e0068f209007003457847d7801a33923e2c00d15b91f0e0068f908f830034843478d801a1e323dfc00d10151ef6006903883c300340f0479f801a3a5a3c4c00d1d7d00be006802e8f0f00347344785805225e23a5c0b121fe01440924749801a1d3441c824d0cc9) (ReplayFast.packedGroup 6 0xc1c8268fa100fe3e7c7548cc90192005c0aa81531a11150e0e7807f0a863e7c75480c9002e054a022c07f008a3e7c0e780c90a861e5c0a940458bb23e7c0668045020a44a466f4045808a3aa21bac37503aa2e9c56d4a2797fa300c23d8bc493a314944f581e50a922744009850d21da15ac199853f094a3bac14883bd06a231124e8c9eb03ca14944e8856b00252746513852513d60794009876713a217da5d0c237046a2fec80c8dde84f33bc413c8e7c850f03a4143472fa1a21cbc06c4a099346282443e498581b62612504c2bf056e22024d1c2b9056e22824c2c0c905c1258e5048963130a0aec4d14a0994122e845624be385b6201c0858be29877037c7c34c279ac635a41d18bd2901716644054c1b8aa23b9c7cf82d505052f8e06f80b697b733f41de4bd1820e0b825e7cee718b23e7a488cc3b02ea244214fc29f1d8d282615f8a08972f329c5e8815719fd176e2e485da919733545d483a319a522f6465839511792e0e7ed90a50be12d3e1f9848a96870fcc2c043378b960cdc17e4ae38a961502295c4a50a5526de6d583e71b65269666b8cd30742335243ac1510aee156c14b486790ea218c15d886686b726dc4d2809906b52b4e620848a952f380c6f28ec69507154c86882331b32032c4774a6da1a2380c18543a987522d3a534c70114d9234e25988d287530ea41d283a71c6d14262a98509043a14623c3c5b5172e1e1a50fc163224d03ee07d88ee940712cc7668eca888f172c285844693ab2a5c2db4205840a08ca4e8c5631af11cc62e487309397084c09249c983ca16a22a0c5050a81207625984d88f0b12dc26cc4d9103a2fd2152c2330f0a0a92223c4470b6d182615f82b713a10006000860904c6331217fc02905fd253e886822919e9132e4a784cb22190e4e19e839292d72b8c18a8a8e9233280c55c433d8682417a011c33d0045245e6e5888d0e8a221220bc10b0906105c16e4905979e010a2c1c0db01ba160a13dc09304f50c06180853e90770ccc50f8343221620ec2f948f78e2e1b7c38a86070e1e1ab4832821891db272418e88ed1391234e25b893883d7078c0f545a98b522752331c54b0cc5204e0f286c28edf172c49a467d853e19f2331c0df0cc50ca62e183288d830cdc2e58c1d179a245a135d005065a09ac82d46438a9a1fba2d4c31b063a23da2bac55b21ed151e18d896087730ee42dc4275884640d423482748a77014c141421b95ce2464576403d843600f4230c5cd060e0b5a217c96b00190aa66288a6c8457190c27f421b843606ce2e681b284370aa410d822b0b960e4e1a0905486c333e4479435b872a321a115c22b055200f42e588e7068224121acc5050a9615145418c6485af172c1a086c10eb108ae154822b04360b5c2e583410eb20c0e12588f285af08ac15489f9068e08cc2e58341159e339c413848912850aa6217803d04361744137c70f0e1a1bac73787b117b21b3458e421b824a086c115c03d11cd04de1ca839315a62f6a087c5b5026e3ae2051c5b5055100f6051822b021e00f4168894f183a05a4409403d807a2244115c5cd021e06ce0098526821f028c2e681b31c76028c2a7810f007a08ac2a791350bbe0d6416b8f9f059e416c60e8b7f18c2113c22a86d5109d08ae196905b183a44d42308c6105f5043e05185cd021e06ce1698526821f028c01e85cd20b634445068509189102f62538af0814702f4051806b007a028c2d481e4814702f401e85cd021e154c13e828301460cdc395910d129e0d7c15381c10f79028e2a987ef0aa60a0c05185b1010211a481a8f090a4d043e2e68527007a043c2a7832d183a0d7c29d81bb186a2d0c7518be2821f0cac05ec5cd021e02f42a982830aa6316c29340bd817a00f40f2810f817a1734087855305060cb405185b10102108c8368526821f0d6c2e680bd007a0cb482d8c1d179a1dec18185b1189228346218258818f054443f82b9162d028e82d824d0aa606cc4ce832d14da250c18189990146149c747906c817b173413780c70b9a14642d881b30179031e75885cd018e154c05e40c78a2200f45068eb10bbe307461d8f14817b0cb42ef835f09e6324a01ec76f0b9a049401e85270a0a0e2c4e5854b0aea031c2cb853f223e03747a780bd0b2e3194092901907120e2c14a84c90a960d2c19685df183a095c5348c5708aa05d417d810f06b21b5445f8cf51ade32446968c2702fe3d4a063c5cd024a00f42938575052a272c1c585050a96031c141822b06c2108c2a380eb20d9031e2e681250a4e14142a589cb0d1615148688125139617342ba8295007a0e2c3b7832d18ae0d7c0fb86db11a621943268977018e23524e5c03d0946173429c472f846215021adc32d06b500f601e802101aa00f62a585df0ede17342938c4d095a1d2c2a58505024a283406c8c1b225211dc1968c1d091a1d9c2cb85950db62e0c4628c390e5e00f4453476f93961dba1b0c28308460d8264ac33704bf172c12f476f9c7604942e68eb10a961dbc6128bf31927307478a81c7037611cc27e4c798a964012639c2430c6d31b62058b7c98c710444bd4c5d8a963802626c54f024a15d400991451899316e009837118b515d628281250a96004c8a2856b17e614fc5d285630ae9316e199906c8aeb0ccc2ba485b9932216a299c3b102c214ca4e4c9c9063e))) (q (q (ReplayFast.packedGroup 6 0x317c0c98d41031a34cc0d3804f02ee03e402f808308a603cc7748be081e7135404d80ed03ba195c32c861101e635cc0a68da11b621ddc80440f39dfe09cc13682791b42367c4db84da8107017c041806d007e317c0c983df01f100fe07c803f1b5203cc1cd83df007e36a407c8db10a224022229c4a907d70fbc26f43dfa21e404c4b3439b81e605dc07c81871a660e6c58f8d0487370d8c2298daf17c2039430b90931b5a3a6c4b340f3807e36a402f83ea80f336d41468da0807f00fc07280e707362f8201fc0f900be36c403c8d05009200fc1bf817709aa026c02f8be1074e36bc27a8d4103521e9c87e83ef083e1e541ef8da080f336c402f811b1ece36cc03c80f317c1114e322908a81f303e42378db0882b149c071c5a101c503e607c8db087d7015c74340f981f236bc2298da907d3017c1d3804917c10b2e77381ef874e2f820d2c899062a222207cc05f01f23f4c7d190fc820b026c26488bf1b6503e622a83cc8107020c5f0409b9b6203e46a0805f03ee36bc27a809b0ae207ba04dc0f91a8207dc6d784f5083605dc1658c5f020a2f8401980e500ba021c0fb8daf01f235042c280b30b4236d46d0828d07be026c30b861d0c060b1c1a58f2f091e06947e68db287bf096c13189d11ae50e6e7968d4085970e6c07c8d410596065c0fb8daf079b3f4420d439b81f235040fb83631b5d0b2e0fb8daf01f2350402f82cb03de0d8e27a8db085973b9c5f080f91a8206f468281571e1a32e20fbc05f03ee36a40418403050f37d44b3426582361bca0fbc05f074e3e7c5f041c980be3a1a07cc0f9035704145f041639dce317a082c05f1f3d03e603681cf059603e40e4806d039e188207cc06d039e1dec16540f382361bcc6d4803300da43f41d38e9b1b5e39dc3bd8dad02c634cc0bb828e81c714544dc405f835642940d580cd1b6a017c1cd8da880bf017c6d980f31b5e0f7c07183a717c2040c07c81011b42317c6a08587079a041426b841480bf03cc6d783df0356038c06680c920263a6c6d48dad07320e9c04683c70056006c5f081f7020603e40a98d411b42317c6828105051a017c0d48f22835703cc6d789671b560e848948da8820b1e6c79c8d7281e7042c0828da117c20fa40d5814d1ae603cc28a90fc81e703cc8528db4835703cc6da81050212350407f8c5f0216368406680cb0c1a183c30886910c3206ac6d882651972148c6d9828706d636a42ca91231d3615f41b18dad0a520f2c1f183b486d7114c1b58992850f2f8402e808721fa26dc5c982871b4e367c28a8d7307d63ed2291cdb109d2165420d41ab835636c21f5c17b061234ca132c60f0c3209943c141ab835a06ac6d985231b4d0fa60828be102123504064862081e704141f490fd01e63f6c6d940f3821235040d680ff18be04145f083eb01c6042c6d0828d07d236a402e90fd01e639dc74d8dad204a096c77546218596056c31046238612367a1f4cff31b560fa40858da1051a041407f8c5f02123504071874b0a2a03ca310ce49197103ce0438be100ba188433d86230c3200cc6d089b91ae603cc5cc474b821235040d381a90df334cc3bd8d048c63172c31887f88deb17646fb46d7941a14221bac21d043e2662040c6d7010104ae46d8973025621aa0ebc37503ad1bbe0a88567052e18dc45846d38a4a004a346c2f311dd025604a896a8b03092c13f4095951e1d5402a8c1d0b02172c547868d17162d545c6816117123d2c5b484bb012a2c1a346c0130ea91a160f2906d0316209a2c0d05b0b020934125832d0d0a08cc17e4685865a08a22c0ca8f0636288a2bbc0ed1e0915b625783e31cb915266048f9e8847108c27b84a9013213f476a88af05461602211c4f709fa429425487f91d1a3cfc1aa85dd017e3a343bf84230a2a1a1229fcdc71bf608e461041318556430204cc099026200f204cc099026313f47d68515214a2ba204cc5250dde27e46f284f70952177427e85970a7e108c09e8fc50506026436d897e81331b6c4cd88e1013204c229fc4fd09ee177428c850722460e4405f428f86ce0f2c1478dc9013900060008c3c891b0064729444f9ad22f4c1d28d6a8843388c60283a51c310a5623c84c884ab01540f2401d803a0ffc27d41d3827e345c2bb8cd880ab0fe414a854920b6095412b899d1e6a307419680bb0a0a004c0e9853f14da15542b685950b2e0d7c0dd868d03d61ef408080550a320e6c23a86db121a30e4453826311890d6e36d835a80ab3bac110820100aa016489181750df211dc57441d387f243b460e848d1e6a416c12b832d14da074a1fcc0bb0a4d0f0e24484c886e323d436940d580420352153c5c704160ccc82f85530be6442c1e1860101960a9c1af827f06e239e21e1d05f11e50b162e3830505890b661828c948523245431b4229979a24ea0e9c1d30a4a004c11486f5061908a62b18291078635e41de842107f2037406680df03a61494009874b0a9e00f40928083061a318408e81751d621fbc11485a305b2177c85e844f129e1b54648885f1add10860e985250026108417d48d78b2e099c632487b84a2336a3cbc54f0bce09442cb827e8deb3bac1008d5b0779150e10f821d005d121e18f887a84132eac46b41d383a6172c10442c38db6026437a41d38b721b2c24390ec81e703cc1318fb503a60b0a022c543008a) (ReplayFast.packedGroup 6 0x36cc6d88fb902ee3b9c62f8f37010500360088047006632e46828111007e36b46d5836907c2018c0248d41011a00d431986a30c32124c1da84790a5200346d9847b1a6601040bb818918be00ec04e80e9014217f46d0825b03f209146888d9e808301246a081bb0bda05d2006cdab007e36b41b483e1008e00d431986a3076a14a40248d4100be0704020800d0616013e1ff85ef15c901066d5803f1b5a0da41f08d05008e013c1cb80350c661a8c1da86390d1218b400880331972044404d805f1b6a43e42af855d1e3a35cc020806d1a6606bc03b807302ee3fda03bc32d06960c9c6d34073809235040e0805f00ed01b6031803f1b5a02340198cb902220da402085fd009235040e0805f0612369c0da806d00e601de0f984eb1b6101ce0198cb9008218b430c80491a82026c0bb81890266317c10a80a080db0d2c1934035807e36b46d58d05008e0da41f08011006632e40888063011a026c02f80b9022a3b046d98d331b4e3c746b98041006a0ed435285ff03fa188a01ac05f01221e7c01f8034809f00cc65c8111007e36b41b483e10136017c34986970d463a7c1da80b9022a3b046d98d331b4e02443cf8035861243e2008c06d006632e45f08035008e3414088803f1b5a36ac1b483e100c601246a0808d0136259c6d880b31b6a013c6d981b701720044319863b03f21a8c34d83b5072e14a487c855f137603bc0728da118be09a4688406d808e341401f8dad1b560f840248d4108c636cc6d881c109d6259c1ca8e8b1d2620c42c284790bc202cc03c84931b6a01cc353404f8092350402f806c808f00fc6d6804f1b5e011c6d483cb18be43f40248e991a81011e682804f1b5e36ac03b804718bd01b62768eec808f01246a0806d1b6203940198cb9022200fc6d683e100923504046809b00be13d420d8eed008e36cc0db8079137501de0278daf0092350423481971b6213d41e6404f807e36b41e3804f1b5101b67e28be0809f100c073804980da012462f804f00ba30aa027c09f00da36bc26b80f5007e36b41f181ad011a00cc65c809b009e0604782404f80ee36a40528f991b6a0a340278da0814b01b4055404f80da012462f80771b52014c149804e80ef01b40248c5f059636ba036c1ab00da01dc74e90fc80f316842ca807880ef027c0d680331972026c06080a51a0a02b458986351d3e195c30980ed050a02d40ed834b1dd22f84079807681db027c0528d05015a00cc65c8111007e36b41f181ad011a026c4dd85af01da368480c8be0815b118c05640a5818200fc6d6809f07c606b404680331972026c7748be100ba00d407680a51a66070c07c8b990aee135420a81138a4a106a07cc09100be0a1424183f31b6a0a6414986231b4d02965f080ed006632e402e80c1007e36b404f83e3035a023404d847b014a11fc32586450186194c14281db069603ce1598f791b4103060198cb902ee05fc2348c5e813f027c6d840ad9fe636aa04fcdb31fb6027c055c04902c6259a04fcdb300be31a2027d0b31b3d01260198cb902fe020a01fce9b009e317c0248d41006632e40bf8083007e36c2027c09f009235046d8805f07da00fc1b98e811e7a02b47e940499b6201240278dae80e311e41e2404f80e236a40f78163006601c465c80ab1a6605f40418f37009d02ae0438db1006632e404d80e31a0a04440608db3036e027c3eb82851d3636ac4db8463137603940748be11f42368204fc0711b5236bc1d0809e80e300cc65c80ab18be3a6c038808302fe039e6a08fc512cd038e090877c80e336c474d80708157014c02f80ab21920db4035838c815b1f44612409f9d3636aa041c083050e44a4041cdaf006632e401d809b00be36a41d384b917c2186c31780831e3a04cc1728d72810700cc65c811102261be2038c3ed007e0bc46a0404f97c236a41d38daf1b6201261f682f0808f017c7e98eed180100fe6d583ed00be00fc0278be118fa107c20e8db30092317c02380ad022e15ea027c033197201b4076804f0c261964038817702fe317c23490fc80e30fb402f841d0136135427481dd035a36ca027c033197201b41f6805f00ee43f4071841e807f073c0198cb91a66044c0bc81a7007e01c432a864702ca013c87e4071839e00fc5f080ed006632e469981a702f20fb404d805f03ba135420e403f9a660fb4019805f083a13bc01f8c5f008e0674055404f88f21332024c4d500920d8c6a04049810e0f9c03180331972026c02f81ad01ce05fc78281dd050a195c4208635038634142318eac807f00cc65c84d5013636c427a8d411c8a104a019cdb1009e00cc1b58da8806703cc02f80f900922f840418c5f00660394043805d009e135404d83e91b5e13d427784e907de35046d981ad029a36b41f18367079605ec6998091013e077c01f86a50d52184430f80710c5500fe1a58dad007e0ecc23c811d038a369c1a78da11fd60b7a04fc0e5006605ec6998091079606b402e809b00be195c32a86530c22186485b80718ade027c14282b1090601c46d0417b82f60a3a0a6ce9b009d03ce0798daf00be01245f0804f074e37d46d440f380be03e402783ef016e4022041c05f007e401a027c04f1b5200fc32e404f80be012487d8be0807f00fc62f804f010636a40798daf074e07245f040f3810603e4254805f1f460fac87e4083807e)) (q (ReplayFast.packedGroup 6 0xf428a8039000200442e585f10b2a44341c780b2809f013419585250026013c48f892f12561a8449b404f8a4a004c0268039009e1afc38b8ed31db6254a027c04f070a24941ca8920809f013c7aa8944809f3d541ca8938809b149404a8039072a013449f84a90a710136292809500720e5418e8a708073007c0088039009e1684292804c809f42942a78e9d0b4500e619585250002004400f801b09aa024427e84f91a7e16542d084a9009e00f428a89cd00b230647259021011a17a402e8e35190e39546b48e5700720f2c0d6856d051a2e6446882b71861016660c8e4b0bd201bc6138e35190e39540bd81591a7a3184692404f809e306402c8e4a809f22d4454804f10ee0e1460a8df3047638cc28a8d908123149405c4065852e0e5442b405980b201d44d3405980ea26f2027c8c1119d0006008801f0036153c77385251e6e3e847cf8ea91e7244a403f84fb221e350c0658019007a129c14182590001004600884e321d9004602784c70036160c2a780990a4a013c263801b0b063f6c0488011095e02b404a8059072a395a027c0651826013c7c58ba50a9e024c04880ad0a4a004c6594065809e024426287bf173a153c02785a30bde17ac2b981170fde0a944a1404f8a4a01940278dc48127304c7c585a280cb00442a780650126027c0e68f8b0b460d4c2ef84e31c4d027e292801b00ca004c00f835f061a071c0ba830b00523442049c0651826006c2c140658a9e02440528092809f02448768065013e02940274065a1da12a400884af097e257c01e90ed0952246c2728091003e131426383470b96120c1008eeb0d0e0194056810c813f006c055809f0b06304a049c5df009f007c00d854f09ca0d7c02785a28123034c067809109a63aac2928015004a024c3f682210141024e87380d3022e009c1cc80150126153c2ef8e7d135a138c05a40118022034c0678f7109a5028606880250466009c0698399018a0054743803d107e205c09b878e8023039405080ad018214942a780d9012a006c365801f1fb6039c26284c70f7e004427f80af0a3a00cc6cc829d088e0812057c5550a9e025400f801b0b0a13547098d511c220f643388e01011a03d40578c7507922c343f989270abe074430240119fb6025425384e301c2004428e8e1481cf3f6c07280a1015a149404a801b095e01641ca90ed09c63852072c0c101c7149418340e1853a081206cc0a109ca3faa060c0a11942153c2ef84a705a60b3c00d832d06160c340708b7e816b3eac61b40ad807a17342a780ab05a6045c10e85df1cfa145454180ad039a28f2056c4e3007a3eac3df83fb017d02ae01e8eeb1cbe3eac2d0851521da138c05f40a5898a131c3c440a18aaa027e2a78099973a168a02cc05916b5007e04f8525060e007c28a90ed095213cc278854f09ce02642d18d99013e041c0f6867d037a0bea04fd0ed09e6153c27884e70132168c00f84a70a1a078c5d2835701423c54186401f8a4a007a02cc50300b22d840cc855d221101662e085c516c1014e2838518803f01647ae805300b2027c33e8107003e27ac0f681c10bee153c2ef87ef09e2074a04fc059013e007c15088271d85007e00f81e90a9e177c3f784f1007a04f42b38cd8803f01641ab854f0a32366400f40598a9e014c2d1809f21d9014e2a78e7e80a3379c6c5823b1809013627e871109f5006e28280ad009a016429280ab0096014425a839f1eb6014c00d8595021a05b405280b2803702b40558505003612d43b387030779014e2a78e7f0a9e1414056804d0a4a012c05584b5073e3d6c2d181eb0169013606080ad0a4a00640558505096a0e7c2a7803d0a32036402680530716038c622801308e60d6a071c5050a9e14643818bf2818302b405585050a9e087c29d8518815b3aa429280ad01731c4487640b58a2a02ce1838126815b02ac2a780ad21da13cc27380990b4502b687680ab0a9e128405680b30ece1a2c2828525015612d41cf8e648167128425485250156141425a839f0a9e15ac2ca8ae9013214541ac827509a6072c01e828321a20b0a056c4a10156141425a835f066a02b42b5859509a60262056c505096a153c632865f0f8102ae02a86b70a0a165c5b383510e0614142a783bd223e158c46b8518814b0cc41af40a1802e00ac1008464813f13c42738098813b0084021407b80f6298452885d50e1e1ae44fe8a6e81370e1420583d51db1020e2828037043a087c7b083bb005d01ee03d8a8514a2020c04d85d50e2e1b7c6c184af0e1e1ab4212840b120e060c1e983af08fa16b41288fd881371b0c041cc79095601ec838881280f700f42538fce80f3156464f4077857e2192039c035136901b65bc8c0480bf296c02f8d5e80c73ce45e7405f8176017c5db8ab080bf2cac6db89fb1e6a017c1968c1d14b60c74342892c80bf2c9c1a587ff10022ca402f8b2d1da62fb42ac8715097e39c4303890880bf172c82b4049894a41ba023c2bb057225ba020cdf112c100fe18d897e807732c4663823b175100062b38997000227d201ac55b0ab226ca019c1f71b5e00440248d41085236c2008c011001a01246a081bd00be38fc0f640118092350400681bd002236c43be80e3024600cc27a8966806701246a0805f03ea0cdc2958104802301246a0807b001b36ac0248d4100be3414008800d08c6) (ReplayFast.packedGroup 6 0x61601981851daa11ac65e87ae830b06140d68772830b1f2401984a920e206da0a7c6b31c0100ce05d875b030a00cc05d88230f921acc0d58805029e07548028772829f00cc0c280bb104602340a78814835704bc41e4185817620ca019c1af030a00cc35991450e7506160448087037e1acc8a281ab0386075409681850ca21aec6bd831d070a1eaa0e1c08d010e1d843b2812f08160e1422286b107a106ae0d580b8837f06fc3599134837f1ebc359831d228a1da2074c0e9002106be0df8843035a1dcc2528833035e07940e18827108d070e42581b50fed06fe3e481ad0ee605bc18d90790f4506de18d87a2836b0234043808b20c2413a0d7c0bb035a1dcc0b78eaa835b0c743e441ab863a1db20d3ca2902c241e20ccc31514b9065e1978c4283270c643b0418d8b222e5a0c4cf2b005d060e055801b0ffa075447c41819eca0792098c68f096e04c20bec50b0b6d05ee3af89cf194a11620bcc31b140d05b657585dd00c505962a9806282c7367411b8c2882bb393c731851d1b8d056674e8bba829b129409e41479c4a051209ec31d127904ee3c68404826f3b7c56441338b962b3c1a0875919ce071c21785f2826312c44a5412b898e06fc4b8412185420a7a08ec187027d046646c840b11b9045618a80aa82230c6c055410d8a0a1c242a08c090d1904165078b7681f340845fb40f3862a2a7a077c31d10a903b615f8bec81d304ac096812f11a9039e4dc801081cb015c09d850b023d004600d8011063a0c6c426838110c5004600880e508dd004600880e70a4a0362073c58510e22aa4436801110e61e1443c8b2508360e5472740118022039600d831b063a218c035884c802321c443480e501b221dc39e801b063a0c5400840e590ee21a4435854f003621cc18e85bd109a174c38786b9228a3c3c43740e1863a25ba06cc97d07f22632050cf5b014103562cf8be2814716c405140c187ee0ee205ec07b153102d60f48f4b065a416c60e805504d63d1c688825302d2224420b80bd05b902b61719004815702e45438a810b7a22344bb80ab150a027405680750b9e1c54336869f016a15545d2872b08062a241d683ab0aba0dfc28e8043139608f205ac0ad013a02ac54280c101722a1c2a880b5174a1cac54480131ce20c842b88c3520d902d605c8a87007a02b404e80ab150a02e44468977150e01d42ca8a810b7a173c38a866d0e1e1bac35c82d30696096c3db87b9042614540988241047a089c11280b500be11dc29f8ae91776304407b91231ffe0e1c1c182c7178619fc08c85fe816b2a04056809d01562a146058a75149602d4068c50321c5030679c8c1a817302e4055c0ab150102d679a8042815702ac393863f015a02d4021854d0b0a02743dd850501822a1c4bb830505b22a24397855b215e0c841ae82fb039e051c00d807502b9030605587151db502ae52580b5008602b430380ab21ed02d604e80b501762a1a05aca81013a347c31b409d950202d404e8a8717461c3c3758a8901a2010c0608e710aaa179c05640d18a06157429785a51ce10306056832120bd027604e80b5816a02e62928a84813b02d45428a39150e16f405c805f0ba21c3c3f490ed094a02742158a74813b02b483884a514ea292c04e86c9189639ca05cc0b5150a28e405682f90fd102d60568a391496103405a80210fd102d605680430a06155c29683b114ea101c5de40b38b8e0e4a057cc3317ad02b605680550d5d02b60f28900815715542f340a5859a1602050c08301a9027e33c89be81370ae415d898e81332824433409399ae176467740919f421a0203bc5d917e101be15f8f2880bb156c69d405993ca162a027ca9f11f100e686c86c1192900ce18e801b910a006c4498001111a149444a801f111e16f42058eb7095e339a00dc01f003622542e38885009e00cc111893a8067007c162801f009e21942c28883057e00e437f866b047e00cc026d0d10eb100ce76387f914aa013401985050a1617647ed86012041013e1a0801e809b33a41a08277024618c200dc8850036221c4448e6d0e1e1ae44fe401f80b2224c00f804d00362252026c04d00b2013c449404d912e222400f8059112601344468785111d013e2068884803f225c027888f110a0164449840d112e170400f829b1ace0b244278321095e220c7a383770e7d01662928059112e004c037885080b3221402c88970a9e401402e8525112901762dd8ea510a2121c6c184b300b901be44a8001110e223476988850e1e1c5c35686df01350176605888a80b30004446404f809e221c444888d08ce1c5c2928ed31129013e2f08dcb111a224c20884d9111d0136235888f1112170c25385851ace12bc76481fb086212f201cc40d00ee163a00fc40d0b8215d46b386fd0e0a1ab436f8553003e3094764401f8aa62234259888b080e44d4428809b110d006e00d8885111216fc2068e6d0e2a19cc30385550b1e01dc441872b111239b438b86df109e2bf448b401b910a007c38a8607003643da00fce6d1111006e442840d0b1e01dc441801b0086155c447401b82ee1d0c1a58c5d111a004647b85d48003153c612801f0036013401e89eb0002254410787b0800327ac026803d003e006c000801106320c742ea870f0e1a1bac7378039041e2f644168e5080732f1c36685a88023013c000c525009a)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc2d581af159e02cc0b08af3166e39cc59141af810a00dc40486d307020c543fa40f78486021437580f7006d02ce05c80b2813f267404f87dd0a0202143758037101205ac188824301ef0c54522804321c2296204fc085006e027c2ea80f70b961d641a080b9060503de3868e6f0dd603dc18a8a5d0d9a299207bcb39163601f4590409f813e172448c409f8dd61b244ce8037062a16dc2138a4514ba010c36b85030cd229642998e7280bb0c5401bcab31b8206d455b80370aae06ba01bcdc100ba2ae42e481b7157606d455b809f215e1c8c39287270dd61b843038037156a03dc64d40378a0a00da07bc2af0aa6017455c81b7157617040da8ab70a52140c50e80d7048609fc4c183130a421b7411c838f08063b9c21085d91851027e190905f156a03dc145809e81ef06d455b81b719362aea04fc1b5156e06dc55d832120be2ad4281830b048614bc374872717ea06e419286890dd61bf43e6858901ee0f7404f405d836e2aec0da8ab70f9a175473887150642181c02e89d920be0c2c6398ab480bb2e540dc805d1a4e0a2c15e83dd037d06de0e18ab90b7a070c0db8ab8838706d451981c2836f06d455b83d7036e06d455b833d05222ad20e1c0b313b106fe813809e835f06bc55a41b79a3627620dac0b91576000402f81b5096e2ab20dac1b5156a000455d8ab31012179419c8614836b37040d7c0211011014e1c48052835b149423a41ab88663f0201bc2510cc200dc24a8bda834f3ce4894851883470afc521419f85de38c2019c0330dcd064e0198218832300cc603418f80661102061c0330185027e01986288137027c04d89e9057e25b2099c4111c8102e600090ed017204ca0c5c3951579053e40c85d9089d03ee0e281c70ff102362ec81268117053c045801b062a226a045c14f01162b3418a8a76811702340018b2501f6053c0c5899f072a02cc16d808b0de9062e0468003164a053c52f80750006171c1ca81691f3e3ce489480cb024a23cc174876e82d3176460c408d80060d04046414f858a000a07dca7b1946000c53d82a71afd02767948a48812f172c41d4091848603ea046c5c705fe2a5c17e408b99d625944ee400380062dd401e8b6b00062dd471c805520b62dbc121863716e6004c00080390321000e4d48b6b0a4a2dcc001854b0aa62c045b78a15081a155c15c858d0dfe1b843898b46800738e476a85d90122149471c8ed50bb226a44618a7f00ea2dac18d8a150006022c04690a517f60e545a3408d80da3a6c3b3408b96e62dac5b780d70115000e5b988c3135201d45b590d114d20834380827d04621cbc7d0800316de022e2ab8c0480ef01dc5fb40899172025c1308d7c810f0c6c535408386aa07c2024c13f094e12345d84033806601243878edb0e6d012604481690106022c043834b0066023404e819300921ecc0d387b4811b190c045408581420922041c089031e021c18a86c901160214041814e8117022c29e8086811700cc0458c0f0dd9022e39b808d01161d4a0c2c24d0f0d05a618a80868113021c18b83150f25021e01985d50316021c38786c90112023460e819f0f8e0c6c3d08553063a1dc4700816f02d220bc41084cb030a12020cfc32d183a015401980010d0a065e01c803d0323416c4f7819720c500e60008c1d00aa0cb4342854f05a641b40dd8ea3186a168c01c8246829f0224046814e821b0944086414f8f5e40fc3da40878316064404380550085021e38786c9033e015418d86f1010e20ac612814e810f0154356808d010e413c3f8419f8b0a0cb402a88450e56172c1b041918066022c31b873683171ea43a0818b0fc2023404581910e1e1c343758e6f033e1f9c83b87df20be0c844988736833f062c3f08033067a1f7c1488736832300cc2e885bf0fa5062e000818a831f00f4019418b8322063c38786c903161d8c044808d03ca1d5c3e7903f05ea1f520c8c7a903161d8c0108740831f1754019414f8112023440f8485101d02e6567848919cd00ce05c8033029e1d8c0c5c31d0f51053e05c8315032502e605c87c9006602e418a87e2817300cc0a780b88313172411440b98172062418b87410f25062605c87410f51061642484b7102102e60c481910172021c0c28189011a022c6338451061205a463d89df031644840d18c550356063c1e18c8a831f023404385e3191a0fcc64484d7069a1f620c5c0b9010e0234228808b18ce0c2463d816904a2062404284cf031e322c41387bf0356062c6388c55069e1f5425987d8831f021c046808b18ce15fc2678c8d1916178c0d64185833e02e4228818f0309067e0c48191804228aa0c4c0b9094a05bc024819f224201ac04284d102de11443598c7f142e12940b7819f09a2159484682830f1a0c3205cc0b903222b3a05cc525031202e40d6c835035e1fea05cc191031206d40d687d9062a02e20d6d079011a06b43f587990fe106d6044808d105e21244108ecf0d9e1ca418683210b4e1cda0c4c4a50322029c0c48049087e0dec1bc8ce88313021424e8439086e06220d7c089011a021c42488251036413c8358f56835706ac3f341ad811a021c82781b50d561b1c39a41ab862a1f2a0c8c191030b1acc2ef40338066053c019818503561cb400d87610bbe04b4250883d0f6906ae3598c2503561cec65d8750835704bc41e831d0ed5) (ReplayFast.packedGroup 6 0x2c9400a80e3001611ac07e810b020e040c064808d141a3ac437983810af2054c04685d90d2a02bc00680091f9601945d0401581c6002c085810702062c9427f84a70986171c05f8eb10a16080a005c0e30242002c76a91608017038c2e3800b09c617d400a8fd5041630ea00ac5dd011e04841a284828017005406984c500150056235801d002a009c7a18399071a0234274841f0b32122a00ec1210b8e120c09d80c112e2202c4c2400b95de122c2e385f50bbe0074241800b016e25c200ec48b0b8e17d406e867d0039038e07188cd20e1038e07185dd04fa171c868893481c7149407183811dce11ac2e38131025604cc0a68a0d1d622a5c0a985d90012039a0a6cb25011904ce1628568826313a407f8b4f083d038e13d85c706ca131c26283430f7a22ac241402181c614945df81310042243a098c90f15422b140988abf081e2b0c0438503129a155c62386fd00061bac29782430e9904c61c08bbe81c72b1c4878087146a17543868e6f0e1e1bac2e6831b13b600841838ac305ae1b3456440a582ce0b9a04ac095014902764e489510d9a1a0a042c07d0005004e385841a8007004c05d8085159a28dc0098987113601d40018acb013a00dc2928ad10822038c34e818b0755027604e8131095602144c3889b00ea2b340098abd072a17640a48c1901170e746fa8170800702144c3889b00ea2b3400981310952000c2358149157a0e5460c8fdb1d3a0c8a001c013013a14940458085159a004c44d8037130e28dc2928ad10006156c0978131095201d455e814d072a05a4852839d18fe2ee204ec085130e226c03a8acd146e004c04e8acb0e6200dc55e812f072a04cc63f807f073a2fea071c0850d722a8c3ed409d810a261c44d8075159a004c2e48abd072a02740018b8301c614942088ad0813b13542f08d210992385c02d8c02810b004c292831514ee0c5453d808512ea0afc2ab858b0dfa1bac50e8243013a1d64001409d857e155c64d4085862a29ec021801b010a04941098975057e01d4120866f0e0e0272042c315008644a41a58315003625d403a8a7b057e004c03b808505b5053679b8f9f07222bc2045c5e10116004e0a68013019e000a009c5e10a4e004c098414d9bae04c4010802316e22db40a68aff0aa638045b2840f14321bec7378b5f1689053664280a7000502d619681e520d23d1c56a905b183a2f94248816b016a291a09ec20704022442099cba900b644a479b89a4826304cc18e8319146e23b401c8a7b017629f405380030b76174438a86070262010c2f3855521ee2922098c133063a0c6451b80bb026229f2099c8ff17ba015405d8947129204c605380030baa1c34737870f0dd61b3453b831d128903de2e58759030a16da077c021021903ae09980aa81232fb42ac860b1cea0abc04840e39c263cdc5fd40e181de006a068c31901c1033e0538460818b380447340899172022412e8c6a8183200c16884c70675029e199830f0b9608a412f40a582621a3c4698940812f0c5444f4095863a1932040c00317022dec0688b04804702e405380970a2a143410e821f0002154c011899d0cd2025404082ed10520c2c1be82671d3a42942d140818002025c05380230a1a267410f821d012a154c04086690a2a02947ed8f9b07e2049a052c097043e087433280a70a4a14540008625093e11b40b9854302b20df204ac0c11f3616e2040c6271f563c2478e40238046033406486d3012e1454286839f014a02041368ee701fe0c4473580eb024d02060528023019a025c062839f014e0f040008a6305aa145436980390a4a154c13f830908ea033c04084ad1fa202547308e4307423952067c0970a1a087428a8a830072000412d87871fba03ac0f88288814b025c10e85150da62a0c01c8525061a31846fc40958c9a0f3c18e892311a624a2011c0970a2a08743698a83014e025406780dd07820cfc0118943187e150a04ac553012e1b4c29a80a5012a029c000899d090613242dc80e304ce168466d86490801038e04b80a70002267410e84c90b7200e436981f31e3a1454541852501c63f4c7e884ad0f0e06ac2a180f708b6046c18382f681ef00040d640e38aa6168c04ac0970da6029c29280010aa6165c2ca8ef711de3c747d783fd012a11d44e040a7812e008405087971ec214d4064887a812f149404b809f8172004a04bc03d0a4a00e465940958072038a043c08715820c54535408794d60254043817914d638a409e4087812a29ac04b8087140e41bc255813c812f29ac0bc809514d641bc0a6906f004212b204ac0970d062d245a88095013e2d5c2a980a7226a2d042928af713e62d4a053cb1916922d44535907115ee0c7449e84a50e9e2d0204bca6b0636025c503409594d60c6c50380951692025e2a9831d1c0224f204aca6b012a0c6c503880d0baa0c7438a893d0c0e2bdc01c8055012e2d4c5a88dbd16ad027e535852506360a9c503408190120c341908acf01021c8c04280370da62ccc35a90af03310206042899d0dd6027c07b8243049a092c0538acf10120efc616808119d201a441c800102ea12bc59a8b39165e2e5459b4081894a16cc3328375010105d600081e116660ebc29840a7814e027a07bc09f0622029e0b78808813f154c04f8017043e03dc66683110502029c0ba40f7813e087c01e86c9010a)) (q (ReplayFast.packedGroup 6 0x1c54303870f0dd601f404386cd16b22be42b08b4a80d7016402480cf1f06065a034cf5714222d7202cc0590092008c3274059819e0124019806900f201645ec87b10a3e2c7202cc06b080e000c2ea87150c0e01ec05580430fea305c0d1805880f7101c2ea8315006e000c0bb8081182e01ec56c4081806e000c2ea87170dbe1c54303870f0dd61ae400a80730fca27dc0c9407b8e1a39bc38786eb182e1b3456b4079819e17543868e6f0e1e1bac03d8315043501a6327804980d21284838804880d3012400180690002033c01985cd0baa1c3c375807300f202f40218bb3152101e600185d50e1e1bac364831500f22bb45c8842d183e39ca03cc31d0702255c5d9895280e7175438786eb161e2c4458486f7143a0afc121905b15550126000806900e601240678d4a80e701a406785a880df0c74482406980e60d2c03c806f1da61c3473787150c0e16ec00080330d8601a40218bed0f3a281450c8dbf05820ad40dc83dd0f2206fa034c06f00f20c74034407980de16ec000855300e6309400187ef00f20204021831d10b502060398553000201bc61280030fde01e42dd8081063a326442e800100de154c0398c2500061fbc03c85bb0102326418e80330a3e2162040c00100de01cc2a98c2500061fbc03c85bb0066173405e851f00362ebc48140799da61c3c37585cd0e3a01e418e80bd0122291203cced30e1e1bac4998091123d01ce0378ed3019e09ba037c38100e60004769870d1cde1c5430385bb006601e403780ed17da1e745f5874713ad01be01e90dd1da61c54303803313e201bc05a89e280f336fc5d64073800200f486e80b50dc501a600086c3006601a46df895080d33b4c38a860711e22fac4744049a1ca02d2019c03300d201246ed40698092029c3624049804638ea019c03300e612dc02480690142008c06c841100f22682039c04900d2028401185e100e612fa034c0490b7600cc00184b300463b9406c404980660124769870f0e1a1c5c35c86c91cde1b7c034800309663d545b18dd3179225ec78c90810e3e192c0d883e5078e0a6407a8779018501a601e8b0301022c52024c03d160601a446a80810092000a040c4a502de0212034cb030092000c2a385e1006613542188069162d01260198ed30e2e1b7c26a84b318c625ec6c180d902321d5c4c84033810200cc0008c53015500ce01980d101020822019c0d900aa416c60e832d0486012404480a7069617543868e6f0e2a181c18f831d0eea260401980428113029c06c80810baa1c54303870f0dd61ae447188df11b63aec50c90770b5623641e380e90885012612180a701b202042ea870d1cde1c3c375804911c6237c4bc907700060ec446c4049810200f44f78089094e177c1af85170092078c368845c81130c7405540818102000404490e50702317405a4089973e0202042c1a11f65020653c87810baa1c3473787150c0e0d2c05389b10b7601544d5825504b600e406c8a050f3a2fb450c81b905160642029d1450005009e24b8002803b146c001401595ea0202005c00b002a0f6c00a80bb16761754053870f0e1a2cc44e28b3c802b00542a987ef17de0034536899d004e03dc287801c804f00344ce8787099203c429385c919d208bc287841b1e720ea200ec99d0b9603dc1a0810f128500561fc8553001a036453680150506007477383071371007677389b90bb21b6a00ac553002a092c0298721100e30ec33383990a4e01ac83884a703ae053a00acc0d10c100362a9800c8017002c59a400d843a0934108905b0551002e2a9800b01662e443f78b8716b20e542e4822f161617145be841b18da12dc7098f7b06420622005cb59171e02f42ea831515ce0c74053832d12aa2e443ae808480133834703847b1a690016673800b001a00140048fdb0119002e67384c5098e3d0c00581212091002e0028ee7001a002c2ec8f3900b600547cf8ea90112032c00c812504b1005600285d9000a3b9c0068ce709d60024235800b1d5201fc4d2801710fe00740cd400d800a339c271917e801300342618009000a11ac63f8e95027e13a424583f30b8e38042db853715a5002600284e90916002400a85931c01005600284f5001204c4811400d800a13a424584ef0b26177a004c00509d2122c2e384ef09ea11ac00585d9173642940048f3701522d3406388ca801300142358ee9002a14541c680050bb213a424585c70bea13d42358019002e003459f8008802b171c1b7400d815237940734005804e023c1a08ec71d1a00548948349001a12a4002877f03ce1b6c52a80b6800b023c1a08ec7002a44a40068ed50016130c2e384ff000a1654266850b0db60aac28890d10a8a23ca00ac5c717060304047800b1daa0b6c00a800d015d030676a808f0692005400685c71faa0d1c5c180bf1ef2106436d80b7952e08c488840af9d1a1b6c0cf82e9024a2a52047c00b1daa1b1200ac391002a39ec7d18ee7002e00740cd802780163b54473401d898603ec78a85fa802b3b5400589af0189003600585c704023bac28a800d164a02fc7d68a8b196900360058e8d1daa149416d85150a263bac2e386271cee03e43f78e7d1cfe38042fa814305d61b5404c400b8016339c272907080172c9400a800b001a30da00acf39001500360058f39001a13bc838400d964a002c28a808c8017) (ReplayFast.packedGroup 6 0x2d447c87fd03fe35aa011c0230642000c04484d50062020c19480a6816b07540968ca6814f02ec00d818d09aa060c7738d3119fe1a6447540238006022426a801b014e003c05d809509aa36ea007c4d50bc212cc011800e814f02ec89090030319003e05d8cf11a5605540ab8d6d001e308a001c01b0176022405a832109aa0ca409f81290bc2008452b883714061b6404a80a70d72256c00140b58176006c0948089016a280c01b897303b201d427040b5861a029e04e813e812702ec80540078176001a044c0ab016a022405380bb0002006c4b985850062024c46a838105b6257415d80bc816b000404480a70062006c03a82bf016a3e8405ec5d91bf5022600080890a4a2982044c0bb0036024c04480bd016a01d406c81170d8902f62548aea816b000405a8030811302240004093800205dc096813f0125029e05380bb000212a44b7801b006201d457580b58bb23082053c0bb006e006c09f88f9025a0296049800080d702f447d4067841a1cba001c003014a0fdc033404981761b12018ce1f014e01ac02480690061029e237806b817601ac70980490036029c1ca8096814f02ec02481a480d7000474d846b00923f6c5928bd51c41012606180e30296387c0358e9b02820122035c00101be354c07180c30296387c0ca806b08d613ac08e80c1014d01ae05d80df1aa6038c061814b1c3e065423781f1224211240358187016a0292071c0bb0002037c6a981bd0ef62c7c0a981231c3e038c23581f109561eb2071c0010b9216dc06f8d53018611bc27584f10006030474d850b0091037e0618bff02b6284c70f8cd704ca046c0938f671d361dec72480c101ba007463f839881870e4403f8ea91f3e335c00b80c902a6030a018c00101c6037c66b80310bb5038e05d80990bf1037e1c0813e806300c40718de0806302ec00884d5134600c45ff8d6101ce08ec06f90c11b0d00c677383911d523e7c63b8d53002e00c4064817f0f4e054c0d48d1281cf2ffc6b0823b1b0e14547cb812681c702ec23782db070202ec079801a807f034c20d80e3052a00fa071c0bb00be398401f84b1026d017e2088ea0807f02ec5ec80e300be00fc802405f800202442358e29013a017a071c0bb1a95038600085050a9614943b3866306022d0c21140c7817628b201fc4ab0066027401f80a506220fdc73380c681ab02ec00082db1bba17646f740d381762b7a045c06f0115034605d88e6819f29342068a8c818b000403a8ba90bb22ed205ec0bb063200da05dc0bb000102e66fa8e9d19a60e9c66b40ad80d20362054c009014d02862e085c3010d027e5d483a519a902262928906810333a400040698a4a0002004c069001101f608f8eb480e701cc75e88c680e712ec039407b81aa4022034ca27074601a203cce01083501ce25988ba80df000425584a70bba00e402a85d700de112c0be406f943e0e7405f807f185e069a02ac5db000100e60898000804f000400284ff1baa0182005c033004d00065c28001010200e402a40018016000402ac081017a0c7418d805500e5008e0e680a88017002c01181e480d711240c380c1004d01a670b8d3708f6384202cc05917f20e94702405987420e9c5fd4053837637f2024ce0917fe0e8c709400b8a960124005809f009203140248053063601e2029c069017238040299005011210ac024806b0dfa1bec3648e6f063601640559103189e01f2035c049057238042ce811080d3008c57d406189f208ac059405f8066007405281450142282a024c02300920156011805f00aa27ac011806b00c2102c03d4061804601ec01180b900c202b4034806f00d612cc1c28be6815b008c0f2854b00a501a601180ac809301a418a80488113008c04440818046020205cc0230172267402a8080818f09c486f40238046149a060c0c11c35031618d80bc810b21d41cf8e83180a386403a8064807300e404240c39a2605546a940c19c4211ec69c40278122009a05bc0330122116205ac1c10c7902ce23c84d2815f11e421d40a988f2133a001c4990005029e24d8002814b127400140a18982000a04ec16f0005025625280028123128c001408f8942000a02ac055016902362a580ee80fb137403e4089811201ba01fc7390005002e005803e8113002c6c9408580160dc2040c00b1b8901f60058a7080f7002c4fa40798016294a039c00b12b101be0058a0080d7002c50d40698016279a030c00b145d017e00587a480b3002c54e40498016274a01ec24f000500ce21880028017033c0d9800b0066033c2a68023021900ce47380550015005600a8a21057e278200ac2b705722b82005c05f001612ac024907103c9002e02f80590b9a002c82d803d17823d7c01c8526801701a406785d50e2e1b7c38786eb00be10f402c80490066018401c800b00e6005404a874480d3000c02c804900c200e403c406180b2416c09e803c80bf012402c80cf006617342ea870f0e2a1c3438b86071cde1904035806920b60cb412180d721a201bc09f86ef00be2ccc66e8cc300c201ec00580e10b16162411c8409031e057a03dc6eb013901be02c905b00d201ac02480cf007a173412186ef0baa1c3c10985cd055a04fc06b8471014a33dc539806f11f901a6067804900d601642ea870f0dd61b247a58c1d0006058403c8069002901e62ea870d1cde))) (q (q (ReplayFast.packedGroup 6 0x17842aa8009003e01a400880230186220404c87670a9614140d382171d3604ec28a80f880130104011855b0aaa01a406c807518ca1d9c2a58505034e434474d8be90a3a0022025c5550bce0106034855b0aba02ba010c395004100260b48008807b059c004403b979a002201ac2eb001100c6053812f011100be00d82c900570c6c044401d806e00744ff4029809a1dba011c0b50011007615b802e802f002405a80be80130b5c0348023023a08bc00e803b006a053401485150a2200241c08875002e055c0424017806a26e403380508013007401485110a2a00d400b80090076053406189b900ce1cbc0288b33005604bc03a890501362fc2015c0350186006c04c88c91bbe35f445e82170ab23bea014c01d007604a402a81271ffa00a44f6802b0702030c04c8bf101a20352015c055003a00ec09481271ffa00a44f6801b006a053443a815100ca052c70782bf025a377a014c01d00aa049c2778ffd09d2005c01d8129029a1dec0a980a901b63cf45a1819b008100262da81350146141c28585050ef63d9c004803c802f00ec094801d029a015400b802b1d520e7401480a300b2012c3bd803110ea3ff4277819c805300a408e8f131c062752025c02b073a005c754850b0a0a035c707403b809600d400e814d00aa008c1c0813f175202e4465809f0a2a00c403d803a809700d400e814d00aa030c011805b028231bc63f86e5073a26e409388b70465010643a8e0e806b00740a68011006a03a41c0804b025e0102025cc8101dd00d600e8055018e0364011814d0096016c0a08c6f18fe1b94092839d01ae00d4707405b81862ea466380b9002a45b40af404b803a053402a8553070204fc5d480b9013e402401840098ef6054c00480dd00e1008e08e8f9f1d52032c00c80170466376200ec06900960294034805f017a012c00e8069096e008c1ca80df03b2036403a80e701fa0e446014023803a012c25b80bd00aa01a408e80390062102c08981d9045e385c0118d50809701a408e804b0a9614143978f328097007403480d70162045407b80c1023601d41ca8c0500b6386200ec15900423b7c03480870096008405e81d901fe036403a80fd003a15542ae8b590a96141453381a70e5e01b200ec0a1045a00cc00e80810ef6028a07fc0550822156c0188ffd15262d0c6ac40bd80d202f207ec055095e008c073cd57179628c47cf40598a160162069c4110816044a02fc0d30836017c01840d18746377a052c411014902f620d88a5006102c605880d2809711bc02a4015802a25a405e802f85760362012cf1d21ba3bac100804b004a00ba058c1050ab6196a027c04f003502be29e80e6814b106c018409d862a046a033c0d700ce3792047c0ab08222a3201fcf39007e44a40928165028500fe27e839100aa047c11784f7011e02fc758850b023e16dc1b780ae805b19dc506802500323a1c05f4025955e002a006c06f0291002e005854b005a01bc2ef400b80d20034016806f0016033406480cb0afa44740128181061a018404e40258032003406680cb0afa44747b2802d00de00fc00580c901620184052400d80d2003400c802500521f74034802d00de00fc066800b01920d0404080330166396c058c1e5083602c2016c069019a00b41cc800b141a02fc07f841b01a231bc81140d1941a1424068403f819a00b41cc810b01fa02fc03485150a22342c061400b805a03341cc8109020202fc5068109021a0334064800b026e079c0b7400b80d2042408080bf021a03340658e67007e05cc0b8800b1416095c5714173a2be39820b8c171096605620b8c4b10976034a086c00102120404066802d073202fc288810d200a28320b7c0b3014b123405b4083814a020c0b7807f017e022c63f839c82df0294018811f010601f40b5c06f22fd01f6285807c817701fc037808b22fe02fa02ec05d116603ba04bc0bb190501ee05d807a809f02ec04b40058176013a000c0050001005605d801480ef01dc000416982d200020b3c1890001058605d900082bf02ec4b1415b8176435a0acc0bb1ac9026e05d809a813302ec04c40478176011a0abc0bb1875055605d8bd0829f02ec4c2414d8e6200020a5c0bb153d050e05d864e827b02ec371413b8d7a000209bc323000104ce05d82a2826302ec333412d8176366a095c0bb100d048e05d8d48824302ec681411f8bae000208ec5c90001046e05d8ad6823302ec48e40218176008201bc0bb006d045e05d8aa4822702ec553411181760b82087c0bb03d9043605d81f0820f02ec42940fb8176228207bc0bb113903d605d88a281e702ec51d40f1817628fa077c0bb12dd03b605d8a4281cf02ec57340e38176227a06fc0bb15c1030e05d82da818302ec4c440bd8176262a05ac5d90001029e05d89c2811302ec43e406b81762b6a02ec0bb062a2b72007c0bb00ba000e044800f000602ec01b806b062e271c186905f148a058404e80430966244a011c0bb0f15000e044801b001e000c0418cef025a02ec00d84d5014e076441b8d6b0db207c43648022814f02ec00d896f11f201d46108ee71e723e840b68c8f1b2e37ec13189c2810700042ec803080470c340b080a6801f00c417580230106027405d808909aa000c00d800f019a44847cf818c814f374c04e408381760004001808909aa00c4035801b0106) (ReplayFast.packedGroup 5 0x55c01187c3000e040c0b140178b0a008c01082bf003a02ac00085550aae010c2a5850501c2319474d90d1005e0bcc09881110256055400b86751f1a13fa017cda50a3a37da00ec4d500d2008c0178555003a10442ab804318ca1d9c8688e9b0836057200ec01d00d200a454d402f80d20074010801b005200bc54d401d80d200842f08009003600bc00e813c805f0afc2088a41106d0086014800b0042029c03480f101de0ae40798023018603b482c86fb1cde2fd4257801b005e3cdc01f4021805203b4018806901e203cc00480330086140c2c586ff0dc20084399403381da01a407780f30012008c2a980310a0a006c0d38075002604b4614403181de01a407880290b0a006415f80f300120ae40538025803600760118553011a01d403180d71851006654d82bf01d900461c8807f0136004400c800b001e007c00e80991e6e04bc0058023007e00547eb800919ed0066005800f057e0ae404d801d004600540048f9f0062302467b40118022002c00e800f00463b9c0128ea9013244a47cf8019019600d40198cb7025e00c402380f08067008c11a8033024a09644564035804618241a78d448067008c01882331981004604c8023008a3572007c049001e00a400580c70aa60174700807901d6000a007c00f0052031a007c00f07020172007c00b083626540078083025e0042017c0a701de0ae4009402780fe004e03a8076801b002c090812f005d002e011806f001a26740138013001600cc084801701760e2c4724033801a009c0098051006600e400b4033804e004c0198023001a002c4ce811d089a015c1b787c500b100ce011800d004e004c06680c9005201bc08e80b708b2018405985b50e321b540398052804f008c045401380520034011806f006a401401d8511002e115c009859b0066009c27c403b806a4014011806f007a024c01d851108bd00ee01e867d06424014289803b133a00a40068023027205ac05d814501f2100c2cd87490136005436d829b01b100d608e804d091a00d40b0810f026606f47d24035808200d45124041809a003408e804101ca005a020c055008200e202cc11d004601bc0728456808300a4011806f00c2010202ac04d091a047406d833f1f490136014800d004601bc05b805500b206ec3bd817b009a1b54039857102e501665278055804601bc22c8435016e00a40068153021e1b540308073052a014e1e6817280a30004011806f0192033472d80b30066051a026c02300de116421a80b702f6014c27c400d80460032025c0d3022e1034035402780de009c14a4041812200cc0118457023a05f200fc60901e1002602580410ab6)) (q (ReplayFast.packedGroup 4 0xe1408e8023000203ec0b6812f00ea2ed403e8c10801301a4006802300060014008802902da0e04838804b0836025468e80f5103a03da002c001063a002c034800d004600440148107000a04fc08c807500122ed42a48cf680230c54000400d80d2003a001c001000600a40914007804e333a001c04900020c5400485e10002003400580690046030c00080030426085c0448075002e00441fa8c290db631bc6f24003800200ac0058069004601d400b801107ea2f7c637820121ba0eda000c001000616140564003801e0006005800700d2004c00c80011522033c00140198016004c0348007011e000c0148a90802701a420d802100d2001c54682bf004600045488f37003601d4009801702ae053c096810b120a1f0c6324007804600740558001005a001c00480690031001e0168007003a02ac0008069004a007a016c069000e007405580011536002400d8075002f005c0968fa11851005e6ff854900ed001e00e80ab000200842c282bf0046005c003802d1bfe035c2a58066805b002c0118157029e056c38d829d005a08ca003c0170b0a008c01082bf003a02ac00080071bfe035c2a585050036069c0094007802e16140118021057e00740558001018604b46e68381000e3194021858b0dfa1bec37583191cde1b344854007829e) (ReplayFast.packedGroup 2 0x6013c034800300220024002801500d2008c000800f025e00140618006800b0004097800b00d2003c2a98063018a0e04002400b8002000c04e80690002000c04b80690002000c20880110012038c097841b010500260058036800b002c09f40038016004401b800d0006001403480090226))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27484 : (runProg 6 (evenMask 217) (s27484,get4 s27484 0) p27484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h91 h93 h100 h102 h107 h114 h115 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27484 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4563,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),Z5275,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2024,(R (R Z6844 u28 28) u44 44),Z2024,Z2024⟩,⟨Z3323,(R Z7734 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4781 u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1127 u94 94),(R (R Z5398 u90 90) u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7011,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u71 Z365 71),(R Z4945 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5731 u102 102),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2507,(R Z7198 u44 44),Z2507,Z2507⟩,Z3829⟩,⟨⟨(R u30 Z664 30),(R (R Z5087 u84 84) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u36 Z1713 36),Z5849,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R Z2876 u115 115),(R Z7518 u44 44),(R Z2876 u115 115),(R Z2876 u115 115)⟩,(R Z4161 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5304 u115 115),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2080 u102 102),(R Z6874 u44 44),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3382,(R Z7760 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z272,(R Z4835 u76 76),Z272,Z272⟩,⟨(R u71 Z1165 71),(R (R Z5599 u102 102) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2377 126),(R Z7072 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3661⟩,⟨⟨(R u65 Z424 65),(R (R Z5003 u102 102) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z5764,Z1553,Z1553⟩,⟨(R Z2634 u52 52),Z7269,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3881⟩,⟨⟨(R Z703 u94 94),(R (R Z5161 u84 84) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1819 36),Z6733,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 Z2923 116),(R Z7578 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4243⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4707 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5350 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6895,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3437,Z7811,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z316 7),(R Z4881 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1201,(R (R Z5620 u107 107) u115 115),Z1201,Z1201⟩,⟨Z2429,(R Z7103 u44 44),Z2429,Z2429⟩,Z3716⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5028 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z5791 u107 107) u115 115),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R Z2767 u125 125),(R Z7413 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z3982 u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z5192 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1921 u102 102),Z6759,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3029 57),Z7613,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4750 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5379 u90 90),Z1082,Z1082⟩,⟨Z2204,Z6964,Z2204,Z2204⟩,⟨Z3500,(R Z7843 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z333 71),(R Z4919 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1233 u84 84),(R Z5644 u115 115),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7146,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3763⟩,⟨⟨Z599,(R Z5063 u84 84),Z599,Z599⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5816 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2842,Z7463,Z2842,Z2842⟩,(R Z4059 u90 90)⟩,⟨⟨Z788,(R Z5242 u115 115),Z788,Z788⟩,⟨(R u7 Z1990 7),(R Z6808 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3211,(R Z7692 u28 28),Z3211,Z3211⟩,Z4459⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4594 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z5282 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2038,(R Z6852 u44 44),Z2038,Z2038⟩,⟨Z3337,(R Z7743 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5402 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2325,Z7022,Z2325,Z2325⟩,Z3611⟩,⟨⟨(R u71 Z369 71),(R Z4950 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1487 93),(R (R Z5746 u102 102) u115 115),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7239,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3833⟩,⟨⟨Z680,(R Z5120 u84 84),Z680,Z680⟩,⟨(R u114 Z1746 114),(R Z5864 u115 115),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7527 u28 28) u44 44),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4655 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u27 27),Z5309,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u57 Z2086 57),(R Z6880 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3388,(R Z7772 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z294,(R (R Z4857 u76 76) u102 102),Z294,Z294⟩,⟨(R u71 Z1172 71),(R Z5606 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2390 126),(R Z7078 u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3670⟩,⟨⟨Z440,(R Z5011 u102 102),Z440,Z440⟩,⟨(R Z1578 u27 27),Z5771,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2719,(R Z7283 u44 44),Z2719,Z2719⟩,Z3885⟩,⟨⟨(R u7 Z710 7),(R Z5171 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z6738 u28 28),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u57 Z2941 57),(R Z7589 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4727,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R (R Z5365 u90 90) u102 102),Z1046,Z1046⟩,⟨Z2166,Z6900,Z2166,Z2166⟩,⟨Z3445,Z7818,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4895 u76 76) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1207,(R Z5624 u107 107),Z1207,Z1207⟩,⟨(R Z2448 u107 107),Z7119,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3735⟩,⟨⟨Z500,Z5034,Z500,Z500⟩,⟨(R u91 Z1598 91),(R (R Z5797 u107 107) u115 115),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u126 Z2800 126),Z7436,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R u71 Z748 71),(R Z5200 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1928,Z6774,Z1928,Z1928⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7624,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R Z5383 u90 90) u107 107),Z1105,Z1105⟩,⟨(R Z2212 u44 44),(R Z6978 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3506⟩,⟨⟨(R u7 Z337 7),(R Z4926 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1372 91),Z5648,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2485,(R Z7154 u44 44),Z2485,Z2485⟩,Z3801⟩,⟨⟨(R u93 Z628 93),(R (R Z5068 u84 84) u115 115),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1672 1),(R Z5830 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2851,(R Z7470 u44 44),Z2851,Z2851⟩,Z4083⟩,⟨⟨Z800,Z5246,Z800,Z800⟩,⟨(R u7 Z1996 7),(R Z6814 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7698,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4518 u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4611 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z859 u89 89),Z5289,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u36 Z2047 36),(R Z6859 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3353,(R Z7748 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4795 u76 76) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5411 u90 90) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2334,(R Z7031 u44 44),Z2334,Z2334⟩,Z3620⟩,⟨⟨(R u1 Z389 1),Z4983,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5751 u102 102),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u116 (R u114 Z2598 114) 116),(R Z7250 u28 28),(R u116 (R u114 Z2598 114) 116),(R u116 (R u114 Z2598 114) 116)⟩,Z3860⟩,⟨⟨Z687,(R (R Z5138 u84 84) u102 102),Z687,Z687⟩,⟨(R u36 Z1770 36),Z5870,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 Z2905 116),Z7546,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4189 u90 90)⟩⟩,⟨⟨⟨Z35,Z4666,Z35,Z35⟩,⟨(R u91 Z954 91),(R (R Z5341 u90 90) u102 102),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u121 Z2115 121),Z6887,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,(R Z7791 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R Z298 u102 102),(R Z4864 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1183,Z5610,Z1183,Z1183⟩,⟨Z2402,(R Z7085 u28 28),Z2402,Z2402⟩,Z3675⟩,⟨⟨Z459,Z5017,Z459,Z459⟩,⟨(R u93 Z1582 93),(R Z5780 u115 115),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7302,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3931 u102 102)⟩,⟨⟨(R u7 Z719 7),(R Z5177 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,Z6742,Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R (R Z7593 u28 28) u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4735 u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1058 93),(R (R Z5370 u90 90) u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2175,Z6926,Z2175,Z2175⟩,⟨Z3454,Z7824,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z325 71),(R Z4902 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,Z5629,Z1222,Z1222⟩,⟨(R Z2452 u107 107),(R Z7128 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3754⟩,⟨⟨(R Z519 u27 27),(R Z5049 u115 115),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5807 u107 107) u115 115),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2813 126),(R Z7446 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4019 u76 76)⟩,⟨⟨Z761,(R Z5205 u90 90),Z761,Z761⟩,⟨(R Z1946 u46 46),Z6788,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7636,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4761 u76 76) u84 84),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1112,(R (R Z5388 u90 90) u107 107),Z1112,Z1112⟩,⟨(R (R Z2291 u76 76) u107 107),Z6986,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3517⟩,⟨⟨(R u7 Z341 7),Z4933,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1376 91),(R Z5709 u102 102),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2493,Z7164,Z2493,Z2493⟩,Z3808⟩,⟨⟨(R u93 Z637 93),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1695 65),Z5835,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2859,(R Z7485 u44 44),Z2859,Z2859⟩,Z4111⟩,⟨⟨(R Z807 u76 76),(R Z5264 u102 102),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2012 71),(R Z6829 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7709,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4539 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4618 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,Z5295,Z885,Z885⟩,⟨Z2076,(R Z6865 u44 44),Z2076,Z2076⟩,⟨Z3373,(R Z7753 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z267,(R (R Z4829 u76 76) u107 107),Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z5415 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2344 u125 125),Z7046,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3649⟩,⟨⟨(R u1 Z402 1),Z4988,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5756 u107 107) u115 115),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7258,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3866⟩,⟨⟨Z696,(R (R Z5146 u84 84) u102 102),Z696,Z696⟩,⟨(R (R Z1813 u100 100) u107 107),Z6726,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2914,Z7558,Z2914,Z2914⟩,Z4223⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4699 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R Z5345 u90 90),Z976,Z976⟩,⟨(R u121 Z2128 121),(R Z6891 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z7802,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4868 u76 76) u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1195,Z5615,Z1195,Z1195⟩,⟨Z2411,(R Z7097 u28 28),Z2411,Z2411⟩,Z3708⟩,⟨⟨Z484,(R Z5021 u107 107),Z484,Z484⟩,⟨Z1588,Z5785,Z1588,Z1588⟩,⟨Z2749,(R Z7357 u28 28),Z2749,Z2749⟩,(R Z3974 u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R Z5186 u84 84) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1911,Z6747,Z1911,Z1911⟩,⟨Z3018,(R Z7601 u44 44),Z3018,Z3018⟩,(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4746 u76 76) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,(R Z5374 u90 90),Z1072,Z1072⟩,⟨(R Z2185 u122 122),(R Z6942 u44 44),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3472,Z7831,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4910 u84 84) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),Z5634,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7133 u28 28) u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3759⟩,⟨⟨Z551,Z5054,Z551,Z551⟩,⟨Z1649,(R Z5811 u107 107),Z1649,Z1649⟩,⟨Z2827,(R Z7452 u28 28),Z2827,Z2827⟩,(R Z4042 u76 76)⟩,⟨⟨Z777,Z5237,Z777,Z777⟩,⟨(R u7 Z1981 7),Z6798,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3117 116),Z7662,(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4443⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4767 u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R Z5393 u90 90),Z1121,Z1121⟩,⟨Z2295,(R (R Z6997 u28 28) u44 44),Z2295,Z2295⟩,Z3525⟩,⟨⟨(R u71 Z361 71),(R Z4939 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1387 91),(R (R Z5721 u102 102) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2503 u128 128),Z7181,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3825⟩,⟨⟨Z653,(R (R (R Z5083 u84 84) u90 90) u115 115),Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z5844 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2872 u115 115),(R Z7502 u28 28),(R Z2872 u115 115),(R Z2872 u115 115)⟩,(R (R Z4145 u84 84) u102 102)⟩,⟨⟨Z811,Z5269,Z811,Z811⟩,⟨(R u71 Z2019 71),(R Z6840 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3263 u125 125),Z7715,(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R Z4550 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4571 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),Z5276,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2030,(R Z6845 u28 28),Z2030,Z2030⟩,⟨Z3326,(R (R Z7737 u28 28) u44 44),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4786 u76 76) u90 90),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1128 u94 94),(R Z5399 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7012 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3564⟩,⟨⟨(R u71 Z366 71),(R (R Z4947 u90 90) u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5736 u102 102),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u57 Z2518 57),Z7208,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨(R u30 Z666 30),(R Z5117 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u36 Z1714 36),Z5851,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2877 u115 115),(R Z7523 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4643,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5305 u115 115),Z917,Z917⟩,⟨(R Z2081 u100 100),Z6875,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3384,(R Z7762 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z285,(R Z4837 u76 76),Z285,Z285⟩,⟨(R u71 Z1167 71),(R Z5600 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2380 126),Z7074,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3663⟩,⟨⟨(R u65 Z428 65),(R Z5005 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1563,Z5766,Z1563,Z1563⟩,⟨(R Z2635 u52 52),Z7273,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3882⟩,⟨⟨(R Z704 u94 94),(R (R Z5162 u84 84) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1822 36),Z6734,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2928 u128 128),Z7581,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z5351 u90 90),Z1023,Z1023⟩,⟨(R (R Z2161 u46 46) u58 58),Z6896,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3439,(R Z7812 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z317 7),(R Z4882 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,(R Z5621 u107 107),Z1203,Z1203⟩,⟨Z2430,Z7106,Z2430,Z2430⟩,Z3719⟩,⟨⟨(R Z491 u90 90),Z5029,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1594 93),(R Z5793 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2769 u125 125),Z7415,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z3985 u76 76) u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z5195 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1922 u102 102),(R Z6760 u44 44),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z3030 57),(R Z7614 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4299 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4751 u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5380 u90 90),Z1088,Z1088⟩,⟨Z2207,(R Z6967 u44 44),Z2207,Z2207⟩,⟨Z3501,(R Z7845 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z334,(R Z4920 u84 84),Z334,Z334⟩,⟨(R Z1234 u84 84),(R Z5645 u115 115),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2481,Z7147,Z2481,Z2481⟩,Z3764⟩,⟨⟨(R Z620 u29 29),(R (R Z5064 u84 84) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1659,Z5820,Z1659,Z1659⟩,⟨Z2848,(R Z7464 u44 44),Z2848,Z2848⟩,Z4071⟩,⟨⟨Z794,Z5243,Z794,Z794⟩,⟨(R u7 Z1992 7),Z6810,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3231,(R (R Z7693 u28 28) u44 44),Z3231,Z3231⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4603 u107 107) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5284 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z2041 36),Z6856,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3341,(R (R Z7744 u28 28) u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4791 u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5408 u90 90) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2326,Z7024,Z2326,Z2326⟩,Z3612⟩,⟨⟨(R u71 Z370 71),(R Z4951 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5747 u102 102),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u116 (R u114 Z2589 114) 116),Z7241,(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,Z3854⟩,⟨⟨Z682,(R (R Z5122 u84 84) u115 115),Z682,Z682⟩,⟨(R u114 Z1758 114),(R Z5866 u115 115),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7530 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4659,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z5310,Z940,Z940⟩,⟨(R u57 Z2089 57),Z6884,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3390,Z7773,Z3390,Z3390⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4859 u76 76) u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),(R Z5607 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2393 126),Z7079,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3671⟩,⟨⟨Z452,Z5013,Z452,Z452⟩,⟨(R (R Z1579 u27 27) u29 29),Z5772,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2735,Z7284,Z2735,Z2735⟩,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z5174 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6739,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4271 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4731,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1051 93),(R (R Z5366 u90 90) u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2167,Z6910,Z2167,Z2167⟩,⟨Z3446,(R Z7819 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4897 u76 76) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,Z5625,Z1210,Z1210⟩,⟨(R Z2449 u107 107),Z7120,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3737⟩,⟨⟨(R Z514 u27 27),Z5035,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1606,(R Z5798 u107 107),Z1606,Z1606⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7437,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z5201 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1931,(R Z6783 u28 28),Z1931,Z1931⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7627 u44 44),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4758 u76 76) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R (R (R Z5385 u90 90) u107 107) u115 115),Z1106,Z1106⟩,⟨Z2280,(R Z6982 u28 28),Z2280,Z2280⟩,Z3510⟩,⟨⟨(R u7 Z338 7),Z4927,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1373 91),Z5649,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2487,Z7155,Z2487,Z2487⟩,Z3803⟩,⟨⟨(R u93 Z631 93),(R Z5071 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1689 65),(R Z5831 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2853,(R Z7479 u44 44),Z2853,Z2853⟩,Z4091⟩,⟨⟨Z804,(R Z5258 u102 102),Z804,Z804⟩,⟨(R u7 Z1997 7),Z6821,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3254,Z7705,Z3254,Z3254⟩,(R Z4523 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4614 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z5290,Z864,Z864⟩,⟨(R u36 Z2049 36),Z6860,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3355,(R Z7749 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4796 u76 76) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5412 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2336,(R Z7033 u44 44),Z2336,Z2336⟩,Z3644⟩,⟨⟨(R u1 Z392 1),Z4984,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5752 u102 102),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u116 (R u114 Z2599 114) 116),(R Z7252 u28 28),(R u116 (R u114 Z2599 114) 116),(R u116 (R u114 Z2599 114) 116)⟩,Z3861⟩,⟨⟨Z689,(R (R Z5140 u84 84) u102 102),Z689,Z689⟩,⟨(R u36 Z1771 36),Z6713,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2907,Z7547,Z2907,Z2907⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4667,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5342 u90 90),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u121 Z2117 121),Z6888,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,Z7797,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z304 7),(R Z4865 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1187,(R Z5612 u115 115),Z1187,Z1187⟩,⟨Z2404,Z7088,Z2404,Z2404⟩,Z3677⟩,⟨⟨Z461,Z5018,Z461,Z461⟩,⟨(R u93 Z1583 93),(R Z5782 u115 115),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7322 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z720 7),(R (R Z5183 u84 84) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,Z6743,Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R Z7594 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4738 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1060 93),(R (R Z5371 u90 90) u102 102),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2177,Z6939,Z2177,Z2177⟩,⟨Z3469,Z7826,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z326 71),(R Z4904 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,Z5630,Z1223,Z1223⟩,⟨(R Z2453 u107 107),(R Z7129 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3756⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5050 u115 115),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1637,(R (R Z5808 u107 107) u115 115),Z1637,Z1637⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7448 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R Z4022 u76 76)⟩,⟨⟨Z770,(R Z5206 u90 90),Z770,Z770⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6789 u44 44),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7644 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4763 u76 76) u84 84) u115 115),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1114,(R (R Z5389 u90 90) u107 107),Z1114,Z1114⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6988 u44 44),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3519⟩,⟨⟨(R u7 Z342 7),Z4934,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1377 91),(R Z5715 u102 102),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2495,Z7166,Z2495,Z2495⟩,Z3818⟩,⟨⟨(R u93 Z644 93),(R (R Z5078 u84 84) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1698 65),Z5836,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2860,(R Z7491 u28 28),Z2860,Z2860⟩,Z4115⟩,⟨⟨Z808,(R Z5265 u102 102),Z808,Z808⟩,⟨(R u71 Z2013 71),Z6832,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7712,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4545 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4619 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u50 50),Z5296,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6866,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3375,(R Z7754 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z268,(R Z4830 u76 76),Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z5416 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2345 u125 125),Z7048,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3651⟩,⟨⟨(R u65 Z415 65),Z4989,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5757 u107 107),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2629,Z7265,Z2629,Z2629⟩,Z3868⟩,⟨⟨(R Z699 u94 94),(R Z5155 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6727 u44 44),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u116 Z2916 116),(R Z7561 u44 44),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4702 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R (R Z5347 u90 90) u115 115),Z982,Z982⟩,⟨(R Z2131 u107 107),Z6892,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3430,(R Z7804 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4869 u76 76) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1197,Z5616,Z1197,Z1197⟩,⟨Z2413,Z7099,Z2413,Z2413⟩,Z3710⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5022 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1589,Z5786,Z1589,Z1589⟩,⟨Z2758,Z7378,Z2758,Z2758⟩,(R Z3975 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5187 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1914,(R Z6754 u28 28),Z1914,Z1914⟩,⟨(R u57 Z3019 57),Z7605,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4747 u76 76),Z88,Z88⟩,⟨Z1076,(R Z5375 u90 90),Z1076,Z1076⟩,⟨(R Z2186 u122 122),(R Z6949 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3489,Z7834,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z330 71),(R Z4911 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),Z5635,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7140,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3760⟩,⟨⟨Z557,Z5056,Z557,Z557⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5812 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2830,Z7454,Z2830,Z2830⟩,(R Z4043 u76 76)⟩,⟨⟨Z779,(R Z5238 u107 107),Z779,Z779⟩,⟨(R u7 Z1984 7),Z6799,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7668,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4450 u115 115)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4768 u76 76) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1123 u94 94),(R Z5394 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2310,Z7003,Z2310,Z2310⟩,Z3545⟩,⟨⟨(R u71 Z362 71),(R Z4942 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5723 u102 102) u107 107),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2504 u128 128),(R Z7192 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3826⟩,⟨⟨Z654,(R (R Z5084 u84 84) u90 90),Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5846 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2873 u115 115),(R Z7508 u44 44),(R Z2873 u115 115),(R Z2873 u115 115)⟩,(R (R Z4146 u84 84) u102 102)⟩,⟨⟨(R u1 Z814 1),Z5270,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2021 71),(R Z6841 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,(R Z7723 u44 44),Z3317,Z3317⟩,(R Z4551 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4583,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5278 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z2031 36),(R Z6847 u28 28),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3328,(R Z7741 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z194,(R (R (R Z4788 u76 76) u90 90) u102 102),Z194,Z194⟩,⟨Z1129,(R Z5400 u90 90),Z1129,Z1129⟩,⟨(R Z2321 u61 61),Z7017,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3609⟩,⟨⟨(R u71 Z367 71),(R Z4948 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1427 91),(R Z5737 u102 102),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7217 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3831⟩,⟨⟨(R Z674 u46 46),(R (R Z5118 u84 84) u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u36 Z1723 36),Z5852,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2878,(R Z7524 u28 28),Z2878,Z2878⟩,(R (R Z4172 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4647,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z921,Z5307,Z921,Z921⟩,⟨(R (R Z2082 u100 100) u102 102),Z6877,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3385,(R (R Z7763 u28 28) u44 44),Z3385,Z3385⟩⟩,⟨⟨Z287,(R (R Z4852 u76 76) u102 102),Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z5601 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2384 126),Z7075,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3665⟩,⟨⟨(R u65 Z431 65),(R (R Z5007 u102 102) u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1574 u27 27) u29 29),Z5767,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R u116 (R u114 Z2703 114) 116),(R Z7274 u44 44),(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩,Z3883⟩,⟨⟨Z705,(R (R Z5163 u84 84) u107 107),Z705,Z705⟩,⟨(R u36 Z1825 36),Z6735,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u57 Z2939 57),(R Z7584 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,(R (R Z5363 u90 90) u102 102),Z1030,Z1030⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6897 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3441,(R Z7814 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z318 71),(R Z4886 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,(R Z5622 u107 107),Z1205,Z1205⟩,⟨Z2435,Z7107,Z2435,Z2435⟩,Z3722⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5031 u115 115),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1595 93),(R Z5794 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2770 u125 125),Z7416,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z5197 u90 90) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1923,(R Z6769 u28 28),Z1923,Z1923⟩,⟨(R u57 Z3032 57),Z7615,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1090 30),(R Z5381 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2209,(R Z6972 u28 28),Z2209,Z2209⟩,⟨Z3503,Z7847,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z335 7),(R Z4921 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1305 30),(R Z5646 u115 115),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2482,(R Z7148 u44 44),Z2482,Z2482⟩,Z3787⟩,⟨⟨Z621,(R Z5065 u84 84),Z621,Z621⟩,⟨(R u1 Z1663 1),Z5821,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2849,Z7465,Z2849,Z2849⟩,(R Z4079 u102 102)⟩,⟨⟨Z798,Z5244,Z798,Z798⟩,⟨(R u7 Z1993 7),Z6811,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7694 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4604 u107 107) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z5285,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z2042 36),Z6857,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3351,(R Z7745 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4792 u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5409 u90 90) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2330,Z7026,Z2330,Z2330⟩,Z3613⟩,⟨⟨Z386,Z4981,Z386,Z386⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5748 u102 102),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u116 (R u114 Z2590 114) 116),(R Z7248 u28 28),(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,Z3858⟩,⟨⟨Z683,(R Z5124 u84 84),Z683,Z683⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5868 u115 115),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7535 u44 44),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4662,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u27 27),Z5311,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u57 Z2095 57),Z6885,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,(R Z7778 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R Z296 u102 102),(R Z4860 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5608 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2396 u102 102),Z7083,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3672⟩,⟨⟨Z453,Z5014,Z453,Z453⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5773,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7287 u44 44),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3899⟩,⟨⟨(R u7 Z714 7),(R Z5175 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6740,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u57 Z2947 57),(R Z7591 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4733 u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1054 93),(R (R (R Z5368 u90 90) u102 102) u115 115),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2171,(R Z6913 u44 44),Z2171,Z2171⟩,⟨Z3447,Z7822,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z322 71),(R Z4898 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,(R Z5627 u115 115),Z1212,Z1212⟩,⟨(R Z2450 u107 107),Z7121,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3738⟩,⟨⟨Z515,Z5039,Z515,Z515⟩,⟨(R u30 Z1609 30),(R Z5799 u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u126 Z2807 126),(R Z7444 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u71 Z751 71),(R (R Z5203 u90 90) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1937,Z6785,Z1937,Z1937⟩,⟨Z3071,(R Z7629 u44 44),Z3071,Z3071⟩,Z4429⟩⟩,⟨⟨⟨Z141,(R (R (R Z4759 u76 76) u84 84) u107 107),Z141,Z141⟩,⟨Z1108,(R (R Z5386 u90 90) u107 107),Z1108,Z1108⟩,⟨(R (R Z2289 u100 100) u107 107),Z6984,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3512⟩,⟨⟨(R u7 Z339 7),Z4929,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1374 91),Z5651,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2489,Z7158,Z2489,Z2489⟩,Z3805⟩,⟨⟨Z632,(R Z5072 u84 84),Z632,Z632⟩,⟨(R u65 Z1692 65),Z5833,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2854,Z7480,Z2854,Z2854⟩,Z4095⟩,⟨⟨(R Z805 u76 76),(R Z5260 u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2007 71),Z6822,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3256,Z7707,Z3256,Z3256⟩,(R Z4526 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4615 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z869,Z5291,Z869,Z869⟩,⟨Z2054,Z6863,Z2054,Z2054⟩,⟨Z3357,(R (R Z7750 u28 28) u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4797 u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5413 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2339,(R Z7043 u28 28),Z2339,Z2339⟩,Z3645⟩,⟨⟨(R u1 Z398 1),(R Z4986 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5753 u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u116 (R u114 Z2602 114) 116),(R (R Z7253 u28 28) u44 44),(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,Z3862⟩,⟨⟨Z691,(R (R Z5141 u84 84) u102 102),Z691,Z691⟩,⟨(R u36 Z1773 36),Z6723,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 Z2910 116),(R Z7548 u44 44),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4671,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R (R Z5343 u90 90) u107 107),Z971,Z971⟩,⟨(R u121 Z2119 121),Z6889,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R Z7799 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z305 7),(R Z4866 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1189,Z5613,Z1189,Z1189⟩,⟨Z2406,Z7090,Z2406,Z2406⟩,Z3696⟩,⟨⟨Z462,Z5019,Z462,Z462⟩,⟨(R u91 Z1585 91),Z5783,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2745 u61 61),(R Z7354 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3947⟩,⟨⟨(R u7 Z722 7),(R (R Z5184 u84 84) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,(R Z6744 u44 44),Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R Z7596 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4741 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1064 93),(R (R Z5372 u90 90) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2180,Z6940,Z2180,Z2180⟩,⟨Z3470,(R Z7827 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4905 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,Z5631,Z1224,Z1224⟩,⟨Z2454,(R Z7130 u28 28),Z2454,Z2454⟩,Z3757⟩,⟨⟨Z547,Z5051,Z547,Z547⟩,⟨Z1638,(R (R Z5809 u107 107) u115 115),Z1638,Z1638⟩,⟨Z2825,(R (R Z7449 u28 28) u44 44),Z2825,Z2825⟩,(R (R Z4030 u76 76) u115 115)⟩,⟨⟨Z771,(R Z5207 u90 90),Z771,Z771⟩,⟨(R (R Z1950 u46 46) u54 54),Z6790,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7648 u28 28) u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4439⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4765 u76 76) u84 84),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1115,(R Z5390 u90 90),Z1115,Z1115⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6994 u28 28),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3521⟩,⟨⟨(R u7 Z343 7),Z4935,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1384 91),(R Z5716 u102 102),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2498,(R Z7167 u44 44),Z2498,Z2498⟩,Z3823⟩,⟨⟨Z647,(R (R Z5080 u84 84) u90 90),Z647,Z647⟩,⟨(R u65 Z1700 65),Z5837,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2865,Z7494,Z2865,Z2865⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R Z809 u76 76),(R Z5266 u102 102),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2016 71),Z6834,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7713,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4546 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4631 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z897 114),Z5297,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6868,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3378,(R (R Z7755 u28 28) u44 44),Z3378,Z3378⟩⟩,⟨⟨Z269,(R Z4831 u76 76),Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z5417 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2346 u125 125),(R Z7049 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3653⟩,⟨⟨(R u65 Z418 65),Z4990,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5760 u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2632,Z7267,Z2632,Z2632⟩,Z3875⟩,⟨⟨(R Z701 u94 94),(R Z5156 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6731,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u116 Z2917 116),(R Z7563 u44 44),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4235 u115 115)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4703 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5348 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2136,Z6893,Z2136,Z2136⟩,⟨Z3434,(R Z7808 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4875 u76 76) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1198,(R Z5617 u107 107),Z1198,Z1198⟩,⟨Z2425,Z7100,Z2425,Z2425⟩,Z3712⟩,⟨⟨(R Z488 u76 76),(R (R Z5024 u107 107) u115 115),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5787,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2761,(R Z7379 u44 44),Z2761,Z2761⟩,(R (R Z3977 u76 76) u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z5188 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1919 u102 102),Z6756,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3020 57),Z7607,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4295 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4748 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z5377 u90 90) u115 115),Z1077,Z1077⟩,⟨(R Z2187 u122 122),(R Z6955 u44 44),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3491,(R Z7837 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z331 71),(R Z4914 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),Z5636,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7144,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3761⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5057 u84 84) u90 90),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5813 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2836,(R Z7457 u44 44),Z2836,Z2836⟩,(R Z4046 u76 76)⟩,⟨⟨Z780,Z5239,Z780,Z780⟩,⟨(R u7 Z1986 7),Z6801,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3207 126),(R Z7689 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4451 u115 115)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4771 u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1124 u94 94),(R Z5395 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7005 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3546⟩,⟨⟨(R u71 Z363 71),(R (R Z4943 u90 90) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5724 u102 102) u107 107),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2505 u128 128),Z7195,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3827⟩,⟨⟨Z657,(R (R Z5085 u84 84) u90 90),Z657,Z657⟩,⟨Z1706,Z5847,Z1706,Z1706⟩,⟨(R Z2874 u115 115),(R Z7512 u28 28),(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u1 Z817 1),Z5273,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2022 71),(R Z6842 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,Z7726,Z3319,Z3319⟩,(R Z4554 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4590 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z5280 u107 107) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z2036 36),Z6851,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3335,(R Z7742 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4789 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5401 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2323,(R Z7018 u44 44),Z2323,Z2323⟩,Z3610⟩,⟨⟨(R u71 Z368 71),(R Z4949 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5745 u102 102) u115 115),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7220,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3832⟩,⟨⟨Z679,(R Z5119 u84 84),Z679,Z679⟩,⟨(R u36 Z1727 36),(R Z5863 u115 115),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2888,(R Z7526 u28 28),Z2888,Z2888⟩,(R Z4174 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4654 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,Z5308,Z924,Z924⟩,⟨Z2083,(R Z6878 u44 44),Z2083,Z2083⟩,⟨Z3386,(R (R Z7765 u28 28) u44 44),Z3386,Z3386⟩⟩,⟨⟨Z290,(R (R Z4856 u76 76) u102 102),Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5605 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2386 126),Z7077,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3668⟩,⟨⟨(R Z436 u89 89),(R Z5010 u102 102),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1577 u29 29),Z5770,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116),Z7275,(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116),(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116)⟩,Z3884⟩,⟨⟨(R u7 Z707 7),(R Z5170 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1831 36),Z6737,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u57 Z2940 57),(R Z7588 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4723,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1044 u29 29),(R (R (R Z5364 u90 90) u102 102) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2164,Z6898,Z2164,Z2164⟩,⟨Z3443,Z7816,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z319 71),(R Z4888 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,(R Z5623 u107 107),Z1206,Z1206⟩,⟨Z2437,(R Z7118 u28 28),Z2437,Z2437⟩,Z3733⟩,⟨⟨Z493,Z5032,Z493,Z493⟩,⟨(R u91 Z1597 91),(R Z5795 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2771 u125 125),Z7427,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z5198 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,Z6771,Z1925,Z1925⟩,⟨(R u121 Z3045 121),(R Z7623 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4303 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4755 u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R Z5382 u90 90) u107 107),Z1103,Z1103⟩,⟨(R Z2210 u44 44),Z6976,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3505⟩,⟨⟨(R u7 Z336 7),Z4924,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5647,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2484,Z7153,Z2484,Z2484⟩,Z3789⟩,⟨⟨(R Z625 u29 29),(R Z5066 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1666 1),Z5822,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2850,Z7469,Z2850,Z2850⟩,Z4082⟩,⟨⟨Z799,Z5245,Z799,Z799⟩,⟨(R u7 Z1995 7),Z6813,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7696 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4607 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z5288,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2044,Z6858,Z2044,Z2044⟩,⟨Z3352,(R Z7747 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4794 u76 76) u90 90) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5410 u90 90) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2332,(R Z7027 u44 44),Z2332,Z2332⟩,Z3616⟩,⟨⟨Z387,(R Z4982 u107 107),Z387,Z387⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5749 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u114 Z2596 114),(R Z7249 u28 28),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3859⟩,⟨⟨Z685,(R Z5126 u84 84),Z685,Z685⟩,⟨Z1765,Z5869,Z1765,Z1765⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7541,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4663,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z943 u27 27),Z5312,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u57 Z2099 57),Z6886,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3415,(R Z7787 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4863 u76 76) u115 115),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1182,Z5609,Z1182,Z1182⟩,⟨Z2401,Z7084,Z2401,Z2401⟩,Z3674⟩,⟨⟨Z456,(R Z5016 u115 115),Z456,Z456⟩,⟨(R u93 Z1581 93),(R Z5779 u115 115),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7300,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5176 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z6741,Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7592 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4734 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,(R (R Z5369 u90 90) u102 102),Z1056,Z1056⟩,⟨Z2173,Z6925,Z2173,Z2173⟩,⟨Z3449,(R Z7823 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z324 71),(R Z4899 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,Z5628,Z1217,Z1217⟩,⟨Z2451,(R Z7124 u44 44),Z2451,Z2451⟩,Z3739⟩,⟨⟨(R Z518 u27 27),Z5041,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1614,(R Z5800 u107 107),Z1614,Z1614⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z7445 u28 28),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,(R Z4018 u76 76)⟩,⟨⟨Z758,(R Z5204 u90 90),Z758,Z758⟩,⟨(R (R Z1945 u46 46) u54 54),Z6786,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7633 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4431⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4760 u76 76) u84 84),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1109,(R (R Z5387 u90 90) u107 107),Z1109,Z1109⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6985,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3515⟩,⟨⟨(R u7 Z340 7),(R Z4932 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1375 91),Z5652,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2491,(R Z7163 u44 44),Z2491,Z2491⟩,Z3806⟩,⟨⟨(R u93 Z635 93),(R (R Z5075 u84 84) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1694 65),Z5834,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2855,(R Z7483 u44 44),Z2855,Z2855⟩,(R Z4103 u115 115)⟩,⟨⟨(R Z806 u76 76),(R Z5261 u102 102),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2010 71),(R Z6825 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3257,(R Z7708 u44 44),Z3257,Z3257⟩,(R (R Z4535 u102 102) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4616 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z5294,Z875,Z875⟩,⟨Z2064,Z6864,Z2064,Z2064⟩,⟨Z3372,(R Z7751 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z247,(R (R Z4798 u76 76) u90 90),Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5414 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2342 u125 125),Z7045,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3647⟩,⟨⟨(R u1 Z401 1),Z4987,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5754 u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u114 Z2605 114),(R Z7254 u28 28),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3863⟩,⟨⟨Z693,(R (R Z5145 u84 84) u102 102),Z693,Z693⟩,⟨Z1791,Z6724,Z1791,Z1791⟩,⟨(R u116 Z2911 116),(R Z7557 u44 44),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4695 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5344 u90 90),Z973,Z973⟩,⟨(R u121 Z2126 121),Z6890,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,Z7800,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z309 7),(R Z4867 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1193,Z5614,Z1193,Z1193⟩,⟨Z2407,(R Z7091 u44 44),Z2407,Z2407⟩,Z3707⟩,⟨⟨Z473,Z5020,Z473,Z473⟩,⟨(R u91 Z1586 91),Z5784,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2746,(R Z7355 u28 28),Z2746,Z2746⟩,(R Z3955 u115 115)⟩,⟨⟨(R u7 Z723 7),(R (R Z5185 u84 84) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,Z6745,Z1897,Z1897⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7598,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,(R Z4285 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4742 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1067 93),(R (R Z5373 u90 90) u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2183 u122 122),Z6941,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3471,(R Z7829 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z328 71),(R Z4908 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,(R Z5633 u115 115),Z1228,Z1228⟩,⟨Z2463,(R Z7132 u28 28),Z2463,Z2463⟩,Z3758⟩,⟨⟨Z548,Z5053,Z548,Z548⟩,⟨Z1640,(R (R Z5810 u107 107) u115 115),Z1640,Z1640⟩,⟨Z2826,(R Z7450 u28 28),Z2826,Z2826⟩,(R Z4038 u76 76)⟩,⟨⟨Z774,(R Z5236 u102 102),Z774,Z774⟩,⟨Z1977,(R Z6796 u28 28),Z1977,Z1977⟩,⟨(R u116 Z3106 116),Z7660,(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4442⟩⟩,⟨⟨⟨Z162,(R (R Z4766 u76 76) u84 84),Z162,Z162⟩,⟨Z1118,(R (R Z5392 u90 90) u115 115),Z1118,Z1118⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6996 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3524⟩,⟨⟨(R u7 Z344 7),Z4936,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1386 91),(R (R (R Z5720 u102 102) u107 107) u115 115),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2501 u128 128),(R Z7169 u44 44),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3824⟩,⟨⟨Z652,(R (R Z5081 u84 84) u90 90),Z652,Z652⟩,⟨(R u65 Z1701 65),(R Z5843 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2866,(R Z7497 u44 44),Z2866,Z2866⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z810 u76 76),(R Z5267 u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2018 71),(R Z6835 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7714 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4547 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z909 114),(R Z5303 u115 115),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6869,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3380,(R (R Z7759 u28 28) u44 44),Z3380,Z3380⟩⟩,⟨⟨Z270,(R (R Z4833 u76 76) u115 115),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5598 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2347 u125 125),Z7050,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3656⟩,⟨⟨(R u65 Z422 65),(R Z5002 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5761,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2633,(R Z7268 u44 44),Z2633,Z2633⟩,Z3880⟩,⟨⟨(R Z702 u94 94),(R (R Z5157 u84 84) u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6732,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z2920,(R Z7568 u28 28),Z2920,Z2920⟩,Z4239⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4704 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5349 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6894,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3436,Z7809,Z3436,Z3436⟩⟩,⟨⟨(R u7 Z315 7),(R Z4876 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1200,(R Z5618 u107 107),Z1200,Z1200⟩,⟨Z2426,Z7102,Z2426,Z2426⟩,Z3713⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5027 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5788,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2766 u125 125),Z7404,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z5191 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1920 u102 102),Z6757,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3021 57),Z7609,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4297 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5378 u90 90),Z1079,Z1079⟩,⟨(R Z2188 u122 122),(R Z6961 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3498,(R Z7839 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z332 71),(R Z4917 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,Z5637,Z1232,Z1232⟩,⟨(R (R Z2479 u44 44) u64 64),Z7145,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3762⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5060 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5815 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2838,Z7461,Z2838,Z2838⟩,(R Z4058 u90 90)⟩,⟨⟨Z783,Z5240,Z783,Z783⟩,⟨(R u7 Z1987 7),(R Z6802 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7690 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,Z4455⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4774 u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1126 u94 94),(R Z5396 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7009,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R u71 Z364 71),(R Z4944 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5730 u102 102),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2506 u128 128),Z7197,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3828⟩,⟨⟨Z663,(R (R Z5086 u84 84) u90 90),Z663,Z663⟩,⟨Z1712,Z5848,Z1712,Z1712⟩,⟨Z2875,Z7515,Z2875,Z2875⟩,(R Z4158 u84 84)⟩,⟨⟨(R u1 Z823 1),Z5274,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2023 71),(R Z6843 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,(R Z7729 u44 44),Z3321,Z3321⟩,Z4561⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27484 ok27484)
