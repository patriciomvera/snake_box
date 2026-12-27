import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348770959418) (lf 6494019608349008805910) (lf 57349)) (node (lf 88858040197222780681601030) (lf 981879282807029804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 1035953265466703930) (lf 5436465227) (lf 5436465227)) (node (lf 17114800375) (lf 1103489670777962516) (lf 17114800375) (lf 17114800375))) (node (node (lf 1400971) (lf 1144000075715215388) (lf 855785096081817648) (lf 1400971)) (node (lf 91882494582086001678942224) (lf 117653516009524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106603593) (lf 8412634141893413404744) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 134702925594656) (lf 3162391) (lf 3162391))) (node (node (lf 46732801187861) (lf 1026915279751708712) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956087) (lf 1080987063388209204) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018385) (lf 8486529211176512684116) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490133) (lf 1103500667773452336) (lf 3490133) (lf 3490133))) (node (node (lf 18143888187405) (lf 981896874993221672) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670170696942895236) (lf 9150593966940080570422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574823) (lf 1130493675550572552) (lf 69826572574823) (lf 69826572574823)) (node (lf 100064886702120) (lf 6051198665889813790732) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 1597573) (lf 1008926172627337306) (lf 7969903251635556663322) (lf 1597573)) (node (lf 2751782921) (lf 8412616112101741101100) (lf 2751782921) (lf 2751782921)) (node (lf 101553901283135817486237712) (lf 7822320312737077985344) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905573990584) (lf 1130494776001740822) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7527046286980976582794) (lf 1116978477548388380) (lf 104459913527358) (lf 7527046286980976582794)) (node (lf 100067571941522) (lf 1035933474257109044) (lf 100067571941522) (lf 100067571941522)) (node (lf 136903762043081) (lf 8486484168583169130568) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326241) (lf 1130500274499485732) (lf 3326241) (lf 3326241))) (node (node (lf 12282159251) (lf 126450682724392) (lf 12282159251) (lf 12282159251)) (node (lf 139650796011678) (lf 1144050653250650164) (lf 139650796011678) (lf 139650796011678)) (node (lf 15369789603) (lf 8486529212276024311894) (lf 15369789603) (lf 15369789603)) (node (lf 3408225) (lf 138001460625470) (lf 3408225) (lf 3408225))) (node (node (lf 2080595991) (lf 1144031961552699432) (lf 2080595991) (lf 2080595991)) (node (lf 126458200178882) (lf 1035933474257109050) (lf 126458200178882) (lf 126458200178882)) (node (lf 131957436235982) (lf 1103500665089097736) (lf 131957436235982) (lf 131957436235982)) (node (lf 94567328596012) (lf 6125012663782550487052) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 4630683653) (lf 864776894657396764) (lf 7231889378995314442276) (lf 4630683653)) (node (lf 1417261) (lf 8486466138791496826924) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 954868681233039424) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 137998776385558) (lf 3162371) (lf 3162371))) (node (node (lf 113260302041226) (lf 7896161312436369653788) (lf 113260302041226) (lf 113260302041226)) (node (lf 100617327796375) (lf 954875276826345524) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 1080973869248757832) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 134702523793446) (lf 3244337) (lf 3244337))) (node (node (lf 14564139157) (lf 112155286781992) (lf 14564139157) (lf 14564139157)) (node (lf 14161584323) (lf 8043645207327418089526) (lf 14161584323) (lf 14161584323)) (node (lf 16577847527) (lf 1144034160576118874) (lf 16577847527) (lf 16577847527)) (node (lf 3473779) (lf 134706147213392) (lf 3473779) (lf 3473779))) (node (node (lf 2617548835) (lf 1080990361923141672) (lf 2617548835) (lf 2617548835)) (node (lf 118760746287240) (lf 963882476215304250) (lf 118760746287240) (lf 118760746287240)) (node (lf 811091) (lf 1130494775330652172) (lf 811091) (lf 811091)) (node (lf 119856096297012) (lf 7969759128750899150860) (lf 119856096297012) (lf 119856096297012)))) (node (node (node (lf 9740061023700435124228) (lf 8412490002516081475612) (lf 882806693175001126) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 1116987273641803820) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 8486511185782886891584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 1130511268944838682) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 9371972895929856196636) (lf 1204243) (lf 1204243)) (node (lf 3959775259) (lf 1026938369496236084) (lf 3959775259) (lf 3959775259)) (node (lf 14832804045) (lf 8043744303011894837332) (lf 14832804045) (lf 14832804045)) (node (lf 3162443) (lf 1103489672254357546) (lf 3162443) (lf 3162443))) (node (node (lf 85232590957989897477251082) (lf 1026926274868150312) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111478853827) (lf 8412670160794827784246) (lf 117111478853827) (lf 117111478853827)) (node (lf 7584129065) (lf 9372026979807314968678) (lf 7584129065) (lf 7584129065)) (node (lf 3506559) (lf 6494001586253917896712) (lf 3506559) (lf 3506559))) (node (node (lf 55528894308389) (lf 1026915279751774252) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 117654858416186) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1130485979774369812) (lf 1728691) (lf 1728691)) (node (lf 109955995090955) (lf 7010456383720266088468) (lf 109955995090955) (lf 109955995090955))))) (node (node (node (node (lf 548869) (lf 105560230330375) (lf 747682203089240090) (lf 548869)) (node (lf 88859811120685952352403462) (lf 94565114003500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1144039658134208570) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 137998642053140) (lf 17114783975) (lf 17114783975))) (node (node (lf 80999653353768227677749252) (lf 9371765730346996776988) (lf 909831590682116158) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 126450682773556) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882121) (lf 7896161336625625464904) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 138002265882656) (lf 3293463) (lf 3293463))) (node (node (lf 10537312389) (lf 1116987273641295912) (lf 10537312389) (lf 10537312389)) (node (lf 96111964126363120197550110) (lf 1080989262411497524) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315920) (lf 9150666041026793046100) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211609) (lf 1130534360165761072) (lf 3211609) (lf 3211609))) (node (node (lf 86322065875085) (lf 1117004865827602472) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503794371) (lf 9371981917422762115126) (lf 15503794371) (lf 15503794371)) (node (lf 69826438324327) (lf 1130496974085505032) (lf 69826438324327) (lf 69826438324327)) (node (lf 119856096297000) (lf 828743704692031500) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 1335443) (lf 1080989264223535204) (lf 91264834125856) (lf 1335443)) (node (lf 3288670217) (lf 9371846803936382615596) (lf 3288670217) (lf 3288670217)) (node (lf 1728595) (lf 8486403099391829803072) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 134702523662358) (lf 2007261) (lf 2007261))) (node (node (lf 647185) (lf 8043645193033766928412) (lf 972888576495386698) (lf 647185)) (node (lf 34638307581975) (lf 1144019866924613684) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 8486511190180933402696) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 1103489671851704356) (lf 3211559) (lf 3211559))) (node (node (lf 100615985488019) (lf 139646432870440) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356162593) (lf 954863182198292534) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778560549) (lf 9150666042126304673878) (lf 6778560549) (lf 6778560549)) (node (lf 3359083) (lf 1130514570298343492) (lf 3359083) (lf 3359083))) (node (node (lf 6375596055) (lf 119853881704488) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 1144019866924613690) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 1130534357481406472) (lf 1974385) (lf 1974385)) (node (lf 1116987274916986924) (lf 7969687071156861091852) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 11074084997) (lf 1008892084880736284) (lf 7231916400593078714404) (lf 11074084997)) (node (lf 26941055082509) (lf 9150566939844758159404) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 8043744292016778559552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227907) (lf 1103472078994309146) (lf 3227907) (lf 3227907))) (node (node (lf 3288473613) (lf 8265105201110486532124) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 112157300195380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241098) (lf 9372026963314640552008) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3522869) (lf 1130514568285077542) (lf 3522869) (lf 3522869))) (node (node (lf 118759605059732) (lf 123151745237032) (lf 118759605059732) (lf 118759605059732)) (node (lf 1859779) (lf 7822320307239519846454) (lf 1859779) (lf 1859779)) (node (lf 7584145509) (lf 1035951066711900256) (lf 7584145509) (lf 7584145509)) (node (lf 3408249) (lf 1103512765085892696) (lf 3408249) (lf 3408249))) (node (node (lf 11476967587) (lf 139646433312808) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 1144026463994478650) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 134702523580428) (lf 2007267) (lf 2007267)) (node (lf 131950724382772) (lf 882806691430170636) (lf 131950724382772) (lf 131950724382772)))) (node (node (node (lf 9740205152083120300038) (lf 85765799706652) (lf 101166210596902) (lf 9740205152083120300038)) (node (lf 7449468971) (lf 954863182198259764) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856315822162) (lf 8486529200181396406336) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3195149) (lf 1130522264061280282) (lf 3195149) (lf 3195149))) (node (node (lf 5570224147) (lf 1080949679992946716) (lf 5570224147) (lf 5570224147)) (node (lf 483373) (lf 1117010363385823284) (lf 483373) (lf 483373)) (node (lf 53332690034775) (lf 8855401042256591503444) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391821) (lf 1103500667370799146) (lf 3391821) (lf 3391821))) (node (node (lf 120407060603027) (lf 1144019866924613672) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747322053) (lf 8265105215404137693238) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121098313) (lf 9372063014101892137072) (lf 8121098313) (lf 8121098313)) (node (lf 85765396856843) (lf 828759097586614280) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 125905692565667) (lf 1116987273641361452) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1008926169741606970) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007253) (lf 1103472078591655956) (lf 2007253) (lf 2007253)) (node (lf 116557561364538) (lf 855765297221861396) (lf 116557561364538) (lf 116557561364538))))) (node (node (node (node (lf 286731) (lf 1008916274136809483) (lf 972862187813208090) (lf 286731)) (node (lf 126456052375714) (lf 7527136367765052981292) (lf 126456052375714) (lf 126456052375714)) (node (lf 1958095) (lf 1144040757645852730) (lf 1958095) (lf 1958095)) (node (lf 16577781943) (lf 1130534358286712852) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293082253) (lf 954848888547131420) (lf 909834889216999492) (lf 95118293082253)) (node (lf 131954281685164) (lf 139646432919604) (lf 131954281685164) (lf 131954281685164)) (node (lf 66526963769417) (lf 9150539933640156676168) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 138003205521440) (lf 3244315) (lf 3244315))) (node (node (lf 954848892909928580) (lf 105557411659816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 1080990361923141684) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843420) (lf 8855419057754612645974) (lf 1843420) (lf 1843420)) (node (lf 3440987) (lf 138002266783818) (lf 3440987) (lf 3440987))) (node (node (lf 120956816408716) (lf 1035944469373550632) (lf 120956816408716) (lf 120956816408716)) (node (lf 14430101699) (lf 9372062982216054931510) (lf 14430101699) (lf 14430101699)) (node (lf 110620845065368920025317422) (lf 138001058430984) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 9329000488) (lf 666609716033650700) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 1089541) (lf 136348770959466) (lf 104458973855776) (lf 1089541)) (node (lf 58827831894059) (lf 9371864818334892130348) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430150867) (lf 9371846814931498893376) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640414) (lf 1103489670912180246) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 647215) (lf 9371810766343270563868) (lf 647215) (lf 647215)) (node (lf 101717107957911) (lf 981894675969933364) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930377) (lf 1026930673317609544) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326247) (lf 137999715794980) (lf 3326247) (lf 3326247))) (node (node (lf 10134659209) (lf 918834384642424872) (lf 10134659209) (lf 10134659209)) (node (lf 106115624272048) (lf 1026920777309962294) (lf 106115624272048) (lf 106115624272048)) (node (lf 134155788370084) (lf 1008926170412744794) (lf 134155788370084) (lf 134155788370084)) (node (lf 3285391) (lf 1130534361507938372) (lf 3285391) (lf 3285391))) (node (node (lf 12819095703) (lf 1035951066443415592) (lf 12819095703) (lf 12819095703)) (node (lf 5973352521) (lf 981894675969933370) (lf 5973352521) (lf 5973352521)) (node (lf 7583965233) (lf 1130485979237498892) (lf 7583965233) (lf 7583965233)) (node (lf 105557411659787) (lf 972854491231813644) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 13221601413) (lf 1116978477548240924) (lf 882806693040783396) (lf 13221601413)) (node (lf 97318390243469) (lf 8855446056262632734764) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785989) (lf 9371909865326282195008) (lf 121510330785989) (lf 121510330785989)) (node (lf 3350935) (lf 1103475377529241626) (lf 3350935) (lf 3350935))) (node (node (lf 5435957257) (lf 8855419025868775440412) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 1026937269984591924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 9371927886321861476428) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244351) (lf 134701315244070) (lf 3244351) (lf 3244351))) (node (node (lf 1269787) (lf 131948912001064) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 8486403093894271664182) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121098343) (lf 9372026976508780085344) (lf 8121098343) (lf 8121098343)) (node (lf 3539321) (lf 630578719991365640) (lf 3539321) (lf 3539321))) (node (node (lf 12013854883) (lf 819749693805723692) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 116555346772026) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 1130514566540247052) (lf 2023651) (lf 2023651)) (node (lf 864791188308672523) (lf 1071957875780075532) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 109960827576452) (lf 963856087936040988) (lf 828759099868315690) (lf 109960827576452)) (node (lf 1450033) (lf 100062672109620) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 9371981922920320254016) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162383) (lf 137999715434528) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 819749693805658152) (lf 14161191059) (lf 14161191059)) (node (lf 532509) (lf 1035947767908483124) (lf 532509) (lf 532509)) (node (lf 69825364451415) (lf 8412697198885266473044) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244369) (lf 1130534359763107882) (lf 3244369) (lf 3244369))) (node (node (lf 981871590655615114) (lf 1008916274136809512) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111478853765) (lf 8265123229802647207990) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076604459) (lf 1130484879457419272) (lf 61030076604459) (lf 61030076604459)) (node (lf 864776899690758172) (lf 972878683709308936) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 125355399856260) (lf 7379517379178834346028) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849485) (lf 1080983764853276730) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147479) (lf 1103475377126588436) (lf 8121147479) (lf 8121147479)) (node (lf 119856096297018) (lf 101165002522644) (lf 119856096297018) (lf 119856096297018))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981896878281670732) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 9150449846254446313516) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843418185) (lf 1117024657037197370) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905708437720) (lf 137998775877654) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 112711552966797) (lf 1026906483658801180) (lf 12348801104) (lf 112711552966797)) (node (lf 3959873587) (lf 963875879145439284) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043093) (lf 9150548940839411433544) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178785) (lf 1103473179177041956) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044238822162438) (lf 117653515960360) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565935550622) (lf 136347495776308) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181475939) (lf 1008923971389489238) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 16845832286) (lf 3277151) (lf 3277151))) (node (node (lf 2214846491) (lf 1008923970718318632) (lf 2214846491) (lf 2214846491)) (node (lf 117661570236610) (lf 963875879145439290) (lf 117661570236610) (lf 117661570236610)) (node (lf 132507192058063) (lf 1130511267736879112) (lf 132507192058063) (lf 132507192058063)) (node (lf 136348770959400) (lf 5682272791614206427148) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 4630585349) (lf 774704900767809564) (lf 828753601907441700) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 9371900847131911159852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 9371864829330008408128) (lf 14698602707) (lf 14698602707)) (node (lf 140204511772910) (lf 137998776270870) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1695889) (lf 8855337961075482624028) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 109958276907060) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150593986187843240136) (lf 1035937872572366920) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3260715) (lf 1130534359360454692) (lf 3260715) (lf 3260715))) (node (node (lf 14563860617) (lf 1026920777309929512) (lf 14563860617) (lf 14563860617)) (node (lf 1597507) (lf 1144014369366425654) (lf 1597507) (lf 1597507)) (node (lf 7986864231) (lf 1035947768177016922) (lf 7986864231) (lf 7986864231)) (node (lf 3482023) (lf 138002266046538) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164884652048) (lf 1080989262411497512) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564270277) (lf 109958276907066) (lf 14564270277) (lf 14564270277)) (node (lf 16175186096) (lf 137998104789004) (lf 16175186096) (lf 16175186096)) (node (lf 116553870114827) (lf 8781388846397831544844) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 73735) (lf 7822194192156302082076) (lf 855774095462613028) (lf 73735)) (node (lf 95119165653132) (lf 9150611975841031946284) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510330671253) (lf 981890278997311552) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 138001058578458) (lf 3383707) (lf 3383707))) (node (node (lf 9731940489) (lf 9150593952646429409308) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 1117009263874179124) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 9150611993433217990732) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 1130500274902138922) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 954868679756480552) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926090784102505085681668) (lf 8486421108292781178934) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121016361) (lf 9371981942711529554020) (lf 8121016361) (lf 8121016361)) (node (lf 3359103) (lf 6493992579054663139336) (lf 3359103) (lf 3359103))) (node (node (lf 8338730055520019054755) (lf 954857684640104492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 981902372551442490) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 134699570413580) (lf 2056403) (lf 2056403)) (node (lf 1080963975456096310) (lf 972854491634925580) (lf 1080963975456096310) (lf 1080963975456096310)))) (node (node (node (lf 352267) (lf 1035913683047710748) (lf 855785095679164458) (lf 352267)) (node (lf 62125695672361) (lf 105557411708980) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577650839) (lf 9372026958916594040896) (lf 16577650839) (lf 16577650839)) (node (lf 3293455) (lf 138000118136864) (lf 3293455) (lf 3293455))) (node (node (lf 12013756563) (lf 954857684640038952) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 1144034160575987764) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 8486511196778003169364) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375445) (lf 1103489672657010736) (lf 3375445) (lf 3375445))) (node (node (lf 18143888236565) (lf 1080973869248479272) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 8855419040162426601526) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929895) (lf 1130488177992351752) (lf 62129856929895) (lf 62129856929895)) (node (lf 94560953106439) (lf 972852292611670024) (lf 94560953106439) (lf 94560953106439))) (node (node (lf 30239724216359) (lf 864785690750566444) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027404) (lf 123152416636986) (lf 120960038027404) (lf 120960038027404)) (node (lf 8523800631) (lf 134702523645972) (lf 8523800631) (lf 8523800631)) (node (lf 7114014727) (lf 693636812295585814) (lf 7114014727) (lf 7114014727)))))) (node (node (node (node (node (lf 90117) (lf 900825483422728203) (lf 909828289865531414) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1008900880973905964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 125351439925306) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 1103492969312894996) (lf 16712130791) (lf 16712130791))) (node (node (lf 1663115) (lf 819740897981153308) (lf 101166881570864) (lf 1663115)) (node (lf 91882494649641645491191824) (lf 119852807700532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 8486421118188385828936) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 138001460477984) (lf 3211543) (lf 3211543))) (node (node (lf 10182981046450943836164) (lf 1035922479140667432) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823216705591) (lf 1117015860944044084) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 9150611997831264501844) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359063) (lf 1130522265537675312) (lf 3359063) (lf 3359063))) (node (node (lf 2214830101) (lf 1008918473160097832) (lf 2214830101) (lf 2214830101)) (node (lf 8412670172895966150788) (lf 9150611981338590085174) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856897103) (lf 1103473177297993736) (lf 62129856897103) (lf 62129856897103)) (node (lf 9328607272) (lf 6124985642184786214924) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 1204363) (lf 1080983766665396314) (lf 747687700647411744) (lf 1204363)) (node (lf 26940786647049) (lf 8486403088396713525292) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553901350691461298487312) (lf 8043681241621995257920) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2089211) (lf 1103475377260806166) (lf 2089211) (lf 2089211))) (node (node (lf 7527046286980775231620) (lf 1144000075715264540) (lf 972881979425620030) (lf 7527046286980775231620)) (node (lf 3557072917) (lf 105560230330420) (lf 3557072917) (lf 3557072917)) (node (lf 14564384969) (lf 9150566955237920948296) (lf 14564384969) (lf 14564384969)) (node (lf 3195173) (lf 134702523777060) (lf 3195173) (lf 3195173))) (node (node (lf 12282224791) (lf 7113965608) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 864791188308705334) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 9150611998930776129622) (lf 15504007363) (lf 15504007363)) (node (lf 3490145) (lf 1130522266477199422) (lf 3490145) (lf 3490145))) (node (node (lf 4228112411) (lf 1008926169741606952) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 105560230330426) (lf 1646665) (lf 1646665)) (node (lf 139654084813006) (lf 1130522262853320712) (lf 139654084813006) (lf 139654084813006)) (node (lf 981879282806915079) (lf 6272586616372495335436) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 4630814725) (lf 900805692213231644) (lf 765702101975515172) (lf 4630814725)) (node (lf 26941055131685) (lf 8265123224305089069100) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043744303020015894674) (lf 8855392024062220468288) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3187075) (lf 1130534358420930582) (lf 3187075) (lf 3187075))) (node (node (lf 1187857) (lf 8265096193911231774748) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 981896874993221684) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 1117002666804592712) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260721) (lf 138001058676774) (lf 3260721) (lf 3260721))) (node (node (lf 14564139145) (lf 116553870164008) (lf 14564139145) (lf 14564139145)) (node (lf 15235326147) (lf 8412580088802280210486) (lf 15235326147) (lf 15235326147)) (node (lf 16040911015) (lf 9372026973210245202010) (lf 16040911015) (lf 16040911015)) (node (lf 3506547) (lf 138004682096720) (lf 3506547) (lf 3506547))) (node (node (lf 2885984291) (lf 1117019159478976552) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 981896874993221690) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 1130496974353940492) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 123154631229492) (lf 792710505600253964) (lf 123154631229492) (lf 123154631229492)))) (node (node (node (lf 9740205138888510980100) (lf 9150359765465805717532) (lf 909828290939273254) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 100059450884148) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834291348) (lf 1008911876761583680) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293449) (lf 1130514567479771162) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 1035913683316555804) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1035945568885194804) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 8265105231896812109908) (lf 14832803997) (lf 14832803997)) (node (lf 3195211) (lf 1130511270018580522) (lf 3195211) (lf 3195211))) (node (node (lf 85232590957989897410068490) (lf 1035933474257109032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571876035) (lf 9150539923744552026166) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121000009) (lf 9372063008604333998182) (lf 8121000009) (lf 8121000009)) (node (lf 3539327) (lf 828753600028393480) (lf 3539327) (lf 3539327))) (node (node (lf 55528894341157) (lf 1035922479140732972) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 1080981565829988410) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056518695862450) (lf 1130488178797658132) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 109960491499578) (lf 7969687075554907602964) (lf 109960491499578) (lf 109960491499578))))) (node (node (node (node (lf 286727) (lf 1144019866924613643) (lf 765696601867157530) (lf 286727)) (node (lf 127005875298467) (lf 1080958476085575724) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 126450951569466) (lf 7449862223) (lf 7449862223)) (node (lf 17114783959) (lf 1103500665894404116) (lf 17114783959) (lf 17114783959))) (node (node (lf 81000833945388945089052676) (lf 864776894657544220) (lf 104465953325118) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 7114014772) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332425) (lf 8265096218100487585864) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 16442327072) (lf 3326231) (lf 3326231))) (node (node (lf 14295474325) (lf 1144008871808172072) (lf 14295474325) (lf 14295474325)) (node (lf 96114251527134608856825886) (lf 1117018059967332404) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457315872) (lf 9372062998708729348180) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277145) (lf 138001461477438) (lf 3277145) (lf 3277145))) (node (node (lf 121506572181645) (lf 963886874261880872) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430101705) (lf 1080963973644107830) (lf 14430101705) (lf 14430101705)) (node (lf 61030076833871) (lf 1103478674856214536) (lf 61030076833871) (lf 61030076833871)) (node (lf 123154631229480) (lf 7010429357724455305228) (lf 123154631229480) (lf 123154631229480)))) (node (node (node (lf 1597587) (lf 1080990363735162982) (lf 101166881308704) (lf 1597587)) (node (lf 1400875) (lf 8412634126500250615852) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 900825485704495168) (lf 5839167571) (lf 5839167571)) (node (lf 16779215068) (lf 138001058545686) (lf 16779215068) (lf 16779215068))) (node (node (lf 253963) (lf 8412580074508629049372) (lf 1071967769371328586) (lf 253963)) (node (lf 11437512784544503578662) (lf 918844280247222324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762026697) (lf 9150593976835685220424) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227943) (lf 1103492970386636836) (lf 3227943) (lf 3227943))) (node (node (lf 118208171532435) (lf 100059450884136) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362477601) (lf 963870381587251254) (lf 4362477601) (lf 4362477601)) (node (lf 1603336999258325028) (lf 9372026971011221946454) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391851) (lf 134703328395332) (lf 3391851) (lf 3391851))) (node (node (lf 6375858207) (lf 1080983764853276712) (lf 6375858207) (lf 6375858207)) (node (lf 5973286981) (lf 918844280247222330) (lf 5973286981) (lf 5973286981)) (node (lf 7584211025) (lf 1103463281961631756) (lf 7584211025) (lf 7584211025)) (node (lf 100064886702132) (lf 765688905285763084) (lf 100064886702132) (lf 100064886702132)))) (node (node (node (lf 13221568645) (lf 1026906483658653724) (lf 792723699739787300) (lf 13221568645)) (node (lf 97318390292645) (lf 9371927868729675431980) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 8265105220901695832128) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3252619) (lf 1130493676758532122) (lf 3252619) (lf 3252619))) (node (node (lf 5435957261) (lf 9150548916650155622428) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 1117004865827602484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820241050) (lf 9372062992111659581512) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3359031) (lf 134701315129382) (lf 3359031) (lf 3359031))) (node (node (lf 972878684649324680) (lf 125351036928040) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161633475) (lf 8043681236124437119030) (lf 14161633475) (lf 14161633475)) (node (lf 8121016421) (lf 8855473106447699329120) (lf 8121016421) (lf 8121016421)) (node (lf 3424633) (lf 1130534362850115672) (lf 3424633) (lf 3424633))) (node (node (lf 12013838499) (lf 1117024657037197352) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 963886874261880890) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 138001058463756) (lf 2007251) (lf 2007251)) (node (lf 136347495333899) (lf 909828289194442764) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 9731907717) (lf 864776894657495068) (lf 1071957877524906022) (lf 9731907717)) (node (lf 4228243495) (lf 963870381587218484) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419557713788950) (lf 9371972915721065496640) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3244301) (lf 137999044821018) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 1144000075715657756) (lf 10134659219) (lf 10134659219)) (node (lf 483357) (lf 1144031961552699444) (lf 483357) (lf 483357)) (node (lf 69825498701915) (lf 9150548947436481200212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457357) (lf 1130522265135022122) (lf 3457357) (lf 3457357))) (node (node (lf 120407194820755) (lf 918844280247222312) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840344261) (lf 8855401025763917086774) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121098281) (lf 1103458883646619656) (lf 8121098281) (lf 8121098281)) (node (lf 85771235524636) (lf 855785093397463048) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 125905692565637) (lf 1144008871808237612) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104516) (lf 1026940568519524410) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023543) (lf 1130493676355878932) (lf 2023543) (lf 2023543)) (node (lf 117653516009483) (lf 972858889278324756) (lf 117653516009483) (lf 117653516009483))))) (node (node (node (node (lf 286739) (lf 1035937874786959432) (lf 1071941381091754010) (lf 286739)) (node (lf 15436529831) (lf 8265006130714777223212) (lf 15436529831) (lf 15436529831)) (node (lf 53331750412361) (lf 131948912394298) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577650871) (lf 1103466581167652886) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479126669) (lf 963856087936090140) (lf 107764488208452) (lf 112710479126669)) (node (lf 131953275011216) (lf 900825483422728244) (lf 131953275011216) (lf 131953275011216)) (node (lf 12691792317210438565960) (lf 9371900862525073948744) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277083) (lf 16442441760) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 109955995041832) (lf 1237015) (lf 1237015)) (node (lf 140200686117047) (lf 1117019159478976564) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843416) (lf 9371927891819419615318) (lf 1843416) (lf 1843416)) (node (lf 3473755) (lf 16443179088) (lf 3473755) (lf 3473755))) (node (node (lf 990878240020267148) (lf 1117009263874179112) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843523) (lf 900825483422728250) (lf 15503843523) (lf 15503843523)) (node (lf 110621361578709332567638062) (lf 1103486371437723656) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 131948911853575) (lf 7969660049559096819724) (lf 131948911853575) (lf 131948911853575)))) (node (node (node (lf 872488965) (lf 1117024658312331376) (lf 972881979022753824) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 7896161321232462676012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 8265060184905422045248) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 1103492969447112726) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 81605370723245044590002182) (lf 7527172387765978988572) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 1008916274136809524) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 8855464086054305038408) (lf 15101272265) (lf 15101272265)) (node (lf 3162411) (lf 1103500666968145956) (lf 3162411) (lf 3162411))) (node (node (lf 12416376981) (lf 954863182198259752) (lf 12416376981) (lf 12416376981)) (node (lf 12953567416) (lf 1035927976698921014) (lf 12953567416) (lf 12953567416)) (node (lf 1099004218327990436) (lf 8855446081551400173658) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309935) (lf 134703731048522) (lf 3309935) (lf 3309935))) (node (node (lf 104464276209814) (lf 1117015860944044072) (lf 104464276209814) (lf 104464276209814)) (node (lf 48933703852041) (lf 1008916274136809530) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792661942320) (lf 1103466580496564236) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 105562444922932) (lf 828752500785184780) (lf 105562444922932) (lf 105562444922932)))) (node (node (node (lf 11074183301) (lf 774704901304713244) (lf 101166076264484) (lf 11074183301)) (node (lf 792728653582860428) (lf 9150593961442522431532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112149942421) (lf 8265123235300205346880) (lf 117112149942421) (lf 117112149942421)) (node (lf 3482023) (lf 1130496975293464602) (lf 3482023) (lf 3482023))) (node (node (lf 3288604689) (lf 9150566931048665137180) (lf 3288604689) (lf 3288604689)) (node (lf 12953526455) (lf 1035944469373550644) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 8486511192379956658252) (lf 15101305051) (lf 15101305051)) (node (lf 3277119) (lf 137999850127398) (lf 3277119) (lf 3277119))) (node (node (lf 50029859676187) (lf 136347495383080) (lf 50029859676187) (lf 50029859676187)) (node (lf 55530505183301) (lf 9150485880549023481910) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584145481) (lf 9372063005305799114848) (lf 7584145481) (lf 7584145481)) (node (lf 3187075) (lf 738665108095631368) (lf 3187075) (lf 3187075))) (node (node (lf 15235080355) (lf 94561892728876) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 1080980466318344250) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 134699570298892) (lf 2023635) (lf 2023635)) (node (lf 918834388870463542) (lf 909804095912099852) (lf 918834388870463542) (lf 918834388870463542)))) (node (node (node (lf 1138699) (lf 981870486713958428) (lf 7231916403891613597738) (lf 1138699)) (node (lf 35737416622121) (lf 1080963973643681844) (lf 35737416622121) (lf 35737416622121)) (node (lf 16577667287) (lf 1080969471202246720) (lf 16577667287) (lf 16577667287)) (node (lf 3211535) (lf 134701314785312) (lf 3211535) (lf 3211535))) (node (node (lf 10403111059) (lf 94561892663336) (lf 10403111059) (lf 10403111059)) (node (lf 434221) (lf 119853881704500) (lf 434221) (lf 434221)) (node (lf 69825364451359) (lf 8486484175180238897236) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260753) (lf 134702523875376) (lf 3260753) (lf 3260753))) (node (node (lf 981870491076804746) (lf 1026930672914726952) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907571875973) (lf 8412697182392592056374) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098570) (lf 1103464381204840456) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 981870490002604060) (lf 882780299124572168) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 125355869642884) (lf 8043600165833586163756) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793800333) (lf 1117012562409111610) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147447) (lf 1130496974890811412) (lf 8121147447) (lf 8121147447)) (node (lf 123154631229498) (lf 909808493958610964) (lf 123154631229498) (lf 123154631229498))))) (node (node (node (node (lf 1138821) (lf 1008918476045942860) (lf 6494019610548032061466) (lf 1138821)) (node (lf 2751782949) (lf 9371810775139363586092) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192781) (lf 1144046255204073530) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905708437688) (lf 1103472078725873686) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6346382602072256233604) (lf 1035913683047759900) (lf 130854232637520) (lf 6346382602072256233604)) (node (lf 3691405347) (lf 981890277923356724) (lf 3691405347) (lf 3691405347)) (node (lf 14564384981) (lf 9371909869724328706120) (lf 14564384981) (lf 14564384981)) (node (lf 3211553) (lf 1130494776941264932) (lf 3211553) (lf 3211553))) (node (node (lf 10256777044239291965446) (lf 119852807651368) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 139650863194294) (lf 139646433312820) (lf 139650863194294) (lf 139650863194294)) (node (lf 7181492323) (lf 8855446079352376918102) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 138004682702958) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 1026938369496236072) (lf 2214846487) (lf 2214846487)) (node (lf 126457663258818) (lf 981890277923356730) (lf 126457663258818) (lf 126457663258818)) (node (lf 140203907735759) (lf 1130514566271811592) (lf 140203907735759) (lf 140203907735759)) (node (lf 139646432772107) (lf 6051207673089068548108) (lf 139646432772107) (lf 139646432772107)))) (node (node (node (lf 1409392645) (lf 85765396955164) (lf 747687703466000420) (lf 1409392645)) (node (lf 11544125578) (lf 8043744281021662281772) (lf 11544125578) (lf 11544125578)) (node (lf 14430134467) (lf 7896161332227578953792) (lf 14430134467) (lf 14430134467)) (node (lf 1148555360443678910) (lf 1103500666028621846) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1302667) (lf 9150485866255372320796) (lf 1302667) (lf 1302667)) (node (lf 135802102669479) (lf 1080973869248479284) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 8855473093253559795784) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 1130496976098770982) (lf 3309867) (lf 3309867))) (node (node (lf 14564139159) (lf 1144014369366392872) (lf 14564139159) (lf 14564139159)) (node (lf 5033730115) (lf 7527136373262611120182) (lf 5033730115) (lf 5033730115)) (node (lf 7449927719) (lf 8855473103149164445786) (lf 7449927719) (lf 7449927719)) (node (lf 3359091) (lf 1130534361910591562) (lf 3359091) (lf 3359091))) (node (node (lf 87046201075363972919820304) (lf 1117018059967332392) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490495625) (lf 1080973869248479290) (lf 13490495625) (lf 13490495625)) (node (lf 1974448) (lf 1103472078054785036) (lf 1974448) (lf 1974448)) (node (lf 116557561364532) (lf 828753600296828940) (lf 116557561364532) (lf 116557561364532)))) (node (node (node (lf 188423) (lf 7895981168451274506268) (lf 828755801064947750) (lf 188423)) (node (lf 96768634421388) (lf 9371972904725949218860) (lf 96768634421388) (lf 96768634421388)) (node (lf 9003002018649834406084) (lf 8855419045659984740416) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 1103486372645683226) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 8486529180390187106332) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 1144030862041055284) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 8855473095452583051340) (lf 15101305045) (lf 15101305045)) (node (lf 3195205) (lf 134702523826218) (lf 3195205) (lf 3195205))) (node (node (lf 50031738707987) (lf 963875879145439272) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926681079912863791333380) (lf 8855355989767643299894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912811049) (lf 9150666049822886068324) (lf 6912811049) (lf 6912811049)) (node (lf 3383707) (lf 828752500516749320) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 963864884029063212) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 1008923970718318650) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 137998105296908) (lf 2056371) (lf 2056371)) (node (lf 1116992772475125814) (lf 5682272796012252938260) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 614411) (lf 85769020932124) (lf 101166478917674) (lf 614411)) (node (lf 62126769446957) (lf 109955995090996) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108004270019068054) (lf 9372062987713613070400) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326223) (lf 138000520839200) (lf 3326223) (lf 3326223))) (node (node (lf 14161240211) (lf 963864884028997672) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 1026943867054456884) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424395685918) (lf 8855446078252865290324) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391829) (lf 1130514568956166192) (lf 3391829) (lf 3391829))) (node (node (lf 18143888236557) (lf 1117002666804314152) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172896167502018) (lf 9371927874227233570870) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574827) (lf 134699301470216) (lf 69826572574827) (lf 69826572574827)) (node (lf 94560953106443) (lf 5534689831825006821388) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 56628003282983) (lf 900814488306401324) (lf 56628003282983) (lf 56628003282983)) (node (lf 990904631520952460) (lf 1080987063388209210) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798679) (lf 138001058529300) (lf 7986798679) (lf 7986798679)) (node (lf 9329000506) (lf 6272631657866327261206) (lf 9329000506) (lf 9329000506)))))) (node (node (node (node (node (lf 155653) (lf 981890281211904064) (lf 101165136740374) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1026915279751823404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449747535) (lf 1080989262411497530) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 1130514567077117972) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 7084369465202851627036) (lf 101166881685552) (lf 1155085)) (node (lf 91882494649641645491159056) (lf 123151745237044) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287348809) (lf 9150503904843137646664) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 134703328296992) (lf 3227927) (lf 3227927))) (node (node (lf 10537312403) (lf 94565113888808) (lf 10537312403) (lf 10537312403)) (node (lf 69823216705583) (lf 1144037459110920244) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332689952801) (lf 9150621005030519259220) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424599) (lf 138000521216048) (lf 3424599) (lf 3424599))) (node (node (lf 2214830093) (lf 1026932871938015272) (lf 2214830093) (lf 2214830093)) (node (lf 8412670172896167501956) (lf 9371972910223507357750) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826572574799) (lf 1130494775062216712) (lf 69826572574799) (lf 69826572574799)) (node (lf 109960491499560) (lf 6272559594774731063308) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 1335435) (lf 1144034161448697946) (lf 855774093314916384) (lf 1335435)) (node (lf 3288670245) (lf 8855337969871575646252) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461298454544) (lf 8265042170506912530496) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056411) (lf 1130496975025029142) (lf 2056411) (lf 2056411))) (node (node (lf 253969) (lf 7379562406379015110684) (lf 972885277557784644) (lf 253969)) (node (lf 1387137825643986964) (lf 1080969471201902644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885015) (lf 9371927884122838220872) (lf 16711885015) (lf 16711885015)) (node (lf 3309861) (lf 138001058660388) (lf 3309861) (lf 3309861))) (node (node (lf 14429708439) (lf 131948911951912) (lf 14429708439) (lf 14429708439)) (node (lf 4362592305) (lf 900819985864540214) (lf 4362592305) (lf 4362592305)) (node (lf 15504007331) (lf 9371972927815693402198) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 138001460740158) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 1026940568519524392) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 1080969471201902650) (lf 48933703852101) (lf 48933703852101)) (node (lf 1144046262788341966) (lf 134699301978120) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 981879286095626284) (lf 7010456379322219577356) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 9463472261) (lf 918820090991149084) (lf 7969759141945038684196) (lf 9463472261)) (node (lf 26941055131661) (lf 981879283881033772) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 134700509429786) (lf 3195139) (lf 3195139))) (node (node (lf 1140957193) (lf 8412670146501176623132) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 1008918473160097844) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510733373595) (lf 1144024264971468872) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309873) (lf 1130507971215212582) (lf 3309873) (lf 3309873))) (node (node (lf 101165137297544) (lf 117653516009512) (lf 101165137297544) (lf 101165137297544)) (node (lf 1663171) (lf 8486367065097252634678) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 8486529217773582450784) (lf 16577781927) (lf 16577781927)) (node (lf 3252619) (lf 134704670687320) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 1144040757645852712) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 1080976068271767610) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 1103478675124649996) (lf 2023669) (lf 2023669)) (node (lf 126450682724363) (lf 7969786150348663422988) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 79791760605864921497911300) (lf 9371720694350722990108) (lf 101166210482214) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 864791188308672564) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 9150593972437638709312) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 137999044706330) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 8855473069064303984668) (lf 1812111379) (lf 1812111379)) (node (lf 532539) (lf 117654858416180) (lf 532539) (lf 532539)) (node (lf 14832738461) (lf 8412679184486756958292) (lf 14832738461) (lf 14832738461)) (node (lf 3260747) (lf 1130514568553513002) (lf 3260747) (lf 3260747))) (node (node (lf 87421711769747) (lf 105560230330408) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907840311491) (lf 9371900852629469298742) (lf 125907840311491) (lf 125907840311491)) (node (lf 8120999977) (lf 1117024657037197418) (lf 8120999977) (lf 8120999977)) (node (lf 85771235426332) (lf 747672310303211528) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 88253503491431971867082756) (lf 94565113954348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 1117010363385823290) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 134700106776596) (lf 2040053) (lf 2040053)) (node (lf 112159514787898) (lf 8781343814799604269076) (lf 112159514787898) (lf 112159514787898))))) (node (node (node (node (lf 548871) (lf 963880277192015879) (lf 855768595756744730) (lf 548871)) (node (lf 12215181474) (lf 1116987273641410604) (lf 12215181474) (lf 12215181474)) (node (lf 1695947) (lf 1080990361923141690) (lf 1695947) (lf 1695947)) (node (lf 17114783927) (lf 134700107284500) (lf 17114783927) (lf 17114783927))) (node (node (lf 81000834017446539126980612) (lf 900805692213379100) (lf 972881985465417790) (lf 81000834017446539126980612)) (node (lf 132504104607889) (lf 131948912001076) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769429) (lf 8412670170690432434248) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 16844980256) (lf 3162395) (lf 3162395))) (node (node (lf 14295408773) (lf 100059182432296) (lf 14295408773) (lf 14295408773)) (node (lf 96114251527134608588390430) (lf 1144039658134208564) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101296856) (lf 8265123247394833252438) (lf 15101296856) (lf 15101296856)) (node (lf 3359067) (lf 134703329247300) (lf 3359067) (lf 3359067))) (node (node (lf 86321998758028) (lf 1008922871206674472) (lf 86321998758028) (lf 86321998758028)) (node (lf 15503843529) (lf 1144014369366818870) (lf 15503843529) (lf 15503843529)) (node (lf 69826438324303) (lf 1130500272620437512) (lf 69826438324303) (lf 69826438324303)) (node (lf 125353654517800) (lf 7231790286609372577804) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 1597603) (lf 1117019160754192486) (lf 104465953177632) (lf 1597603)) (node (lf 58827026571307) (lf 8855355984270085161004) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107603027) (lf 8855337980866691924032) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 1103486372377247766) (lf 2089087) (lf 2089087))) (node (node (lf 385035) (lf 8486367050803601473564) (lf 118753564754000) (lf 385035)) (node (lf 105015777091763) (lf 954873077803057204) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564368585) (lf 9371954905720602493000) (lf 14564368585) (lf 14564368585)) (node (lf 3260711) (lf 1130514568150859812) (lf 3260711) (lf 3260711))) (node (node (lf 118209782210711) (lf 864791188308672552) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691389105) (lf 981884780365168694) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 9372062999808240975958) (lf 125909316706469) (lf 125909316706469)) (node (lf 3441003) (lf 1103500669115629636) (lf 3441003) (lf 3441003))) (node (node (lf 10671579287) (lf 1144034160575987752) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 954873077803057210) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584210993) (lf 1130484879725854732) (lf 7584210993) (lf 7584210993)) (node (lf 3892740107) (lf 855760899175350284) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 10000375941) (lf 1035913683047612444) (lf 7969786163542802956324) (lf 10000375941)) (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 8412679173491640680512) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3285391) (lf 1103473178505953306) (lf 3285391) (lf 3285391))) (node (node (lf 2214731785) (lf 8265123215508996046876) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 963886874261880884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020867820175514) (lf 8486457149184428113996) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3408183) (lf 137999850012710) (lf 3408183) (lf 3408183))) (node (node (lf 118759605059720) (lf 126450682773544) (lf 118759605059720) (lf 118759605059720)) (node (lf 15235375299) (lf 8265042165009354391606) (lf 15235375299) (lf 15235375299)) (node (lf 6913040457) (lf 9371981940512506298464) (lf 6913040457) (lf 6913040457)) (node (lf 3449251) (lf 138004682096734) (lf 3449251) (lf 3449251))) (node (node (lf 15235063971) (lf 1144046255204073512) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 1008922871206674490) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 1130507969470382092) (lf 2007219) (lf 2007219)) (node (lf 136348770959412) (lf 101164465651724) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 13490004101) (lf 900805692213329948) (lf 972868785286086694) (lf 13490004101)) (node (lf 7449468967) (lf 1026920777309929524) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856315822102) (lf 1035933474525855808) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3260685) (lf 1130534358689366042) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 9150666010240467468316) (lf 10403094675) (lf 10403094675)) (node (lf 532533) (lf 1008926169741606964) (lf 532533) (lf 532533)) (node (lf 69825498701911) (lf 9371909876321398472788) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178833) (lf 138000118562858) (lf 3178833) (lf 3178833))) (node (node (lf 711654513434574986) (lf 954873077803057192) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 112713432342661) (lf 9150548930943806783542) (lf 112713432342661) (lf 112713432342661)) (node (lf 7583899689) (lf 1130480481410842632) (lf 7583899689) (lf 7583899689)) (node (lf 85765799510027) (lf 882806691161735176) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 94569074278532) (lf 819749694074175532) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920055308) (lf 1035947767908483130) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523817079) (lf 1103473178103300116) (lf 8523817079) (lf 8523817079)) (node (lf 117657073008698) (lf 1071938082556870676) (lf 117657073008698) (lf 117657073008698))))) (node (node (node (node (lf 548883) (lf 1080973871060746312) (lf 6272631660065350516762) (lf 548883)) (node (lf 126456052375714) (lf 8412580083304722071596) (lf 126456052375714) (lf 126456052375714)) (node (lf 62127843434569) (lf 136347495776314) (lf 62127843434569) (lf 62127843434569)) (node (lf 2039929) (lf 1130488178931875862) (lf 2039929) (lf 2039929))) (node (node (lf 112711552868493) (lf 981870486714007580) (lf 111063023091786) (lf 112711552868493)) (node (lf 131954281685136) (lf 918839882200645684) (lf 131954281685136) (lf 131954281685136)) (node (lf 12691900407449987498056) (lf 8043744296414825070664) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293467) (lf 16845094944) (lf 3293467) (lf 3293467))) (node (node (lf 10256632915856606773254) (lf 112155286732840) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117023) (lf 1144040757645852724) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101296856) (lf 8412724221582542372950) (lf 15101296856) (lf 15101296856)) (node (lf 3490139) (lf 16845832272) (lf 3490139) (lf 3490139))) (node (node (lf 120956816359564) (lf 1144030862041055272) (lf 120956816359564) (lf 120956816359564)) (node (lf 15503909059) (lf 918839882200645690) (lf 15503909059) (lf 15503909059)) (node (lf 110621361578709332299202606) (lf 1130507969201946632) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 131948911853579) (lf 666609716973174796) (lf 131948911853579) (lf 131948911853579)))) (node (node (node (lf 1409359877) (lf 1144046256076603504) (lf 104459913379872) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8265096202707324796972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 8412634137495366893632) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 1130514567211335702) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1187979) (lf 8265042150715703230492) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 1026930672914726964) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 9150611991234194735176) (lf 16711950553) (lf 16711950553)) (node (lf 3195179) (lf 134701181026340) (lf 3195179) (lf 3195179))) (node (node (lf 14563860629) (lf 981884780365135912) (lf 14563860629) (lf 14563860629)) (node (lf 12953567408) (lf 100062672142390) (lf 12953567408) (lf 12953567408)) (node (lf 134155788124324) (lf 9371954915616207143002) (lf 134155788124324) (lf 134155788124324)) (node (lf 3342703) (lf 138002265931850) (lf 3342703) (lf 3342703))) (node (node (lf 53330676293661) (lf 1035953265466703912) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416009) (lf 1026930672914726970) (lf 5436416009) (lf 5436416009)) (node (lf 1974510) (lf 1130488178260787212) (lf 1974510) (lf 1974510)) (node (lf 109955995041803) (lf 7010501415318493364236) (lf 109955995041803) (lf 109955995041803)))) (node (node (node (lf 13221666949) (lf 774704901707366428) (lf 101166076379172) (lf 13221666949)) (node (lf 96768634470564) (lf 9371954890327439704108) (lf 96768634470564) (lf 96768634470564)) (node (lf 121510599237829) (lf 8412697187890150195264) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 1130500273828397082) (lf 3514795) (lf 3514795))) (node (node (lf 5436088337) (lf 9371927859933582409756) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184567) (lf 116555346772020) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 9150593979034708475980) (lf 14832853205) (lf 14832853205)) (node (lf 3309887) (lf 1130534359494672422) (lf 3309887) (lf 3309887))) (node (node (lf 50029725442067) (lf 139646432919592) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042054213) (lf 8043699250522946633782) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584145449) (lf 8855473108646722584676) (lf 7584145449) (lf 7584145449)) (node (lf 3219847) (lf 747672307484590088) (lf 3219847) (lf 3219847))) (node (node (lf 12013887651) (lf 864785690750517292) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1117009263874179130) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 137998105182220) (lf 2023603) (lf 2023603)) (node (lf 981884783653765174) (lf 8781559983183671934988) (lf 981884783653765174) (lf 981884783653765174)))) (node (node (node (lf 106507) (lf 1008892084880834588) (lf 792726998274670634) (lf 106507)) (node (lf 62126769446959) (lf 1116992771199516724) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564384919) (lf 1116998268758081600) (lf 14564384919) (lf 14564384919)) (node (lf 3244303) (lf 137999849668640) (lf 3244303) (lf 3244303))) (node (node (lf 12013723795) (lf 864785690750451752) (lf 12013723795) (lf 12013723795)) (node (lf 434205) (lf 1080983764853276724) (lf 434205) (lf 434205)) (node (lf 105785658228184424664186958) (lf 8855419056655101018196) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3293521) (lf 138001058758704) (lf 3293521) (lf 3293521))) (node (node (lf 981871590588432522) (lf 1035937872303685672) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377247941) (lf 8486484158687564480566) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630361895557480490) (lf 1130485978969063432) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85771235967004) (lf 7969876220142187741192) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 1368103) (lf 8412535047308448284716) (lf 1368103) (lf 1368103)) (node (lf 120960038027460) (lf 1144034160575987770) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523800679) (lf 1103478675661520916) (lf 8523800679) (lf 8523800679)) (node (lf 126450682773515) (lf 693636808134836246) (lf 126450682773515) (lf 126450682773515))))) (node (node (node (node (lf 1204357) (lf 1080976070084001868) (lf 101165405175834) (lf 1204357)) (node (lf 26940786663433) (lf 7822320301741961707564) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192777) (lf 1144050653250650170) (lf 62128917192777) (lf 62128917192777)) (node (lf 1121531563521802424) (lf 1130493676490096662) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7526974222789667537028) (lf 85769020981276) (lf 130854232637534) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 1008911876090232884) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509769) (lf 8265123239698251857992) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244321) (lf 1130496975964553252) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546408279781031942) (lf 123151745187880) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 139650863194270) (lf 1117024657037197364) (lf 139650863194270) (lf 139650863194270)) (node (lf 15504023779) (lf 9150593984532266614870) (lf 15504023779) (lf 15504023779)) (node (lf 3342687) (lf 1130511271360757822) (lf 3342687) (lf 3342687))) (node (node (lf 4228128799) (lf 1035945568885194792) (lf 4228128799) (lf 4228128799)) (node (lf 126458200129730) (lf 1008911876090232890) (lf 126458200129730) (lf 126458200129730)) (node (lf 140203773452495) (lf 134699301863432) (lf 140203773452495) (lf 140203773452495)) (node (lf 139647305891880) (lf 6272568601973985820684) (lf 139647305891880) (lf 139647305891880)))) (node (node (node (lf 2483134469) (lf 819740897712603164) (lf 747687704405524516) (lf 2483134469)) (node (lf 94569476931722) (lf 8265105209906579554348) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 8265096213702441074752) (lf 14430134419) (lf 14430134419)) (node (lf 140204511772862) (lf 1130522263792844822) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1695883) (lf 7822338307344378200092) (lf 1695883) (lf 1695883)) (node (lf 135802102669463) (lf 1117002666804314164) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 9150620998433449492552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 1103478676869480486) (lf 3178801) (lf 3178801))) (node (node (lf 12416360585) (lf 105557411708968) (lf 12416360585) (lf 12416360585)) (node (lf 1614019) (lf 7822284278442500816950) (lf 1614019) (lf 1614019)) (node (lf 16040911075) (lf 9371981937213971415130) (lf 16040911075) (lf 16040911075)) (node (lf 3391859) (lf 134704670638160) (lf 3391859) (lf 3391859))) (node (node (lf 10625756967207516225552) (lf 1144039658134208552) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564270217) (lf 1117002666804314170) (lf 14564270217) (lf 14564270217)) (node (lf 974947) (lf 1130493675819008012) (lf 974947) (lf 974947)) (node (lf 117653515960331) (lf 828755799320117260) (lf 117653515960331) (lf 117653515960331)))) (node (node (node (lf 319495) (lf 8043555121041219354652) (lf 828759099599880230) (lf 319495)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406036) (lf 9371927879724791709760) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 1130507970409906202) (lf 3211529) (lf 3211529))) (node (node (lf 11879456905) (lf 8855464061865049227292) (lf 11879456905) (lf 11879456905)) (node (lf 4228341803) (lf 981902372551442484) (lf 4228341803) (lf 4228341803)) (node (lf 15101305037) (lf 9371981929517390020684) (lf 15101305037) (lf 15101305037)) (node (lf 3227973) (lf 138001058709546) (lf 3227973) (lf 3227973))) (node (node (lf 85231410240267290920763402) (lf 981890277923356712) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681115941660810297348) (lf 9371864823832450269238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121098341) (lf 1117019159479009382) (lf 8121098341) (lf 8121098341)) (node (lf 3408255) (lf 738665111048454152) (lf 3408255) (lf 3408255))) (node (node (lf 29140078370853) (lf 981879282806980652) (lf 29140078370853) (lf 29140078370853)) (node (lf 981896882577490058) (lf 1026938369496236090) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 1130534357749841932) (lf 1859795) (lf 1859795)) (node (lf 105557411708939) (lf 6125012668180596998164) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 1155211) (lf 1080949679992504348) (lf 1071957877793341482) (lf 1155211)) (node (lf 62126769446953) (lf 112155286782004) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 8043699260418551283784) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 16443179040) (lf 3195157) (lf 3195157))) (node (node (lf 7748434236364146507923) (lf 981879282806915112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 1035951066443415604) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658223678075989245982) (lf 9150593983432754987092) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424597) (lf 134701986218032) (lf 3424597) (lf 3424597))) (node (node (lf 2214830107) (lf 1144024264971190312) (lf 2214830107) (lf 2214830107)) (node (lf 7822338331541218279556) (lf 8486511180285328752694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856929871) (lf 137997836353544) (lf 62129856929871) (lf 62129856929871)) (node (lf 94567328481320) (lf 5682263784414951669772) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 56628540153895) (lf 954857684640153644) (lf 56628540153895) (lf 56628540153895)) (node (lf 120960037978252) (lf 1117015860944044090) (lf 120960037978252) (lf 120960037978252)) (node (lf 7986798647) (lf 1103486372243030036) (lf 7986798647) (lf 7986798647)) (node (lf 131950724382778) (lf 6493992586751244533782) (lf 131950724382778) (lf 131950724382778)))))) (node (node (node (node (node (lf 286725) (lf 1008911876090232843) (lf 855766398881218582) (lf 286725)) (node (lf 88859811120685952419553286) (lf 1035922479140782124) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1117018059967332410) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 134700107169812) (lf 16712130743) (lf 16712130743))) (node (node (lf 42334217805837) (lf 8412535038512355262492) (lf 1071957878195994672) (lf 42334217805837)) (node (lf 106114751766673) (lf 125351036928052) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 9371864833728054919240) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 134703730999328) (lf 3277079) (lf 3277079))) (node (node (lf 14295408787) (lf 1080958476085461032) (lf 14295408787) (lf 14295408787)) (node (lf 69823216672815) (lf 1035953265466703924) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 9371981933915436531796) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178841) (lf 1103512762401538096) (lf 3178841) (lf 3178841))) (node (node (lf 1946329101) (lf 1035940071326973992) (lf 1946329101) (lf 1946329101)) (node (lf 13893181635) (lf 1035927976967716918) (lf 13893181635) (lf 13893181635)) (node (lf 69826572574767) (lf 1103475376321282056) (lf 69826572574767) (lf 69826572574767)) (node (lf 117657073008680) (lf 6493920523659648335884) (lf 117657073008680) (lf 117657073008680)))) (node (node (node (lf 1597579) (lf 1117015860944044043) (lf 101166210138144) (lf 1597579)) (node (lf 2751766537) (lf 9150485875051465343020) (lf 2751766537) (lf 2751766537)) (node (lf 101553901350691461164236816) (lf 8412616123096857378880) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056413) (lf 1130500273559961622) (lf 2056413) (lf 2056413))) (node (node (lf 385041) (lf 7822284264148849655836) (lf 111056983294026) (lf 385041)) (node (lf 1499191) (lf 1116998268757737524) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 8412724213885960978504) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162407) (lf 1130507971080994852) (lf 3162407) (lf 3162407))) (node (node (lf 14429905047) (lf 136347495333928) (lf 14429905047) (lf 14429905047)) (node (lf 4362592289) (lf 918834384642457654) (lf 4362592289) (lf 4362592289)) (node (lf 1876069) (lf 9371981935014948159574) (lf 1876069) (lf 1876069)) (node (lf 3506533) (lf 1130534361105285182) (lf 3506533) (lf 3506533))) (node (node (lf 4228112407) (lf 1035947767908483112) (lf 4228112407) (lf 4228112407)) (node (lf 5436416069) (lf 1116998268757737530) (lf 5436416069) (lf 5436416069)) (node (lf 139654017630414) (lf 137997836861448) (lf 139654017630414) (lf 139654017630414)) (node (lf 1080958477897957420) (lf 7231817308207136849932) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 10000343173) (lf 981870486713860124) (lf 828759099465662500) (lf 10000343173)) (node (lf 24741897609229) (lf 8855419034664868462636) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 9371900858127027437632) (lf 48933972254741) (lf 48933972254741)) (node (lf 3219847) (lf 137999044313114) (lf 3219847) (lf 3219847))) (node (node (lf 2214731789) (lf 9150539909450900865052) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 1026932871938015284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 9150666034429723279432) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326257) (lf 1103489671985922086) (lf 3326257) (lf 3326257))) (node (node (lf 118757323341960) (lf 119852807700520) (lf 118757323341960) (lf 118757323341960)) (node (lf 1728707) (lf 864791191127326774) (lf 1728707) (lf 1728707)) (node (lf 1108016365720846502) (lf 9150612004428334268512) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375481) (lf 138003205570648) (lf 3375481) (lf 3375481))) (node (node (lf 11208532131) (lf 131948912394280) (lf 11208532131) (lf 11208532131)) (node (lf 58829040083011) (lf 1117004865827602490) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056437) (lf 1130500272888872972) (lf 2056437) (lf 2056437)) (node (lf 9329000500) (lf 855785093665898508) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 9740205152082650513412) (lf 819740897712701468) (lf 972878685722574886) (lf 9740205152082650513412)) (node (lf 4228243499) (lf 900819985864507444) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 9371954901322555981888) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 1103500666297057306) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 9150620974244193681436) (lf 1812127763) (lf 1812127763)) (node (lf 483381) (lf 1080981565829988404) (lf 483381) (lf 483381)) (node (lf 8265136760400524181660) (lf 8486466160781729382484) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375437) (lf 138000118448170) (lf 3375437) (lf 3375437))) (node (node (lf 120407194837147) (lf 1080969471201902632) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377182403) (lf 8043744286519220420662) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778593321) (lf 1144050653250650218) (lf 6778593321) (lf 6778593321)) (node (lf 774704907143184412) (lf 747672311242735624) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 88255274378863047984037892) (lf 1080958476085526572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 1144031961552699450) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 137998641659924) (lf 2007269) (lf 2007269)) (node (lf 116553870163979) (lf 765693303332274196) (lf 116553870163979) (lf 116553870163979))))) (node (node (node (node (lf 155659) (lf 1008916274136809479) (lf 882790193923620890) (lf 155659)) (node (lf 15436406946) (lf 1144008871808286764) (lf 15436406946) (lf 15436406946)) (node (lf 16040714443) (lf 1117019159478976570) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 137998642167828) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000834017453136398098442) (lf 918820090991296540) (lf 1071961177267748926) (lf 81000834017453136398098442)) (node (lf 105564995944592) (lf 136347495383092) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426865737) (lf 8486457146985404858440) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 134704670638112) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670533) (lf 3892740136) (lf 117108525670533) (lf 117108525670533)) (node (lf 96114251522628260181950494) (lf 126450951569460) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101296856) (lf 981902373625217110) (lf 15101296856) (lf 15101296856)) (node (lf 3391835) (lf 134703731900490) (lf 3391835) (lf 3391835))) (node (node (lf 120956816408724) (lf 1026937269984591912) (lf 120956816408724) (lf 120956816408724)) (node (lf 15503909065) (lf 9372026953419035902006) (lf 15503909065) (lf 15503909065)) (node (lf 110621361578709332567834702) (lf 134702523547656) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 126453166161960) (lf 7453151215494289850380) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 873787397950750852) (lf 131950724382826) (lf 12348686368) (lf 873787397950750852)) (node (lf 58827831877675) (lf 9150503889449974857772) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 9150485886046581620800) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 1130507970141470742) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385055) (lf 864776897476165660) (lf 385055) (lf 385055)) (node (lf 101717107957927) (lf 963880277192015924) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 8486529204579442917448) (lf 16711885013) (lf 16711885013)) (node (lf 3309863) (lf 134701180911652) (lf 3309863) (lf 3309863))) (node (node (lf 963870386419851410) (lf 900819985864507432) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115624272048) (lf 1008906378532044854) (lf 106115624272048) (lf 106115624272048)) (node (lf 134155788370116) (lf 8486511200076538052698) (lf 134155788370116) (lf 134155788370116)) (node (lf 3457387) (lf 138001863393348) (lf 3457387) (lf 3457387))) (node (node (lf 12819095707) (lf 1026943867054456872) (lf 12819095707) (lf 12819095707)) (node (lf 4899512329) (lf 963880277192015930) (lf 4899512329) (lf 4899512329)) (node (lf 62129856716849) (lf 1103464381473275916) (lf 62129856716849) (lf 62129856716849)) (node (lf 9328607284) (lf 882782497342226444) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 11074117765) (lf 1080949679992406044) (lf 855785095276511268) (lf 11074117765)) (node (lf 95119232770189) (lf 8486511174787770613804) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 8855401031261475225664) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 1130494776270176282) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 981870487788011548) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 1008922871206674484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 8265123241897275113548) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522871) (lf 1103500667102363686) (lf 3522871) (lf 3522871))) (node (node (lf 118759605043336) (lf 7114014760) (lf 118759605043336) (lf 118759605043336)) (node (lf 1613893) (lf 8412616117599299239990) (lf 1613893) (lf 1613893)) (node (lf 6913040425) (lf 9150666047623862812768) (lf 6913040425) (lf 6913040425)) (node (lf 3506553) (lf 5460866824533992112136) (lf 3506553) (lf 3506553))) (node (node (lf 11476983971) (lf 1144050653250650152) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1035944469373550650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 1103489670241091596) (lf 2056439) (lf 2056439)) (node (lf 100064886734902) (lf 972878683977744396) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 13490069641) (lf 954848888547082268) (lf 1071947978162028582) (lf 13490069641)) (node (lf 7449600047) (lf 1035927976698888244) (lf 7449600047) (lf 7449600047)) (node (lf 14564384979) (lf 8855473088855513284672) (lf 14564384979) (lf 14564384979)) (node (lf 3326221) (lf 134701180551200) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 94561490010152) (lf 12013707411) (lf 12013707411)) (node (lf 532525) (lf 1026940568519524404) (lf 532525) (lf 532525)) (node (lf 69825498701855) (lf 8265123246295321624660) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211601) (lf 1103512761998884906) (lf 3211601) (lf 3211601))) (node (node (lf 8043492070650799079562) (lf 981894675969933352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 9371909859828724056118) (lf 125908377215173) (lf 125908377215173)) (node (lf 8120770601) (lf 1103463281693196296) (lf 8120770601) (lf 8120770601)) (node (lf 85771235573788) (lf 101164197216264) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 125355869642914) (lf 7084369473998944649260) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 119853881704506) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 1130494775867523092) (lf 8121147495) (lf 8121147495)) (node (lf 119852807700491) (lf 828753600833699860) (lf 119852807700491) (lf 119852807700491))))) (node (node (node (node (lf 548899) (lf 1117002668079775816) (lf 6493992588950267789338) (lf 548899)) (node (lf 26940786663461) (lf 864785693569187884) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 139646433312826) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161176) (lf 134700240994326) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 95118293049477) (lf 1008892084880883740) (lf 118759604551760) (lf 95118293049477)) (node (lf 3691421747) (lf 954868679756480564) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987481672) (lf 8265105225299742343240) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326235) (lf 138004682096672) (lf 3326235) (lf 3326235))) (node (node (lf 10256777031044682629126) (lf 116553870114856) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200551833759) (lf 131948912394292) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 8486511197877514797142) (lf 6913040483) (lf 6913040483)) (node (lf 3162463) (lf 134704671424600) (lf 3162463) (lf 3162463))) (node (node (lf 1302559) (lf 981902372551442472) (lf 1302559) (lf 1302559)) (node (lf 15503909071) (lf 954868679756480570) (lf 15503909071) (lf 15503909071)) (node (lf 140203907735783) (lf 1103489669972656136) (lf 140203907735783) (lf 140203907735783)) (node (lf 131950724382760) (lf 8781316788803793485836) (lf 131950724382760) (lf 131950724382760)))) (node (node (node (lf 2483101701) (lf 1144050654123114616) (lf 6494001601647080685604) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 9150539918246993887276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 8486421113790339317824) (lf 14295916691) (lf 14295916691)) (node (lf 140204310388927) (lf 134700241387542) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302673) (lf 8486403079600620503068) (lf 1302673) (lf 1302673)) (node (lf 135802505339063) (lf 1035937872303685684) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885001) (lf 9371972920119112007752) (lf 16711885001) (lf 16711885001)) (node (lf 3244331) (lf 137999715909668) (lf 3244331) (lf 3244331))) (node (node (lf 12416376969) (lf 1008906378532012072) (lf 12416376969) (lf 12416376969)) (node (lf 12953518256) (lf 1116992771199549494) (lf 12953518256) (lf 12953518256)) (node (lf 1892455) (lf 8486529214475047567450) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 1130522267282505802) (lf 3457393) (lf 3457393))) (node (node (lf 10625612834976808796176) (lf 125351439925288) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973286921) (lf 1035937872303685690) (lf 5973286921) (lf 5973286921)) (node (lf 16175186096) (lf 134699569905676) (lf 16175186096) (lf 16175186096)) (node (lf 112159514787892) (lf 7969732107153134878732) (lf 112159514787892) (lf 112159514787892)))) (node (node (node (lf 13221798021) (lf 7084324429206577840156) (lf 7969849213937586257956) (lf 13221798021)) (node (lf 96768634470540) (lf 8486529189186280128556) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311307415701) (lf 8486484164185122619456) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 134702523695130) (lf 3547567) (lf 3547567))) (node (node (lf 5436219409) (lf 8412724189696705167388) (lf 5436219409) (lf 5436219409)) (node (lf 16711622839) (lf 1080980466318344244) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 8486529206778466173004) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 1103478677137915946) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 900825483422728232) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 8265060179407863906358) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121016393) (lf 9150621013826612281444) (lf 8121016393) (lf 8121016393)) (node (lf 3416479) (lf 6125057697579801018376) (lf 3416479) (lf 3416479))) (node (node (lf 15235113123) (lf 900814488306352172) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 1144030862041055290) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 1103500665357533196) (lf 2056419) (lf 2056419)) (node (lf 100064887128118) (lf 1071933684510752780) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 221195) (lf 1026906483658752028) (lf 7969786166841337839658) (lf 221195)) (node (lf 35737416605737) (lf 1144014369366392884) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134423) (lf 1144019866924957760) (lf 14430134423) (lf 14430134423)) (node (lf 3260687) (lf 134701583253536) (lf 3260687) (lf 3260687))) (node (node (lf 14161207443) (lf 900814488306286632) (lf 14161207443) (lf 14161207443)) (node (lf 368669) (lf 1117012562409111604) (lf 368669) (lf 368669)) (node (lf 105784551419033653416149022) (lf 8412724220483030745172) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342673) (lf 1130507971886301232) (lf 3342673) (lf 3342673))) (node (node (lf 1286173) (lf 109958276907048) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 981884781439172662) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 1103466580228128776) (lf 1957999) (lf 1957999)) (node (lf 1080949681804935196) (lf 972852292208951304) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 30239321546787) (lf 9371765739143089799212) (lf 30239321546787) (lf 30239321546787)) (node (lf 112713499443340) (lf 1035951066443415610) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523800663) (lf 1130500273425743892) (lf 8523800663) (lf 8523800663)) (node (lf 126453166161978) (lf 7010456384819777716246) (lf 126453166161978) (lf 126453166161978))))) (node (node (node (node (lf 1335429) (lf 963886874261880843) (lf 855768597904474138) (lf 1335429)) (node (lf 3288670247) (lf 8265042159511796252716) (lf 3288670247) (lf 3288670247)) (node (lf 101553310987325458780586000) (lf 7527172407557188288576) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1121531563521802424) (lf 1103473178237517846) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046280383705464964) (lf 1080949679992553500) (lf 972881979022901310) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1026926274868150324) (lf 12282388627) (lf 12282388627)) (node (lf 15101272279) (lf 8412697192288196706376) (lf 15101272279) (lf 15101272279)) (node (lf 3277089) (lf 1103478676735262756) (lf 3277089) (lf 3277089))) (node (node (lf 10671546515) (lf 125351036878888) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287656606) (lf 1144046255204073524) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15369789635) (lf 9371954913417183887446) (lf 15369789635) (lf 15369789635)) (node (lf 3375457) (lf 1130514569895690302) (lf 3375457) (lf 3375457))) (node (node (lf 6375612447) (lf 1117010363385823272) (lf 6375612447) (lf 6375612447)) (node (lf 126458200178888) (lf 1026926274868150330) (lf 126458200178888) (lf 126458200178888)) (node (lf 139654084813030) (lf 137997836746760) (lf 139654084813030) (lf 139654084813030)) (node (lf 94567328546860) (lf 6493929530858903093260) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 4630618117) (lf 85765799608348) (lf 828755800930730020) (lf 4630618117)) (node (lf 11476942986) (lf 8412679162496524402732) (lf 11476942986) (lf 11476942986)) (node (lf 14698569923) (lf 8486457142587358347328) (lf 14698569923) (lf 14698569923)) (node (lf 140204511707326) (lf 134700241502230) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1695903) (lf 8265060165114212745244) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 1144024264971190324) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275530) (lf 9371981927318366765128) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 1130500274633703462) (lf 3211569) (lf 3211569))) (node (node (lf 14563844233) (lf 109955995090984) (lf 14563844233) (lf 14563844233)) (node (lf 13624713411) (lf 7896071254737473241142) (lf 13624713411) (lf 13624713411)) (node (lf 15504007335) (lf 1080983764853407834) (lf 15504007335) (lf 15504007335)) (node (lf 3424627) (lf 16845094992) (lf 3424627) (lf 3424627))) (node (node (lf 1335331) (lf 126450951569448) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 1144024264971190330) (lf 119310502109321) (lf 119310502109321)) (node (lf 974931) (lf 1103473177566429196) (lf 974931) (lf 974931)) (node (lf 119852807651339) (lf 7453250294686092181516) (lf 119852807651339) (lf 119852807651339)))) (node (node (node (lf 1122313) (lf 8264916049926136627228) (lf 855785095410728998) (lf 1122313)) (node (lf 3288719399) (lf 1080958476085968940) (lf 3288719399) (lf 3288719399)) (node (lf 9002984002601856041108) (lf 8412724209487914467392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 1103489671180615706) (lf 3227913) (lf 3227913))) (node (node (lf 96766755176584) (lf 9150611967044938924060) (lf 96766755176584) (lf 96766755176584)) (node (lf 4228341787) (lf 1008923970718318644) (lf 4228341787) (lf 4228341787)) (node (lf 15101304989) (lf 9150666036628746534988) (lf 15101304989) (lf 15101304989)) (node (lf 3342661) (lf 1130507971483648042) (lf 3342661) (lf 3342661))) (node (node (lf 85232590831888008332066826) (lf 1008911876090232872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 112713432342723) (lf 8265096208204882935862) (lf 112713432342723) (lf 112713432342723)) (node (lf 7584129097) (lf 9150666050922397696102) (lf 7584129097) (lf 7584129097)) (node (lf 3441023) (lf 738665111987978248) (lf 3441023) (lf 3441023))) (node (node (lf 55528357437477) (lf 1008900880973856812) (lf 55528357437477) (lf 55528357437477)) (node (lf 981897982089117834) (lf 1035945568885194810) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 1103464382010146836) (lf 1859763) (lf 1859763)) (node (lf 105562444922938) (lf 6272586620770541846548) (lf 105562444922938) (lf 105562444922938)))) (node (node (node (lf 1269899) (lf 1116978477548339228) (lf 7969903260431649685546) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 116553870164020) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 8265060189303468556360) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 16845832224) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 1008900880973791272) (lf 1220629) (lf 1220629)) (node (lf 35738356211759) (lf 123152416636980) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 9371954912317672259668) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 138000521101360) (lf 3473749) (lf 3473749))) (node (node (lf 15944730714125) (lf 954875276826345512) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 8855446061760190873654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929839) (lf 1103472077786349576) (lf 62129856929839) (lf 62129856929839)) (node (lf 9328558120) (lf 666609712812425228) (lf 9328558120) (lf 9328558120))) (node (node (lf 56628540203047) (lf 963864884029112364) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 1144037459110920250) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 1130507970007253012) (lf 7986667575) (lf 7986667575)) (node (lf 136347495383051) (lf 828753600967917590) (lf 136347495383051) (lf 136347495383051)))))))
set_option maxRecDepth 524288 in
private def p35174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b5489c9141228a461e19182a7063544e6069821d1b523c6c8c3915e8d4f44e43535187827a3a5c0bc8e10a25b071c896820ca30b068408a518394be3d328c0c27f21d608028bdc7530d4d45d68a483dd04a2188c190831d05a60cda8a4d149017646028a4cddd1d2e031c03a862722f63bc48ba9181036206bc7a68e431cda06440bd80e700b6297c8a4862322be02cc1328ed5041a0a9c08a86810d06190c32386990d1e06e40af815d09d608c4475518187ba45e43119180a2eb0f748bc862322ea46068a9831ca2eb37741ee8e9700524564736817b22f63bc412c81c71daa099402e802d018e452403a8625017e06c41ef8f4d1c863cec52f80e7097a45d28bfc7550d1d45ee6ee83dd22f23a5c063914900ea09043128623049608fc75c8029005a00f48ac8e6d02f6022433386430d1a45ec18e80bf03620f7c7a68e431e7645f607384bd02bd45ee1ee915322f3095c12d91778102072411f517582be02cc8b9c68f0dcb1d54339400d82be1a3c34986470c9a19cc37280b3001a0f3a1eec3dd1e3545c634987310dc945be321916d8d3206e28afc0e700b6457a512c62314491dd6313807d00fe06443ba822f0edd45ae311831d01820c8c1ff9169836e02cc8b3d13d0d314596312916380fe05c287dd0fb02f601f46ee43dd8c460f74784832d22bb0c748adc0b7051d455e321865b00c10f768a88ef107ba090c75c82451bba013c03e825d0c4a3a5c8a4915b1b5245740bb809b016e28bc0b882a7056a0acc7368e431daa039c0e29156a2bb0164069914904ba01e48ae81b1035e3d347218e6d14be458607380b322bf19c433986750c86191c32586990d1e1a140dc815f09d2045a8aec25d00f2188c190831d05660c8c20a8ed4a2b7013c03e862701b207b404d8029027a063c8acc1af2265105610e80d3229201740db86990d3a1a7c321864b0c9a19c432f86c3016601a414284151e85455e02e821d022a08048aac6870e621ab28a7c11500c244ee34091398ea6196a3bcc69b0cfb1d5433e43dda2763c6c1968f0922721de41ee862303de3ae410b8ed505660c8289dd14f227344ec31287a50f4607cc8a88ef1016e06c40d78f4d1c8639b407391391481454e1968f1aa2a3020411d514f8c460c728a6c64f0d5d44ee312913a8ef3189447e8779227706bc7a68e6d0efb12f452047798c461de418e472b8eba1d5c39547799e360c8c48288f30efa08ec77882310ef21dec0f9832d1e1244ec7a1514b8d5e02cc3278678a28718948a141f3a2923a5a0f7c1ef003e07ca8a4c1970c4a06640cd8e6d1c86451e03f9142a28b0714100514381e605d28a0c27f227f02cc35e913d8ea619c289dc62501ae09fc35e86430ce202cc2008a40a27339b474b90fb14be01dc31284bd148a2804118815f0d1e191c33980b3225703547a150fb82ee05e40bd8e111bba2986026809a94bf18942038a41a1e23cea1eec3dd0c460c6c19081b1035e3d345208da911f63c6c1968f09043a088c76a8a498e6e3ae247dc6250c4617642e7890b11fa13c427588fb11fe291e24f847a94833c6c74b8e6d1e9a189c0a1813d1e96143c708818f0a0605e442f4a2f8c4628b605b83208e6f071c10643dd87ba173c2e382d70c35194e3298736944b0374483c33706391ea6025807087bb29042eb85c70a5e1ea44838a250b6a0f72512c5c70bae14bc1dc90fa87bb189451287a714be291c1b5836307ba28b2483c5690ade16d448347a98bae171c29785cf0f52289c484855b14ba44b42a347a98f5218945248a6106d60d8c5174a418b9e171c7a58a412256186451383b11e8544be19e912ea26f008489ac02d03d944ae31285d70b9e171c297861906d60d8c5308a490f5228be51783dd87ba0f2479d4a41a2562902899c625226301fc0ba4a41a25a3d2c2ec85d70b9e390c2a3847b1482119c7a64a419482156447d512f8bb2173c23d839ca25b0acc78d512b856a3c6a894c6230b4e02fc18e51278b2e18ea892c61305a6049c14e82ca8d9f17a41b484e108b5195e32b86cea24707440e985e28127139404951218bca12ac30c511f8896447638086170cab19543a746598cb21d6288dc127059944662f686348cb319643a38616a22f17ec23451158bda185a889d0e1005d44462fc86348d971d6c365510f8a121bec3ab8720a21b17a4218849b09c6042c22e510b885a112a884c4d70c55441e3029105894a440a39fc73f0b851bf63a686fc8e1b1d6c38651038bca1862381c75b0e05440619a90ff851a0302049c093032143f62f3852ea1f715a42b588f6a1f3120487bc42b089143d600e802b06f943ce1a290cea1e3020c206834507bd43be606855912a143b614090eb8d4e1d4c35e50e98c4618aa873c39b0c1e0e62872c7310d0d438e05e802ea1c3072c0e685e2a1bf10341cc50dd89ba0fe230fc6030c3d1c5e3a98716a1b713741fe46218962188286cc5e50c41435e2f286010c3943563118c16a1a7037403850d18ea61bb2867c083081a0f5a866c5cf08f62f82865c6270a2943266cd84bd1b4d431e2ec85cb218b139431550c389ba18aa860c3c9098542fe2a190b2a17b18cc85dc74721731d6c3ac4cfb81f605ba674cce919f6120c68d4ce9890e123467450b78be6185a85ac435086e00ba859c1cf042942c6274842f097d42be20c841d19a9) (ReplayFast.packedGroup 6 0x6fc89c51eb8e8a1aaa8f3c1151c49477610b821d1b01475634e91b18e8a197a3d1c62521e2366a039c05d043a4752005c3dd04c6191c31191e10f4601cc00581b11dea0ad4727831b1cea0c8c0cc8137026636146f7805902f245a2005c64700e61e8c710800b033639d2039c07300ee01e47278ebb035e46c23d1c0d31ce9002e00586471c42016c1ee91e104c602cc33886750c86192c34c86850f463aec73a91dd00b618943118115022e0a9c18d8323037a3b4c27484ed1a8243c42b88ec88f47020411f81c9044a3a6a005c6471c42016c1ee91e104c6002c75d8081047608fc12080291cea4564069819b1c9e01dc2d691d08017191c71091dd00b60f748f082630c4601e41158e7501a6066c05986710c861a648f382a7063628bc19187a300163704120824300fa3a6c027809b23d305dc0db51e780b601e40cd91e10c9947963259170a3c743c476451e1880a3b3208ec05b0166468c08e51dd81c2039c8ee51df81ae02ca8eed1591c9d476e31290f098db188c63691a70b0231da8ecd15101a639e28ebc19b0342391a8cac6b5232a0a025c5c623171a2e2c2c08b86a3ab00d403051d38eaa19a28e8d13f0501473e1539144a39b013c04d51bfa37e47028e5c7550d6946868d086aaa39301748da51c79d92366c8da80cf21d947160cc817b0166022c8e1c6710ea6199a8e0c07d008a026a605c623182215ec60551bf8c4e46f6098818ea377189c02280470325194605986510cf546e633a80b2a36f06fc11f51b5838a080a8d9c6230bb6173c1668337063546c689991af805208fa8a1c625081243c477d4ef580fe450a3d1c079048a032400546478f4645e48a883dd0c8e3bd476e51718d0a045277ac3dd0f46191c31180791dea0cdc18d831d054e0b0c0cb81af22e146b68788e62938f271c1178950a34b01840028114a337466c05951958eaa1afa77ac3dd0f463bd4323d17922a2189c312862305660c8410680bb017e065c0d7802d037e071c0c883df232a191c73d8e551b8e3a8476c8f051df605ec25e824710b9191e02d9149233e46943238243048a36f28d2c2631d1237447318f3901a605ec2059160a33f189c0c886251b863a747298e791dca3bb4124817b097a21728cac1b1017645448ca8e248f471e8c0e3912d07ba188c8cf8197036206bc19b831b054e46928d5d1a30165193632680b2a3531d1434251a78c4631e4639858918dd469603e918f229245c477a49658c4625944b4857b12cd45c61318e2b1cfe396402d80e701a604548b891a38d0a46863a286748c9b193433b519f8c46241a8cdc6790506193e32786c4a333466473581a91c2946660d081a51c81002e131862504fe450435e800b00b6190c71286b321e208d42b88e34a29301dc03c8e529bd7035c0678d9e8f47188c3d1919a948b1d4c34047a38f4601f48c7825507ba189c05b8197036206bc522807904d237ac8a4820d041e0acc8cc804500e2026c0c78105071200ba6f5cea11c3a392c7388eb701a6102c8b0807d02ee05e404d804d1bd545261ee807d231e1e8c522826900f206bc0d88197016e09548a48e7b1caa389c782840b232e3634022809b02ee458406a8efea33b15c425e89a8a2c3016c8b0519780b600dc066913d80c202cc89e865aa2930f7403e918f0f4629140d88197048644b48a480d301ae3a328a4c26900f2452435e86430ce245c67158f1900b6102c059514984d20a042d78f14a25b0acc1064a45841a0acc76e47a380fa463c12a83dd0c4e189400f8029005a45643d1919d016e02fc0cb809f01360f7c0c783e102ee29140d89148948b00a48ac81bf231e095403c8269232e016c8968a451caa3c1477d80e7081612f42b883d322e2057a349c7310d25291611182430c8e3c4409e8d9a8c8f09a403c8625081215c452282350d6a191c33980b301a6391c25e8e94a25b3a847258e711d6e3ab407380d322594676311919b863a0c841598336a3333bd41118d90a32f463c12a8623232a0c8415982c31c5546560149159005a189405f81b107be389c70e8e151c6a39041218571097a29128a4d1491c491e8e03e918f04aa0f743d182b3041646348ca91931db9465631189bf139216042db89c6a327188c11789550b1225328c6c623120a242c2c489028f4700a48ac802d003e01f48c782550c4a188c18d8a2f06420c8c04f809b017e065c0d883e102ee0f7c8c68e271c4a38647208e1d1c2a38d4131807901a6102c25e82430f4645028c6c25500b645248c6826900f23bec7568e891e72090c069840b228146362b8890505d2253a8a4ce791db2394c7768ee501a6098c03b80e7225b102c25e800c87bb0f748a4807d225a07cc8c6919184aa463e0e7823ea31b07cc8a98f1aa3170c8c0db51538c460cb4159831a83e744b475c8ed5043607cc8a95175854e0c8c8c051539daa45d4784912b07ba45241268ef104ca01e402e86231e9a297c05986750c961aac8a282a722a544ae8958e96a2a7454c18d51898d5a19363268687022945d68968eb91daa07048a4807d07ba09041388255047e00a48ac8e6d00ee460c89c80d31d2d44e612f805d0c4602cc8a086750646192c18d86ab054e0802896d14907ba0904311824f04a23bc4784807904ba45d40cb81b1035e3d347218e6d1d2e297c02d80d3016619d432586ab225a)) (q (ReplayFast.packedGroup 6 0x36c15382b3056a393c70a828f00ba07048f78241049a1a1c72991490e62099486ac6b90469433645782e511392fe631380ff031e2fe463ac87b18070b9c44e4bf99c8e189c07f80a11cb20b4c91085c70bb2300c22e8bf906523974159821f1c9d2fe65fc8aa2980703fc4828e4701a6028472c82d705a60a9c910813b028638548cc8d7900b647bc01a8223043a1a047258e4f0ea6013c15981c70cb61af472e81ed00c609841948241050615a463a4bf9820231025f0c07d01b609448e646518ca21bda5e8cef50c4602fc2d18e410c5e390a538c01d008a1bee0ca817281431bec53886fb0142188c181922c968f04f4199470f82660cca37dc6fb1cd618945f790d509d62fe431385108df73bd437d862517de43543138e4109d614445fc46fb966a43542fc862517de02845a3921f05f2176408982a90df60ccc16c8a8b182a300c8668be117a210b48c886170e921d5c387922f09812f8686a862517de189c2e385d908ba443423e8be10c2e10bc278874924621302866c7fb0c4a2fbc86a85d9113a05cc014820d1bde3b4c08084f117a22f8424d90cc980702845a3921f05f21bec3fd8b35066a2a2c15492210c4e171c2ec8e4f1bc6063c39b889d041a392c4828101003e078406d8bd1180602741ba84608df702845a3921f05f21bec60a8a4785b20cca37dcb3521aa17e437d9191148e2f428c8c47d0c4e123428a8bf88df703fc3128bef0c2e1d243ab86fb148e442c5e84a4782162a2c17a889c8cab195438040a1948e028491481130c4a2fbc86a85d9245e3c92050ca4715161fec91086230142482c3128bef21aa189c2e385d91bc6063c44e810117a21174254920717f1028647c8e592472395491d8e4b03ba085c05091911c9d48ee47c92391caa1cdc727821d027a35e291ac627016e48d414752398c460cb418d522f89e213ac5f090cd093e2fe2538c2e714e1291e3119239064248e491781af036239ac31285cf0bb2291a91cd22f0c4a173c2ec922902263c94523c2e715e613c42758ae5148e2bfa91bc07f0c4a05d40b8862700520074076923503d93466281846708f6143c68c523584a20652919c00b1d7d48c63ab870ea45f188c916c2e716351d2e3a6874aa45719e405952299cba3bd471752279dea3962912c7570df5488e24f850ea443253c1738922a42b08fc76f4b4786462d1c90a90d4a43f2d1c5d1521d80ba451410091b71ca5486e7278e5d0bb6173c70a82d105522d1c59a4b8d865a39625a3c623168e0bec1818c76968f188c5c682fd168d48662a392178822168a90ac3011669484e2fb84ed0c6948468ed8f1ea41f3c7c2048f26a41b01fc11d520b835e0c82904c1bf0479481e2758e6a9deb06b477a490780fe1894483520580fe189401980351b9a37fc483c0ed031205ca3acc75b0eb244623bdc9070ef547de72985711cc5241e13889070c8e028410f8ec2944b02dc5124907814209c431191f7120d480e8648d7889e705642798e6aa403188c8ffc5bb0b4547de05082710c4602fc0d885a70a8646ca8ecc25d04be3aea8c6c40723c544e62788e4094c3188c0d882b5064123ee1118e9a91f303b48ac477b91e60b9c47740a18ef6189c8cf9139035e06c4050818f02160504084850f14c223e448488fb11fe12347a34a61827a08941148d851b02071c0f640a18142214c1738854814302fc05b80bb014204f4504918d23b205ec6be8a611d2947666bc8a611cd546366b68ddb14c308a447d4a09816e02ec53040a18c4e1894482809b0142008402883df07e924164828a091b5a05e46da4a09830205ec6f149059bce391c0bf8db88ef7189c2e385d9141247644828143027a117489c80b7035e063c8e091f70ef603240698db8a273188c8c6477b843e45443bd88f9227223bc0808df2a3ef087c41c519f8c460b6416b831a920b4544482801d22b2452450491d90c46467a482d15114124764311890522b245248cfd18d1bd6087c0d89151227223ec776513984be017431181c522720ffc2d385a30a6e16a487691b4920b28246f591d904be07d402e91510c4a188c0148023005647fc05b80bf0b4e168c1ef85370b5247dc0d7809b229207b48ee919f0c4a23f448291d10796471a8fbc0230056189405f83df0052097c0fa805d02ca45240f691dd11fa24148e883cb23ed47fe0158023005228246f591d904be07d402e91510c4a188c18e832303da477447e89050ef645041ff83cb0b4e168c1ef85370b5247de8e38ee4a3b3188c0cb918d86420b4c18e4a09a3b246348fb81970c4a3bd450483dd22a247d42b890f123fb3a240cd8e34a3ef04dc8cc4a0994120b9c4f2518da31a087c482518da3b2065c1ee825f03ea01748a886250c4647d42b891f7233244cc014801d03da47748c651f787ba45448ec91f50ae2065c77a91f723f706948fcc1991d2947de31291aca3eb065c73c81990336394c77a8e24a31b4634485853723e715ec87891c6a3b3087c8ec51ef822a039c0718de2a3b347bc1ee825f00ba1894482877b0af6163487891d123b2034c2b88e888dcb02cc37286b4a3e31d4c35951ef8c46283c17389eaa327102420291db1e69192e31290f11dc9190e02e8263016619d432586ab0ce2190c35e8623038a46d48a291390a6e0a9c8c9831b13920c8c2c08284a3db020411d823f0482) (q (ReplayFast.packedGroup 6 0x85492b82a724f606bc0cb80bf01761894106802d07be3a2478f8ee500f2099c9404215a4ae0a9c93d8151243606bc0cb807b042a15c476f8e7904de1cdc74e9281844e465a10ac2a725024a1410a854314930a9c5244215817e188c10a85a7038e3ae2942c07b24ae49ec0d78197017e188c5e88f271d2e3bc41339196a503083410981c70a86089c75c527b83ea054490d8ef51c42495c71291db1c6a15c472191b7817e462e3118bd18a86169a49ac50508491f460cb80b70c5e165418685a9078f0c8c14a41f582a2486c0d78ef5032e02fc05d80590c4a176c2e7862303ea0b4493d89351c3238bc72080cd04d649fc3e89281231602cc6d886710ce619d401987530eaa1d1433386450d562f4410c8e1d24a638940e283c7041205cc29b81770b4e0224721822f0c5e2ce25e8c0bb228a08048db8e248fa33bd40d789351c5e09ac70c80cd24f6176c2e781f505a2054490d8059066a389c10e83290fa22f4249ac05f126a4a1494ac0cd1bd639ea942c93524f63bd40d785db0b9e07d416881512436065c05f8059250a087410c8ef71e0a39ec75091830e621a1c34f9287251649f2942d27b032e4a14135914ea52702ec8a28201251f46dc73c514f80b2469438d86af0402004c003914e926b49ec0cb80bb00b20884942826b251e24d48d2871b0d5e45141009291a36e3bb28d2c0590cc61a248d2528f84424a14135927b032e016406680c51b72241c9348de71cf2038c8c49144926b0884942826b24f6065c05f80590c4624d439886770d5a080410380110a6e02cc2d3928d8816297a49ac221250a49ec77a81af0bb6173c0fa82d10c4624d4943928d127546868d08206a51b49ec77a81af0bb6173c0fa82d1017e189c311862f09e213ac74b85a71d1a14441da8b69071e2d3249ac22124f63bd40d785db0b9e07d4168862512694a1693d8ef5035e176c2e781f505a2065c05d80590c4a188c9028e831e4a0334030865b0cbe19843a987450e621a0434e9287022a046c5bd80e109da4a12945c6250c462dec17e8b2ca51343c474452878d3e1a1c0cb80bb00b2189408a811b01c213a4942c17302ee06e2941ce7924a639c293ec197017601643128115036e038493e527ba506088493d51678a0a02cc8b381bca507054490d81af1dea01643118e191c5e03341359283066a48d410e832917a21f74181880a97a33bd470c81af1c5e0ca4720927f032e188c05991410ce209043a9920d0d7a3894142822f0b522f445d452839dea462c6d880331c8249fc0d78e2f04d63864066819700b24a0405986730eaa191433887530d32196c3338151243602dc05d862500c207dc1e3817302ee06dc044832304820a3a1e3cef51c3202fc05d86250056038407683df0032378471a83c70302022a8c5cef51c8249fc0d78e2f04d63864066819700b24a0405986710ea61a6432d89071bc200d403082191c3a462c5f0528180f201d471292691b6149fe312840721e238d293dc1af0176016431282a9240a3a0c06680610cb619743a987550ce219a493d80ad04be099477b8edf241a49a411f82411b9a00a4044927d82ee05ca93dc1af1d060334792819700b218948788f1f00f649e620380b2a4ef101c90852359dee0aa4713518b82ee3bd40cb8e1d1c32462c91a5275832e02dc12c8e7123160a3a8c1c265038a01e431186770d5a02cc10485370b16169c8c1520b8c46482a35dc71b0d753a8675091771db149ce15a9238a4df49bc73652538392494a938c3df1d5949be1718ef0a4db0f7c77d46dd8e8a1b72935c1c904ad49a603e824d0475499e173888ca4cb470c0595263809e093c930c1c903d9497e33980b2a2e70b8c059917302b94346059842521a219c292ec0cd1ce9496e07280e31c9e3bd471051ef8c4a47bc08a807f01c205ca92cc19722ca466292bc081231d49560bb817b17c2372a929c081049608f2928d1d5036d48660e3912c980b0b9c60248e18bae173c31192189157188c47088ab05fa2262927c059018a0224031924da36219aa925c0e7022949261718232a48f2afc1738bbe898310bc27484c0a48b188c921c1af063949062168448a47f01e4119523d85ca30aa91dc5990b6905c603f86270c4a0a3c05b80db02e248be89980ed03291bee03f86270c4a0074029804f0df5486e35980a100be486c8eb82d324434884545522d85d22a2a910c2e51545486e05086b300be475c169920785ce0bb45d151d79dea176c2e7814511f20b2a68cc059019a066c0db811517f346a434e46b397f2378c3598d191af11ace91086b30452395268cc13d1cb11ace5fc8de30d6604fc0988e691c8e385473586270b9e176468c46b38d6635e28e6c6f70dae19ba359c6b317f2378c0a08e588d6739a41db86b2a323392c86ac0db04a20a3a359c05917f2378c05082a72442089c1108e591c96393c02981c705720acc0f68e151cba0904128824b23ae391c6da8e5322920334019826700c6196c3a986810d660454009823497f339640508e4717f206748cc82b51cb92fe65fc8e550c4e03fc0c78e5901420b4c866890517c2392c06d807d054e464472e91cd057238548c7828f00b647bc729914904821a1c13381c30e6243528e6c0a11cb20b4c9108e4f2436086409b8d78a3232fe472a862701fe063c72c80a105a643344828be11c96) (ReplayFast.packedGroup 6 0x168c6ee4413832e03340db81bd0c4619a4153831b0df60cdc0fa8413043a395478281790a0637dc0a08f028827065c06681b7037a188c33482a706361bec19b81f500b239a403b80e722be045c36086c51b961d1438d8f050cbe19e412f80690166104c79f4e699cd6140c6e58e69022e038c0a08de2a40b1bec06681f5032e02ec02c821924b6196c32f87530e8a1a0434e86c1037a06dc8af8e5504be09fc12082430476394a8afc177032e039c0bc817b022e372c7828ddb1c1e097c13f82411411372e312862309d213b44d646fb8cd20a9c066819724723c6437d8ea524b6197c3a2869d037a141478a46fb83ea396403b80cd032e016492992551dba457c13280b3080e476c788466983ea065c90286691caa396419686fa8cd3065c90280cd00b201dc073924b1a321a04343817702f61d4c39886fb0cb619dc356925b0cd20cb46e5525b80b2086401b80609b97372c5f08ea4861f188c191830f054e0c6c8f15215817606fc0e29214a3c7044c0fa81b2861f0c8c06681f5032e016418786fb1c9e01dc92586810d0e1d4c39886670cb619dc5e880b323c63a6c01b929ea3c7033405b80bb00b2478c0308031006637045f0809b1d7e093c8ec51e383ea393c03b8323019a02dc1398ebf17c20a3c6e0824122e300cc8b84bd1a31a3b4a37dc0cd03ea065c90286fb1caa2f4472592531ca609946e3c221229d2f4606681f5032e02fc02c8623043207048a791a504da1c6c73686af23c51bee0cb92050df6033402c807724961a0434387530e62196c33b86ad17a2371c334803304320182902c0cd043a097c8a74bd180b2065c92586870e621ab434087530cb6033405f862317a208848a7806104da001c01b8def23c708148c8c5370b4d45c60bd80889bdf3bc49298eb897a301640cb924b0d0e1cc435c8077019a02fc05b81c504ca0a3c120918304691bee0cb80590df6492c34086870ea61cc432d86ad04422f42334c197017e188c75081c504ca02cc10491430a6e169c784430f864607d43138191061e1bec03b862703ea064402c81970df6492c34087530cb61a1c39886ad17a2086410e86850e8a1a4407381770cd2057c25e8f0521aa3ada5e8c0cd032e02fc02c8623229e018412f826504da001c01b8ea1040a49a429b85a71de11bee06681f5032e1bec8a7825f04ca39549348e528df707d410e821917a119a60fa819700b2189433487310d0e492c8d64669819a198433486fa97a3464472a46698d5a189c0fa81910c4a43c401b80071d5a2f4410e866897a303340cb80bf00b2188c8a7820504d609b429b8f1f0b4e07ca37dc62703ea064402c8061043a08648ed8ead0cd3435477d430f83ea05dc0cb80590c4a393c03b80e724961a143a2869102be478c10ac4bd1da507d60cb80bf017618942ed85cf1dea06bc0fa927b042a0c3c168925d1d8a3b4c73a92a5254e3aec906823f048200a4016817307be05dc764807b0cd20ca49458ebf250e49a43988dc10cda0222334d2a524ba06dc68c869f24b61cc46f7866d120e02246e0430f817e188c92b92ab0cd24a84187466980f201ec325430fa4ae085493d81af032e01641878edf1cf2033437d80b30cea19a43a2800522e11bee92b80bf0c4609bc5e88ef08cd349ec92b8e79019a06bc76f92ab042a065c05b80bb00b2189433886750ea61d1433386990d0a045493e80e106460ca40b98ed902ee0a3c93a824101110c3e94d821524f606bc0cb8059061e0014902811504ce46aa187d29b042a49ec0d7819701760164312830f02e600a407081150d0e1cc433b80b304ce09a410785431e4d0c3e02f86fb252a06bc37d92b302ee4aac10a927b02a2486c0cb8059016619c433a867724ea1d4c3a287310cd21a6434286d3048a08bc08d8e7b1dee06e4276830ea567099c12e8ef68df705dc95581af032e02fc02c86230df64a6c93a80b304ce09a45e88f26a4eb085493d819700b2189431186710cea19dc3a987450e621a6434281150236038c93a928724fa06e427682e517e949d66dc89071bcd1bee0bb925702a2486c0cb8059010a03143348241045a091c05986710ea61a6493a81c70df607b2334c0c5042a49ec0d78197017e0164044924f0cd619a41d187450eaa1a14339811b0166119413382691e4e150c1cf52aba4ae085493d81af032e02dc05d80590c4a3c9474a8eed019a01e413392ab016619c433a87530e8a199c34c868524fa0454191832901c200140718f0502e6383c1478177120e09040448ddaa55718949584215a4f607d40d781970c4a0a9c10a8ed31e4a3a5492b8eed00f2099c39b8eb72556465c958d2ad255f43c479c52ad817e188c2048bd11e994aae10a82a703ea3b4c39b82271d6d4aa62b88f38842b07d40d78197017e02ec02c8625042a49747628e75231a4a949538ebb241a08fc1208029005a07240b983df1d3605dc764807b25521d5433480891b8249a475f832904c2088c8a052a98ce61a6c05982ff036d4a9e0fa92a5231a06bc762925d032e016403c8267016619c43a9865b00c60ed476652a5806600d46e089071bdd4a8e02c8039075e018a8c6c6252319085605f8623042a4a862058bd114bd4a7e1138060a53b09bc778529b819a4a660688e8ca5030ca41424215854e08549408737252f18948788eaca50b495c39b8e9ca503)))) (q (q (ReplayFast.packedGroup 6 0xc9c2d38537032e02ec02c8625019a43c463681bf000e071411f864b080e44f26ded1570ce131b66e384031093101c79a477d85c62fa237dc2211b8d002e37d81b1001607d4313884904d6097c13292291d063c9476f8ef724d206446e685111e4208843be48498df606c40fa86271c9e39d47628ed304ce098475d8ebf24d2494c0c88dc11d36144476682270efb05ec2828848864f1bec0d883270d2b1a54136826f1d891a5676a826b1e4d0c9e94d86fb036207d40cb80bb00b20c9c76a8e6d1d2e3c9c7a68a5f00ee02cc33887530cb61a54778823f0392496c75c469583ea39b403b819700b2297c05986730eaa1ad434780b70c4a0b8c0e28233048243ec3be8160864f4a6c37d81b103ea18941938ed31e4a39ac34a8eed05c631b420492ae98db1a5477681c503ea39ac03b819700b2189405986730eaa1ad411c880b8ae24aba34ac1f51cd601dc0cb80bf01760164312823f005a06fc0e483df1d6e3ce410c80370812457a193d29b0df606c431286231b7a0cd4193880b18da1a5473a8ec51d923afc31791708d2b46cc34a821d04323a828d9c1b1066a02ec3128623037e070490a823f1d4218bc73c8ee522e30ca425e8c5c8d2b102c0cb805900ee02cc33b87310e3219d43a286ab0ce21d4c35e81b1066a371c10082a7236618bc8b886951d1212f418751b38a6e102c0cb80bf01763c7c76f8ef7097a08fc11d802d04820e8414084650b0213f28b8c62f0d2a0ca48b8830e8d2b01dc20586250c46317434a9171897a3bea405c6fb03620cd420581f5032e02ec3118e4f1cba391c72a8e530c5e0874194823f101606fc34a43278df606c46de8335081607d40cb8079064e393c72e8e471caa071410e83290d2936f6205929b03ea18946de921b1c9e45c487891f6a2e307d40cb80bf0176016411f926924a600b40df8db51c9601d4019821922bf02cc6e5cdc70ce214dc3a9865b1b9536f6205929b032e016403b80b30ce21d4c32d83271b7a39d492d92829b7b102c94d819700b201dc059832718da19dc39887190ce21d4c32d86670df606c40fa80bb22be46cc3178dbd097a3b9411d9269048245c46e851b380ee02ec76f823b24d209048b88dcc9b7b4a6c0cb84f90a0a3b9c0fa86270c4a188c9349253032223540bd925b1b79457e31386250c463b147648ebb0c5e12f493481911b8205ec46a42df85be2fd2636c0bf017618941e183df005a08fc325432788164a6c0cb805900ee02cc33b87310da61bec0d8862521e2065c3128e69064e31b478f43278c5e0b8c193830a9cd318947348e829d4b15c45f74e699d120b8c2b884bd17dd1bee00581f51c2a390405d80bf0c4a1bec712823f005a0f7c71a84bd1c42072470e82190c4e386471c85110a0a268a6e3d14b04051bee0058e4124fe388433481f51c2a01dc0cb80bf00b2188c1328dc71c86169c29b822104061abc38d86790df5371e0058e4103ea385431291db1c6a31b625e8b418ae20b845f746fb8166033470c4669817606fc0e2823f1c49104e154826b1b8d002e00584130cd209ac15482210df609ac0fa80bb1cd64874357871b0cf2198c0fa819700b239940688403076a02cc001806493033b749298ea48cd319a40058e828d2b09b402c80cf016619c433a87530e8a1af43558285040616a42bc853718d919a60058e950cd2104c0fa80bf0c46391c1108b410d2a097c132826d1cf639e474b91510512168a34ac1f51c8e01dc0cb80bf017601643118e7f065a39ec06786951d2e169c2d185370b520a1436087450d56080c8da928e8d8708fc73c46959cf6102c8f686431cf119a600581f51c8e104c1108113001619a474a8323082602fc05d86270c4a176c2e78b4105a21b0c34a825f04ca48d476f823f24d200b46e683df1e420fe478f83e5097a26026e5c39b0746019234ad21501ce01646e582030d5e1c6c8ed8f1f097a1a526e5c0bf0c4614dc2d3853b1e4d1a5603b81970d2a0bc40af473d8eae1cf42e146c3a42a065c02c8dcb0d8608026e5c0bf0176189c312825f04ca3bdc76f823f24d200b46e683df1e420fe478f83e512612d06209800b0c4e1894311831b054e476c74484bd0df6097c1328e7b1cf249a46dc8e8d07f20f944c046fb80b2065c94986c38d5e1c6c344924a8cd3104c08985db0b9e0be415482d10442197e311893b0c930bf449544158e8a1a149254413801639d2187c6250c464a2c17d830117e907de3128623168231741818b9a80170c3c8f181f70016104c15392391d85104e18791e303ee3b4c0fa8e4f019a065c02c924b0d021d4c34c81bd0a0a3b32005d1e3061e07dc08980bf0c463afc8d991ff001507de06681f5032e02fc05d80590c4a19a437d920508261a7434f87450e62192432f86850d5619dc361841500c208740fc81f71caa3c1403b80e701660064203833924d91056066819700b2000c0028117082a08740fc8f050166101c362d1db1df5105623280cd017e016403483a3082a3a8413291b50b0714dc1cf44158066001c0018031019a065c05f80590c46097c36282850166080c0bb85a90b06168c20a44138df603340cb8059037a06dc0bb84130d021a1c3a987310cb61af433b86ad044201840188003000e00cc3628f050a0a3bfa362c197017e02dc05d862304be09fc14280b3040609042d485830136) (ReplayFast.packedGroup 6 0xb8c8c38081231e08fc0df81c91cd24586040823f005a189420783de9cd301643118f351d923ab420880d1080609ac10c85a70a6e371a52fc0b3043200dc405c67523620192387d2571dcd07d60688f3e80174a6c00580bf0c4a07d4878918b14bd09de004806283eb002c92b81f5233602fc6fd83dd04d209dc8a98edc83eb466c00582771cd2202c0fa92572292065c02c80b30e1e454c0d883dd03ea002c92b9149032e016405986730eaa1b8c405862522c243c48d6801501ce0f5471a51ada2c2189487881f50016495c8a4819700b202cc33a87450d0a19cc3aa86e30ce21d4c32d880b1c56434423291ad07aa3c428d6c0bf00b20ce400483990746018a8b0c00b24ae3b72387c6770e621c6433987550dc61ad43479149032e18940d9870f02c2057c00a90fb05c63c9c87883d51e3d43ee33b87310e323b7c73c8eed1de218bc27c85051dcd1c3e0cb80b7017618940bb870f21f6458474190f102f205ec78f8dff1b9a15c402683d307c202728b0c6250c460b8c5fa8bef21e2455e31792a8a1f73a5c79390fb05c609040b1801304651c3e31286231dbe39e46f98eed1de218bc27c81b50e1e317233dc67b016508de171857105ee08da8a1ce41097a38d275ccf4d097a2902707ce43081238d26fdcdfb04ce09a48c58f269bf7495c76f918b12c931ce2008f42941325948ab480b83ea002c92b9149032e016431191871cd2202c0d9919b07ba09a405986710cea1d4c3a286990d0a28246398e4122863a52639ca090016495c8c381f5101606cc8cd83dd04d239a48a481970c4a12f48788e8922c238d2504c1f50016495c8a48e69032e01648c3880b0366466c1ee8269016619cc3aa86b50c4a05dc0ab8e0f02ae05dc0fa800b24ae452413b8e69032e01648c3880b0366466c1ee8269016619cc3aa86b50c4a12f48788e8902f205ec7028dd117c228241208eb89017002c7349257230e07d48a4819700b218940d8918d05c6099c0598dfb0ce61d5434786b523360574009823304720904639880b1e9931ce0fa800b24ae45240cb8059016619dc39886d304ee02dc25e8a410c5e31cc1854e69817e18948c5928d256137ee0bb800b24ae461c0d8918d04ce0b8c0fa9149032e016431280b30ce619dc3aa87310d6a1b4c8cd8dfb1e9a383e74a90f102f205ec79c8e0f1bb615c45048241046d37ee8c6826705c6189425e8a410c5e0c2c6fd90f11cd137ee313862302f206d45ff850f027604d46fd4a418c4a29028cdd1b7001546363128f2521e212f478f51878c9612f477651579dbe09a47935143836e461c9254eb983ea002c92b9149046608dc0e18eb90ae24a5a6f9ce7902f237ca868c059022d3c6e05f80b7017618941ed809d1ba212f46ed4c7386460a3a52fc00b24ae07d4524d21b138f47dc73643d58ae20f5246ac6250c4618bc25e88d492cb099c94e46d1854e0832361c50521a116168a98f18882b46c43784277801602fc13b84151dee462c323441584ee02fc3118415228647fc78444158016495c13b8ed904ce07d472a82e32292065c05f80590c4a02cc33987550d1e1ad48788efb23163c241e6c571047208dc00982f702b90c2613382e3002a005c0b183cd047109de05f862323fe09dc00586471d06161400592570c8e0c9c13b81f50c460c247238e79066a0b8c5d48ba30ae21052184c1f50016495c8a4819700b23bc49378f4d14be02cc33886770ea61cc435e86d306122924111824304fd161600582770c8e0c9474144158c5e09ee31292ae84ef002c05f86230b76168c323827704f60ca42d68f2684f716ec00580bf0c46168c323833504ee09ec92b832703ea1b0c2c28e6d1de2455c12a81c70016495c0fa926f1cda065c02c820d1e360a9c15c83091c861054368458583ea002c92b9149032e02fc05d80590c4a16148a0822312ca0834942921f005a071c2b8927092cb07d400592572292065c02c8585016619dc39886d30ce21d4c34c8625054e0c34184857b0d6631640ab81b68d8707d400592572292065c02c8e5d1e4e161405986c322811616311857d0b0a31da13dc0bf0c46168c13d8279138e259479349c784f209ec49e827904f602fc31185a303ea002c92b896524dd09de00580bf0c4616ec2d18647066a495c8c6827718f22e94639822f1de23b7c3178eec84ef495c1948277138e3b7a8c6c00b24ae02fc31185bb0b46191c193833503ea065c02c918d2292188c8cd8c79174a31cc2c6926f1e4d46361948f27231a1024908518d865207d472e800b24ae45240cb805923a202cc361c2230cea3a9c36187450e6e38bc34282a7249545c633880b2a2af0ca417189f88d873a9c78582b90e6d0c9e95982611dbd002e3618e75019a07d472780770016065c02c8ed3231a02cc33887530dda02fc31183270b4616a47668505076a1092361c00b017e188c19385a70a6e07d402c86c31cd63a5403b80cd0442455c3128f3f22bf43c42008f38a2af065c05986750e8a1aac05d8dc7236a4a42361c00b017e188c19385a70a6e07d40cb80bb00b2189411086c31c8e03346368e9b047e00b40df83df1b8e01ec7314e9ba292394c0e28dc698db189420391ac8d87088400580bf0c460c9c2d38537032e0164312807718da1b0c94c8dc7080e4a22361c0bb037e07143614c6d80ee088400580bf0c46)) (q (ReplayFast.packedGroup 6 0xf8c77152898346054c03b800b00b2189431185a30b4e16a429b927f25123b4c75d83b504ce0b8c0598bf5176219c41c7875317b21bb42768424a513068c03b826b250f0ed4942c2212507016405986710ea6196c03280071b8d49fe040823b24fb0a2c0604a5f82a601dc02c862507fe297c79281a521e2104478f86951b9602cc33987550d1e1b8c93d801502c60bac0af527b87aa0f3c76f83e524d23732919c059001208840324a5f87fe054c03b80590c4a188c0d184110d2a02cc33986770eaa1cc4371871921e2297c92e923324e20b8c1ea8bf524eb18bc79c52718c4e1894311926d0c5e13e420b83cf19a2192c93483f8a4db3ce477683cf24d20f946ed523380b2054c20883ff00ee068c34a80b324ba002c33987550d1e19dc39887190c4a49b452f83b3074619e438d87330cea1d1435586270c460ce400a801702c648cc232839d0a6e08241818595083a144469a523383460ffc0aa84fd1c823d1c23a9232a4bb19cc3aa86b50d1e068c03b8a41078a0c2492e526d8c4a188c7698ed505bf18bc16f4a5f8c4a43c433987550dc6054c311925524ba297c3178d41194a0e3469e85790b6a350a52fc1a307fe02f40a9807714bd497633987550dc61a3c0d183ff017202f40a9807714820f141e782e307c20f8c1f281611e6237740bb80510139297e52f8f3907aa3bb227ec62f09f9495633887530cb609da3bec6270a22054c3128f4d1d2e0f14282877ca46b37349348ede999f0f9466752338bb6173c919812f02760b22919c1a3017a01dc01480e101d608fc0b1815f05c637ca90fc0b32346045a90ec1510c4606648cc8e8305860c82908c625182f020c1ef4c0b8b52188c60b8581181547e618e832d1e29302e6058c0ca367098c1368ebe9bdf37549348ee693933bc49348ddc879b1a3c35a83cc8df7188c20291ff14811abe1d4841e82ab068c03b81548c87016431185a70a6e1bea2c2c2f7046509de02c8276879b0b8c13381a300ee0f32279c1e505da09fa1e2c6710ea6196c7788081231e3b5492d8dee846f08740fac2a9229d0566130826b1d7d055607382a90239054e31290f102b207d40a981591e9a3ce420481551e4a08dc7768571078a3b4c2c28646878b054c0ac8f4d046e3bb403b81510c460c94782821d1392190c279894e864b002c31191b3063908de03b800b00b2188c040918f1da608fc190826d037e07241538eb704320804357871b0cf247e4059415582a605647a6840900ee01640d1826f016619cc3aa868f0d6a055492b8eed0ae20b8c11b8239002605720aac15302b23d3420480770346016413780b30ce61d5435a8ed302aa3bb42b882e3038a08e20aac1591da6054c7a6840900ee068c02c826f01660554782821d0b5a09bc05986710ea61af4192828482ab020433987550c8a19c43a9866702b201dc02c9269047608fc6ed8241037e00cc1858089078a055400c51b7a2a63c528dac0b90529466e9198ec29e4f0cfc06d83fc82b31894878815891c715ec2c08c0b02ae238a6e5c3dd1e4d36f62da8294861700cc0464159897a3cd406881531e764a340d2807700160164311815902b63b9413480b30ce619d433b87550e8a1cc435a86850d561b4c1858dbd1e3e0c84153919a9b7b3cec1718bff8c5e3cd431386230a223a242828bfe861709a400586231d920c2c78f8321063a0a9c6de430b9d92071413481a500ee0b8c317823305de0c2a0adc0590102463c11f8ec9005a06fc0e4826d1d5a02cc10c80371b95056625e8f3501a2054c79d928d034a01dc00580590c4602e40ac8ee504d202cc33a86770e8a1cc435586d302b64634190831d054e36f476482b31e2136f602c9145043a3c441968efa82b712f479d82691e6a0694171862f06160c8c2da8623183616bc14a8efa82b302f40a984bd1e764a340d2807700b2463c11f8ec9039209b475680b3043200dc6de41538c4a43c40ad8f391e7e100420881531dda47e40ac50eb843a0a14875914482b3188c2d3853702b63ce420080d100ee01648c58ed304ca071437d41538c46168c2d4815b1e7e03440ac807700160164040918f047608fc76982410392030475b828b04323c1412d825f23a202440a9883ea3670cb478c519b8586492c8a14a5f80b2463c11f8ed3039209ac52f8eb69017202c0594e698dda10820adc00b0c4e189431184110b46056c04183db1cd20f7a0adc6230822168c0ac815b097a002c3138f1f1e6a0c742dd90ff0a223a248b0c5050fe539a619f91610181056e00586270c4a188c0ad82671cd2020c20783db07be03042d1833f22c346cc1fe4e69897a069403b80590c463cd40688403016619d43a286ab0822169c29b918b1d9208848da4a61800a018a0adc4bd034a01dc0ad91610c95056e7728081231e08fc0df81c91cd105660ac815702b629848cd8e410016188c9088f2506420c7415383231a323a528cdd1b7233546b6121877aa337466c25e8a6102b6055c005862322863c7c190831d054e0c8c68c8e8894c305648d692111e4a298478c521180ee0b8c7768081231e458411f8ed31e7206fc0e4826b1d6e086479f80590c4603442008dc7240b14dc8f1c4110b4d46b68cd84bd235a46de0418625081e0f6c31383df067e0ff400586230b4603048d9c0db0b7546b678f8a611e21466e25e815900ee) (q (ReplayFast.packedGroup 6 0x247668ee71e4209ac040823f0476068c0df824123f50b7e004815b1dfd00261ea800884f30b8c1548b2c82ab08742c2400982b6054c31291b70b6e002432381f302aa16bc4d58277843a466a0aac15b236e002432381f31d4a01dc02c8ebf02aa02cc0d28f0482ab002c02c86230cea1d1435581551db2020411f83211d4206fc15382190401055631290f11df6054c2b88221135100260ad91b70b6e054c13b82791dc646dc34a827702b616dc0a9807700b200246e58ec505be16bc8d0821d010214dc8e88dc704824822004d1b70d2a01dc02c80b30ce21d4c35e827702b616dc0a986250c4600242d791d91a862fc417e8285043a3b4a004ca61010246dc34a807700b202cc33887530cb609dc1848a411daa0874004806507460ecc1d48f4b1e620cf41cc846508ea0554721400980ee016405986730eaa1b8c347815300620024002800700660f3c0af91fb1bba0f840bb8241014529868db869514c209da184c27702b646dc2db81531a7e09e692b8a0905be068c13c42df8c4a372c76f85af21e2459a13cc07700b202cc33987550dc61ad434786710ea6196c92b815b236e16dc0a981510c4a2d0416f8a411de249bc18491f904f134fe771862502a646dc0ad85b704ee43c434a80bd00ee016490e8dcb1d8a3c7c2d7821d1a7e47442b8824104763b7a90ec153236e056c2db80bd14c208fc11d81bf048247ec76a91d91da547ee03b8059016619d43a286ab02a608748a08201054e0c3a530c07700b202cc33987550dc61ad434786710ea6196c0ad91b70b6e054c0a88625168247645208ef124de0c2453091f997e210641e751d98c4a188c2d7862f1a8509de0ad91b70b6e054c31286231dee3c248788efb1e0a18bc8ec81a300ee016413780b30cf21c6c39986770e621c6433987550dc619c43a9865b02a618bc27c8595083a106c13b83cea3b335042bc8d42a36f056c8d9c411240146862d7915294c3054c03b805914c1459e78f85711a7d09e60a9807700b218940b18bf1000a004c03282790465457e2bd8bf0a2a718943118d431a7e162469d4ea58d2a46cc0f94e2fa3b2099475f458585c6251a0adc15b0b0a0ffc1ea918b1c5d16160ad800b1d4a16127a3c6250c460b8c3178bf48efb10447a145858efa056c8db877d02b6495c0a9805900ee3c842c28ee68efb056c005877d1d4b068c90e477d8efa056c005862306420b0c153915305f23d1c92b915f2316372a6fdc50510411df67a3815b0efa462c792925702a62d063128eed1e9a43c41718ea51e711df603b80591e8e056c6fd80b324ae054c31291670efa2d028b3cf472316056a3bec6770e621c640ad925702a61894311877d0c5e2fd427c82e30a0a39e240cc3e510310c1618286c29e8f056c92b800b0c463d1c17c832122a6487415382c308220f748afc07700b23b7413480b30cea1d14342924b1c55455e5fc81bc9a1f34c42768d0e97b318943118bf517d213b45ec4f479dc6056c92b841102a618947a38b419dbe372c8788b411e3d3d1e0ad92570822282403b80590166054c312862324ba0b7c77682e317de2fd42bd85b517e10b7e312862305bd16161718267016619cc3aa868f0d6a05840b180130b093b8e0d181a51e490c1631385050a2218943118be91a6a34c411883051dbd056e0ad83d50c8538be9468f3e864b15c476e415b9dc638bc0ad800b0c460c740a986270c4a14441928e751da6141469a8d31104243fc2d18d330af60f72192d1fb0016188c18e82f902a618941928dcb0b4643fc11087889c5f38bc771c15b0016188c8fc4e2fa3f6056c20883dd0016188c18e832d1d860c96771800b0c460c741918e2f06493b8e0058623063a0cb473f4e2f80ee016413691669a5f14140de48499cea189c31286230a223b4c2828d351a6216246974825a34202ca19cc2652289056e19c8f210672056c321c62521e2212479f415b834601dc19c8e2f0c86054c312862321e23d0c0ad82e317de455c5fa415b8c4a43c40d180771e7e20940ad864a904b054c00586250c4618bc41280c102a2189c06d8def1d1a064446ac17b11a9190e00586230b4649fc7668ee704d607143214e2f83460ce40a9807700b2189431184110d2a02cc33887530cb63cfc7668f430c5e2fd41718ee724a6496c7584a5f8dda10924c0c7550dc513f604080c0878b020c1ed433982a601dc02c862514be0f541e28f251d8a06948788f1f09fa1a546e580b30ce219cc33a87530eaa1d1432d86e30d0a49ec19c801524660e8c1d983991e46119423a81171c5d13f600586230b46169c93f85371dbe0ed4132928487ab1894201915e878b068c52f815300ee01649448695016619dc3988719078a3b4c76a862f09f2141473a43c58c4a43c403b81a300b202cc33987550dc6054c3118ee3076613f41e282e317ea0f543be43c58cee1cc438c86730eaa1b8c0d1815300ee49c41e244fd874601dc0d18059016619dc39887190ce61d5434781530672005400b839b0732058c29b846505c6371c0aa83c5043213f44c08f4702763902771c6730eaa1a3c33887530cb6068c0a9807700b2495477182e314c329840b143d587aa49d2771c62521e219dc39887190ce61d5437181a302a601dc0058623078a49b431784f9194a1404771815b24fe0f3c20d8d429dc7192c77583cf0772) (ReplayFast.packedGroup 6 0x17c31183db07ba1c3c20491e10b1615f42c6864b043a255411791c687b708dc1ff815b240108de103862500fe002c0ba80e1005245940bb8ef500e60164311831d064208fc19182a71d4201e405986710cea1d4c3a286990d0a06dc08a8e18840f056c0048e551cc6393c10384011cc9081e10e80091cc601ec039800b00b2188c05991ed0cea394c3a286ab239e0c820adc0730012002c2ed85cf0c460c74190832d244e0b32039c625040e0f6c004820724523974312807f001605d4070802902b60c9c90d807b00e63b1492b8edf061215c46e583df046e01642c280b287bf0ffc8c540738012081c9148073046f066c741407382b6081c77b80091cba189403f800b02ea03b46ff832700e6196c3a9867104be01ec02c80b3080e3c92103c62521e2002490d83df040e495c3218ef51d360f7c10392570c86189403f800b02ea0384014815b064e3bd44b28059046e38d477280790b0a02cc1ff86fb1e69161602c8f30846f0f7c10392570c86189403f800b02ea03b4070802902b60c9c77a800924361c3c4b2805900f608dc18780b2846f002490d925700b219d43a28685046e15c436891e6846f19c43a9865b00b2384401a822900c1081e00482df02b60f7c34a8585064e3bd410382370d89081e1ef869502b6161477a85db0b9e0b445248207061f10246394207a41a090403d862500fe002c0ba80e122ca05dc1938ef500b202cc33886750ea61d14333865b0d0a3a945a08207254a02246e08061049e23ea103c07b00b202cc33a87450d5619c43a986bd0cce0904004921b043a0a048a08579061e371c10383c9000e0704154808d1c3a093c6d84b4180b2389c5a08ebe9493189403f800b02ea038477a8a491a7d16160048e6d0c8639547318e4f00f6102416f821d019e0204004921b00b202cc33886750ea61d1432d86ab1bba38541548825040215e40df85849bbb087406780091bba03ac0398de29bbb0204004805924b60184725803100720724017833d1cc127366ee8e428e1f3bec76c85711e110f7e0ad91b2846f3b2411b8e34864f03340678e7a86134acc1938ed882b7002490d86250e1e056c6e583090ae20f6e8788f1e86130c240adc70f0016189c312815b139a495c33c864301060f6c1ef8f270181273631290f10e1e1a540ad800b0cf2273269fc0591c863bc476a81a705523a9434387310d5a08848a24a498c4a01fc005817501c23bd4004921b00b201ec20485711d76389415481150d0e1cc433b80b3019a39e24e6c0092436002c02c86231cda393c731864300f61024929926924fe392c6da82df1cd6070410c80c50c5e371c2bc89cc8efb15c477346798c4e189469f4643801229220adc0092436189433c864324ae1df4773857102b53a867128d191cf1190e004867905be02f4387800b0c4a1a547328ef502ea00a4070823f21e24a6c3214679817a1c3c004800b0c4a0b7c758925712ca3a840ba802901da19e41074f31841a19d415391e48cf314dc92b896500120b7c06883ff243601641c68f3100f202cc33886790ea61c6c32d87331e9615c413d862f0b5616527a5c0d100b2384401a83b500c53cc62da86231de23bb431785ab076a3322758c00905be1c3c34a80d1017a002c3128ea11dea05d401480e1047e43c4321c3ff0012486c02c864300f202cc33a87450d0a3a942b88ec9168238d2752c0591c862d0476a464387fe02f402c86431d76389403d82a90166468c8f34ea181a20ffc05e8009243601643128e6d21e247dc731925324d208ec03d8e4b1b6a0904059803707ca470c0464e9b834e390c71a8ddd8ae238925a0c2a902291c3e004800b0c4e18945a080090016189c31284111bba104438780091c12462c1ea86230822168c2d385370e1e4a6c004800b00b2176c2e7927f21fe0b7c0fb82d11dea393c13582211d353826313862500fe01f40418db507f220647314def84d63aea387c0090016189c312870f16832d0472e470f8012002c313862508221c3c6eece651a7f01fc8b2817501da2982387c4112316189494d841121e2188c2d185a70a6e1c3c13380790012016416f83d5016619c43a986ed1a7e4a1c7644d3f8b524a6c004921b07920ed4210470f8012002c31386250e1e495c7298b4180fe45940ba80ed0822298606080db03290c26004800b0c4a397476f807f06111c3e38780090016188c20885a70b4614dc93f864b1dce3aec03d840104d60ed416f92848e1f03140688dee8c87002400586251cc63b94184d1af02e90b7e0d381ab1c823bd473542779dca494c7564009a53600220a9c05921d500260a980090c8507de18781f682b743c479a415587fe48020a9c15b02a60b7c0aa91b707ba191c752830904ee016402f86250c46251c4d689a90b1208bc2b891f28613055416f80090016188c19082a7063a0c8c02c8ee70102463c8a8823f1d9a09040df821d04be46020aac0091e420554184800902b6054c17186230c4a2fd45f785b722be3d0a0aac15524ae0024773430980120c2403b805905be056c0aa9257064e02cc33987550d6a1a3c3878f210012056c0a980770c4a0b8c3f8816302c2004c07281770466090412282431c123754758920100a602e404d4a418bae173c2a34585847a09048e8430983463c820aac30905be00240a986251d9a0554790430985be))))) (q (q (q (ReplayFast.packedGroup 6 0x11405b80bb0c4e09e2115c2371e3e3c8420080a5017e188c2d185a91d8a01dc3138f251d06056c8c6827b0456494c93492351d4e0fe40c883e502f6086c422427b9d8a01740048d95032e02dc18283a3074e1ea478e4237846e09ea1eac0090c4e36a49018da71afa3d1c6c49269032223546b64237814a08dc05b83d5026e0ccc6de4327897a3d1c19343d58c4e144400486250c4636a49018da71b3e35f413bc62f0a0a34d211bc077014a065c05f80bb0bb6173c31185a70b4614dc2d482371d92017413583d505a238d407382a904ee07148c4820884ef3b9413b823b04360a2432f892c87ab3cd40cb80bf1d12081c79c83d5016619c43a986ed126a0e8c1d383b11e523cdc19e8475073109e613c809c858712cc28a423784f6029405f86230b4602dc05d86270b8e176c2eb85cf0586494c934823b047e14c40c88289003e08dc09b8071059204c41dd81f7120a12f44558eb70a523cba11bc077001236146b68da71b3e35f40a98d8100ba09ac20383e5046d0b0e05286270a221bec40d82e310320b0a40dc6270a2218943118ee71cf2461c776850516e234d41818be8903312f40928bd88fcb376c74a8f3f02f60f9444747d78c4e144400486252406369c6cf8d7d0fab14145f447d38c4a2cd459683c9164d1bee09180a48d8b189c28886251dce39e46e191871dda1414667458b827a063a16fc21b1b8d09ee0d980a4846f00f48e240a58012189c31180a5010249a411f801f0b1608dc72e8e631af2393c7368db501ba03043eb8e651cd60fe41f2862f0a76337211bc58b014a020411f801f001208dc6ca8dcb01ba03043eb918d1e4216d42d59152846f01dc2c580a5010208fc00f823b048249a4929822b0bb6173c31181a3046e03743e980c105a21f5c2da82df1d923cec79a827b0b5614ec3178d6085bf16d431383f905be1f5436286fb0552454c2d58ecc8d8b188c3628b8b0b1215e45c747d59daa0aa43ea47d781ba0e3403847d58c4a3d0c4e48eb907ca2d5211bc009046e366a3e9c0a5010208fc014801f0bb6173c06e813701820b24097838b00e108de0048da90812361402e82368d8b18945ba8b8707922d622c5c0a50822188c93f85a285bf189c1fc86250c46450c71c8db107ca2f0c668830316a908de0048d851b3e36046b6826b007a0f94065822da4ca0232052c0a51dc60b7c72e40a5845a08dc2be80a50b16176c2e782d10c460b8c3628ec91c6a3cec154927516711b1617185db0b9e0b4431286c50fa62fbc4e6857105523b523e9c6c50df712f48a182a91da51b161718625165a2cd433cc4bd0c9715c47a6458d91060c04445427987ea0eec03842378bb6173c11682d10012189c13c86b31cba398c6bc8e4f1c2a399406e82a90822030403e82371c1109e6116858d0822176c2e782d10c4e189413c80dd018201f41fc864b1e3e463479088191b99192e31282e30f9e1fc43fd87e522860f241548ec88c8718945968bd91da60aa472042798bb6173c16880090c4a36146ba8d95240609e22c6c5db0b9e0b4400486270c4a362476f8ee51d76389406e82a90822030403e87d70faa08de1fc83c90fa508b605282370afa01cc116858b9e3e16168c683cd9b9615c47928e830c4e18942888f210a0a34c2116c57d22920b8c2c2822d17fe09ea116c2e30c4a10242b887f917de12f41e68e950eaa19cc11680b28b0b3ae4193cf4d0c4e14441938f428afb271c35943df9816304a193c62505c63d1c5f485051d2d08de0048627046e1acc7318d791cca391c06e8411018201f470485111cd60fe41e48505103508de0528411046e0b0e0048da7026e3c6211bc6270a22002411b9203231a12f406e82e31e6a3a248b080c0846f189c28880090c4a08dc1718d951e423a0c06e85051042030211bc0090c4a1fc45f48bd9018211d406e8da30a02367a116c0d51e7d081e79a80d51d11056e79080d51d05054e0048d7d01aa367a052cee5014a3bc42048ebb00ba394c03991491cf2054c77884091dda12f487d41538166035477340a59dce00246c480dd1ca63b9431386251cf2104406085111dda12f46fd407380e6099c1328ec480e737bc76f400b897a3c62004c00b00e608dc31290f10012002e039800b0c460c741908323054e189403f800b02ea03848b281771dea081c0528d1903523a52052ce19033e3902004c15b040e029405780730012002c02c86231c9e395410e81530102454411f8241063a0c840df917482a7002410380a5015e01cc00586230c86394c18e832106460a9c0a985a9242d081e8ed929b00e6081c005862306420acc92b82c3045a002c03986230642017c8eb422d80e6002c311831d0012486c3218e5304ba08c41168e550822168c87f82890f410b0e03982070016188c19082b3063a0c9c19b862500fe002c0ba80e1005245940bb80730c460c8416182a7063a0c8c92b80590cf23a8405c83ff00f245ac05985851c310c9e0398207046f002c31183210566002472c420780e6176c2e78207046e3bd419383dba48a482c19682cc846f03340048e46840f01cc00586250bb6173c3118207063a0c8419182a7046e01fc77a916502ea0b340bb802901c20cb411f8e2f1d4108de039800b0c460c740048e4f04be2e3472a420780161894103807f02ea00a411f823702b601cc004921b00b2) (ReplayFast.packedGroup 6 0x1e48c9853b05bd1616372807b139a0c3c0d387e50ae2384489580e30b091f960d38ebb1cf23bc47738e9d0552035429d821b10491aae2be813d01ba48dc35582510b6a0a4a355c19702a2028477a807f0c4e18943118305032a05cc07085851d923a2479d8e351c0a3ce46e882a90c5e060444445858dca01ec4e6830f016619d43a28685022a0aa475d85711da914be0528ef50bb6173c168857d02a2028403f86270c4a14bc934823f07f200a40b98195168e04f40fb8f1104770f2471586ab047508b603d822c8a5f029477a85db0b9e0b442be80dd00e614bc2c28333051e096448380450fab05243e9c3bd00e11aae1548ec2847708ec59d45858afa171c2e781430b0a1a3e30c82da8b0b15f40a1813d1dea1b9419185851d9247f474482071c6a3cd47028f370552038c2839157022916162be80dd00fe189c2c2804500e21a3c04f83bb07e91a3e31182890c8723842cf45858c4e15f40a18515027a03742c280791dea1b940a880a100fe18942e786230bb209641fc8305032a0a4c0b992590b520074070847b00e20e8c347822f0c860f2c1e486ab179244e45e0468f8c4a188c3478a4b14020c0c4f9452f814a3bd42ed85cf05a215f406e80730b0a01e40a880a10092434c1d1852f06660a5414790d50b520904788822d860a07dc37283cb079238ac0d380b30d5619c40028753045a1bb42108dd48a5f15f42e781430a5e440c16d468f8dca0f2c1e4868e8dcb016c02e8e208d1f0c14313819524b21a3c355c0b30ce219d43a987450dda1a14210811505523b32347c627032a496471c8db11c32378406a803b045914be02490d30b8e175c3119237017e168c1dd82890a5e07ba2c2cef51dca3aec73c91f51c4a3b9c03d805d0552100406a80b30cea1d1434286ab022a017431180e1002644cc10480bf232115f60a880a11dea01fc00486250c4636146cd8d7d1aea0174135807b033a0aa40aa8da9081215c46c4920d24a649a41208d811ada031c01e822d07922dec11bc62f1b4d055603d805d0012367c0a98401016619d43a286ab02aa08240df81c5047e36220aac623240902960aa80a524ae19e42be415d8012480a0aac1551e3e029474192571dbe189c3128f210a223c9425e850505c22fa20aac155066a029492b815d1df63a24772832905c608da1eac1c703e10c9e09080fc82bb02940aa833524ae1a3c2c2832705c63c1474a832902b90f363138625008e01148dd804b120a0fec44a889d0792223a182c2771d1a032c6dc427781aa031c6ea4155814a495c0aa8f1f1dbe3c9425e867907990556052925702aa3ce477282e30cf22ffc79d4155814a1a3c1ea80dd1b7a3b8c92b91490666055437282771d2a035420083048dcb3cfc1938ee6860b189c2888965060a09dc7a68eed05c615c40e187f90dca08e213bc6270a22189431184bd064e3bc413b8e788d1f029433cc41123150c163128e9d1d6e39c417184bd0fa905561698736814b02940aa8e5d1c9e056472a8e4701a6398c03d819d00ba39ac63680b30ce21d4c34c83291cd6391c0698d2f1cc905560aa80a5060a3c7a32fc04900e10c167418ef71e4a12f419a86270c4a3c8428885050656314a11dc6230fa60bf45ae41618af234f20aec625173619e45d14155814a0cd40aa815902ba3b2477d8e8900ba0ca40698f391d123cec0d180770c4a188c946862f016631745d4867102ae1d4c34c81b682bb02940ae80a502aa175c2e78547066a189c2db851102c23a5c74a8e8d097a46820b0c5b7065205842d691a682c318947a183051e99057619a800902c236320aac15d010208fc0e4823b048202940ac81a300ee197c7648efb1d5a3a2402e82170652034c0aa91408cbf02940ae86230cbe02fc8ff465f810208ec11f81c904b609040aa833502b2068c03b865f0d1e03643ebc41101811a3e0048d851afa37ac8ee805d0652450232fc6270c4a188c73d8f05097a144477f850518a62fa417e8d3482bb02940ae8ee505c63bec19a8e89065208de3128b9b0c462ea43138f3909e213ac5cc9223173908ce33b80b282c3176c2e78f05097a05840fb8215826e0b420aec15d1d760b8c0528ebf0c4a0cd473a8329042a2e6a115c40123bd05862ed85cf05920cc40fb415d814a08ac0ac8335046e036402e81a300ee161417181c50fae19cc3aa868f0d6a08cc12091c10cbe05dc0b0815d01ce450a3ebc6fb1dfe3a3479f80d324f11bee20080b301ae035473d465f81b246fa2c2c6270a22189476c8e791dda3b9c1948305897a14146294237814a0cd431383f90322095c31386250a2208dc17187e5097a22545e18be91736280404381b51b7108de31385111db2370c73c8eed1dce0f941948505186508ae0048d8905c61f5a052c0a50176065c1158e5d1cc6393c03d805d04d608dc2be8e6d24a649a411d84091c9636d4120803d04f608b40638e4684f70f9473242379c9e09ac02e8e6300f6065c05f80bb0c46169c7328537080208dc9299269047e392c6da81bf04360c1211bce631cca100405f86230b4e14dc03d8e4f032e08dc06a8e46846f394c0e2826b00ba00246bc80b30cea39643a286ab026e08241548e14845702940cb8077046e3b1402e921504561a546e5920f04f63b7c91a92531d4e14ec10d8f21060b032c6e3427b846e3c7c115858484f3)) (q (ReplayFast.packedGroup 6 0x5ec467400d8142005c311832d063a02ec93991990dca01ec313800d24a649a48a8823f0322090400f80a505ba04f48f789050d021a143a987450cce1a440598e4722fa3a52059c24100f605546da827b0165055603d80e702be3c6c1e480b3818e023a052c0091af235f49018d811ada039c01e817b018e02240af86670ea61a32006c0170c460cb418e80bf016e02ec93991990c4e029400680b304ca15c41188e4f1da607cc1e684bd0b4e01c4288838f17b102ce3138e5302b20fe4362400d802e188c196831d24e6466405d80a5014201ec0aa8159060a02cc7238e951d1a36e409e80e7080e12f41f289050019056600b8623065a0c74313858b04f102ce05f91990dca189c0c88277027a47bc34387310cee460c5e880b282ab189c3128e531cf23bb425e8143027a143c775818f1be6140c46640a5801236146c482650ae205546d440a1802e188c196831d017e49cc8cc86e50c4a388470a8e190cd239048a18407014a028462c82e517dd029600b9273065a38548a18e190c4e189493481911b6205ec45482e51129028603d86231c4a273413285a71c7214dc06a914b0411005e0ac8f11014a005c0ac820702a2176c2e78ef50596028419881751e1608b40ad92570611056e052801702b2081c0ba858502a2176c2e78ef505960284198807f0c4e18940fb83cb045a495c115913302e602dc10681c704aa027c0ca813f02b605c473f422b805208320bac0a50b0a056477a862702ea02dc03882dd120e08ac0a442dd8c4e0fe20bac0a50b0a056477a807f0c4e18948b2817501da06540a480d900e208ae1df83f482b3005c05281510012056492b830905ba48a46ca8f1f1d063bdc02d819b027a01ec0698dff01c6050c791822b1e4a19c4187422b814a05449148e83002e3bdc78f819b00b6495c184822b22c90b7600b8335014a3bd400486270b9e176416e8d9b1df63a2471a832902863cdc79c850f08f6119c2818c4a85bb005c0ac925706120cd405282dd027a050c0ad805b034e14bc33881711bce3a4474a80e308ce19ca0b8c5cf1dea176423d86270a1e069c32580d3065205c2338c407255905c602d807b00fe18940b8817302ee45a2325c6231e063c14233850318962f6c17e8d1e82e3016c01480e1041a0a9c0b881148a5f029400b833524ae0c2416e815b034e016c03f86270c4a45940ba819501c20364325852f0ce219ce0b881168ce33a442338e948c970ffc060452f814a45940bb801724ae0c240ad81a700b601ec29780d3065245a2297c0a500b6005c92b830902a237dc33c870f01420a9c03981718d0e1cc433b817082b701ec00b925706120cd40528ef51c32389c194852f02b619e4707452fa4ae202433c89cc85bb01ec77a80091b1a37ac6ba8d7d00b6069c19482dd1ae2038c6d38407016619c433a87530e8a1a6434281bd022a045c15384e903ed0b760048d891b1a241c6b68257048a0b744fc4159802e029477a815100121b940ac92291b2a3c7c7628e831dee066c09e807b01a6097c6ff80e302863c8c7929277061f119c90f422b82ee3c84069807b0456141c8b7867082b3029477a86e5002e00240ac8d9b1d923bec8fe8e891c6a04f415480d30652381403981430d023cdc3a98699037a141c79a4159814a005c77a85db0b9e0b4419a81590286171c347417180f61bec0598eff01a63a320adcef51c32389c0ce80d3065202cc33887530d3206f471e85031c8105660fb815101420f2c03d81591dea1b9403f80090c4a36146c68deb1aea35f415481a7065202cc33886750ea61d1434c868500e635c407691e902e501ce0718114802f01cc05280171e3e3c2c0a89229001236542c280dd027a37fc07181431e4601c41d18e830336495c76f8f2102b610042838171014215c433c8dca82e3016c15382d3022a0a5434085a90ea6297a00bc07324ae029477a81510bb6173c00b8333059605c40508737041a0964325801f120e036c3ea4237877a052200bc0a500e6005c10680292266173c77a85d902a2028432580b7028611ec0cb807f0c4a05cc31386230a2208dc7448e351e6e3ce4281846716d22f6c1818d1e846f05dc92b8ef50cf228244e6805b0b6a0a541918237061e01ec29791688c9701cc92b80091b36362433c85711b5108de73c85711d2d005e00b80dd05a60a5411b85b48afb192c776452fa25603543be42378cf201ca0a9c02b0705005e03980a50012366c33c8da90012495c6c485710812099c77a8d7500b635f40ce807b1b3e054c05986730eaa1ad4371823702e2090411a801703860f446c083e521aa35b211bc6770e621b4c13380091afa06741538323046e0c32103c0091b2101ce05282071e3e00246ca807f0c4e18940399269047e00a40b98195027a3c2a039c07b1d060544914819b1dea1b940398f2102b6100405986710ea61a64785819b0012365409e81431bfe3c8c283823b830606e2116c23b03ed081e0528ef50bb6173c168857d0b0a14bc34a80dd02a2028403f86270c4a01c41d18207241a49a411f8241005205cc0ca8b47027a0a542d4822d1e21081e0528ef50bb6173c168852f0d2a081c19986aa8b0b011c2c246ab8afa03746de458580fe189c3128a70840f15f40a880a10d5604f477a820685bf0fd404f42078dca161476491fd1dca081c79d8ead038a) (q (ReplayFast.packedGroup 6 0xd241a385e2904b01e41339172904313741fa481b8d4e080a006c00d211120662cd84cc901313a40dc47f98382496c35382008fcb10147ea47d188061a023d1c1b101811df6196828e8eeb182c265475b80660ea41f480630eaf493404547558c7a10923a9c32d06311d360d8832d056a0c6237bc265038a01e402e91b923d61bda3a2c0eb025d1d0e02b837c8e8306e4045873fa3a61a6a39dc2c5057e178a39cc67f0cd51cd61d9850700d21cce8ea81b88e630fa4045472f80660182394c50703711c9608b915504111c8e19e837c8e3b00b41bf471b876601a238cc5e50c551c56281846703722fe408b470f84be14ec2d690ed04051c2e340916c8e0b1a047344701888e040a37dc33d07411bde10082a706311bae8d880648dd3104419e839a846b09748ca82348dcb0a9c19183188daf022436b866a8dc746c403446e1867a0e021a1c3430682178a36fc1a50d011b6e03086d9a27614ca36bd1b100c11b5633a8508859f0ce435690e50a650b1e16385d5059d1b4e20587d08d9301746e346c580ba209235ac19b232d1ace03c92488d5f034435746ab880624d2352c26125011a8e03a924e80e7066c039469f83364342185c07506151a5602981ec8013002486446218bca1882032c05900c9018602c806080cf0164033406380b2018a034c05900d1080602e8200811b01d4046423580f208d20afc07702bd058e03b8162811301d404443d180f60f42102c05d0409082602e820884070174101411780b6045a08cc05b0231046e02d811a822b016c08a43cf80f60f3a1e9c07b07a5022e03a808a811f01d4047468f88360faa11cc079047102ce2f280b28d1b1d3439f46878e9a1c12342c7570dd119fe3a2867e8d031d4c8b845358ea614d233cc7530dc119de36c86c88ceb1c9439146738e4a1c52338c7250e0119a639c872e8c971ce4375457d8eb615f2322c75b0e51190636b87348c7f1b5c38e463d8dae1bda31dc6d70dbd18e638d87328c3f1c6c352461d8e621c6230dc7310e151866398869e80331d5400c45c78eaa1b6a2e1c7550d45162e3a185c28b0b1d042e1457d8e76170a00cc645003114d6320801882b3033402c81588673017419c453381ce016c8c245318c46449a297c5e50c3d0f5e04183d6814701f4051409f80fa027a287c5e70a610f6604183d8847b020411e44d18c4618fa267c6230c75133631186388997188c31e445d8bd21172264c6250995128631284cc88c7189426744618c4a132204ec07d0139026e03e809a88bf179c29a445b8bce14ca1efc5e908c50f762f4845e87b717a422d43cd8bd211821e5c5e50c350e1e2f2861c86bf01fc67d416f80fe05ba0b6c07f02d905ce03f817286631894268400b8786002a11fc081047d0c9600487a2861f180c8814309868a437a182c04921a50b7e0048da285bb00246cf427b8012366a13cc0091b3109de0048d8c846300246c4422d801236120fbc0091b0107ce0048d7c82eb00246ba4171801235c20b0c0091ad9056e0048d7882b3494403040b38942181430c40a5a34a028638d86d4801b418c15490028017005c2ed85cf00163bd41ed400b802e189c311800d06420c6c05f800b24d245440c882890b460f7452080a102b61aca050c017001a188c19080bf0636002c8a882890b4629041ee862502b2005c006923902c1002e00680a50016028400b92390c4a2ddc1038045145e01c44d481f307ba290469c81fd10923b32050c0a50d66005c00680a08017029435980170c46003419081b12472189c31285cf0bb20644059800b1a82233c4828175027e11ec2878d0e8167002490180b2814b005c0069239040e02940228a2f00e205c40f9c045002e188c19080bf01760c6c51786270b460eec14482de82e30c941ee40a5802e003491c8e59001a189c00b8191014a48e431183210362081c05f831b0c4a3b742b881f30b4614441448171112a08bc42e41718b9e1764482817502e204fc23d41759d2a05ec6ed41718c4a188c5ec822f1496290c0aac4ed1475029600b80a1a472002a006c0170c4e171c2ed85cf0c46003416681b1063a0294050926922a206441448131120a04e430e815502c3002c72c41558c4a2344423856b11a5028605285cf0bb600341668155014205820adc6250c46056c1ef862302ae23ac47188e882c3189c0c88131120a31d20adcd4122a6160469c415581ba173c2ed82cd0c4e05548de91c082ab005c0d880dd00fa030402285db0bae094403881d902420e1c01740a18c4e064405285cf0bb6003416680a11c8e39ac6da83f91cca144428283e502b622fa050c627002e064405286230b9e176c00682cd03620c7431281550142058474a40a18c4e064431280a102c312f43b9815b82622412050c0bd0c463bb42be80a11bb505668a9857b02c1055600b85cf0bb6003416681b1014a03740608edd0ae210440f940a5801a081a050c5a302f60a243ba8766801b0a9c00b807b0c4e0cb49399199014200340aa925324d245440c8824102b202920aac2a7001a005c311832d063a02dc05d92730c4e176c2eb85d902aa056c02290d500e204f40ec818f01fa00bc04e835f07e9056e00b832d0c4e06440acc13d120a43320aac2a7001a005c19680091b0a480c05980090c4a26a486a821b1b0102ce0048d7d0d66189c31281911ada) (ReplayFast.packedGroup 6 0x39c7be4bf981f244c25f7c05b243d2fa602b802e97c718442f14bbf81722c56107801f00e129de2d7828493fb06b4079812e870b10341c24893833646ac08d4673835e0c622dec6730ec21c4c334857b0ae616f4318488381b6027a42ac4e5013206522bec57d0bd717ac4938561161517ae2b5855d123d15f658e89250aca2c2204bc6010c0e15f42f582eb05ce0ba442a888313fa21d404b89de91070b9c17582e50b8a173c43588671539215630086070afa17ac17282eb05ce0ba442a86050c0617142e78883153221ac53284ed0606484c3ae8761244a48c433a862b09c6139426c8a97152a29dc54d488385d20b9c17582d91106224c429488385b20bac173809710f20cdc144887d0aaa20ea42acaa913d6025c44045eb8afa181c30085eb162a0bd417988551106228c04b8a0e962b1804303857d0bd627f45488883150927f616c84b502920ccc0d8832090ab17ac2be86070c020bd442a8097179e225a42ac2f305ea2efc5ec8854910717ac16c857d0c0e18044fe82f505e6220c42a889386660c8405b81af0362063c0c6814509ca011404f488393fa0bd42f582d90c0615f45f486070c0a180404b889309da220c41f821303fa41a24fec5eb05b2180c2be8be90c0a2a0444889fd10d20bdc4e9833705122a342aa890e93fb13b419982f924261d743b09225246219d458a48918b8a2e3a2f5c6070c0a18042e285cf112217ac17882ed10d22a04531830113fa2a1427692130eba1d8491292310cea18ac58ac4e309ca136453f8a7d14ee2a0a4fec5eb05da0bc45ec88688bd718042be889114f217ac4fe8b9c8bd70bd444586051732180c5f485eb0b8a173c2768be30c621d743b09225246219d458a862a97c716245d14b1589c6139426c8b97172a2e6c53bc42b08fe112485883e30a1127f64fe8a7894df2fe427686f9217218c24fec2f517b2222a433c4df0c5515f6300857d10ce224407f86070c0a17142e789fd1502298c53c830105e221a4085862b14fe137c58a8a8493fb15f443380ff0c0a17ac2e285cf05ea0bb44458b9902162e5c315842b09b2137c5cd8b9d09d22fe423f86f90e0611a2448cba905da2a42433c57d14de03fc302860105b2219c085833717b2436425b8891051227f453b8bbf17fe2a441798a0e977f2a141798a0294ef27fc1798a8093fb29fc17989fc912329dc448855317662eb45ff8bae94ef306c2a98bbe91232f8c5e98bff17f5219e16c857d01fe18143008a7705ea224c4518bcf112e2ffc4338890979f0b645344a7785b215f407f86050c022a445408a6b14fe2ffc5348a8494d70b64433457d98260b642be8867895e43622becc1305b20b9c17580ff0c0e1814300857d110221c4433886f06062c5443a8a69896a43622beca6f18260b6417482e701fe181c302860106660cdc17c8321017e2f645e7828918da15f45348a77162a29aa2bec6010c0a0b9c17482f9179e0a642be4bcf93be276c4ec8b1513d515f617c86070c0a180430182890b4a084c2be8ae70aaa24622bec5eb18da2f3c2be851b17dd31b65808c5d8aaa24725f7cb1516352f3e56d8acf15ae245c2768bce8afb10ac2be873d0df21d745fc8b0517de2c02609c2e705d60b9407f86070c0a1804532886b15522a64181810b152e2c545ec8a9c981722441788b9697ff2c5417c833297f310ac23f844a97df16043194bcf83fa16048374b1588562fba537c6070c0a18043018a6f179d2b8e33a876094df0b9c17580ff162a2b8c43c8a6f02160c0c569842b17b22bf45f7c47f2426112c5edc6fd0ebd2f6625a8bec979f180c54482f505da226c5d082d917b2180c3028bdf0c02304407f85eb02160ccc5e782f90856112c37c90b917b618d25ecc60308fa2f645448bf705ea226c5f6c4df0a292fa6303860115120bd417982ed1136281c5d0809785b20ccc19b8287064206bc0d8818d0292051404b84b700e12f6e3028bdf0c02304427884ed17da2fdc269c4d30a212f665ed8c0f091a121c5e78bdf221a2f625edc47d0c0a2f7c23f8bcf17b6042c5ec4bdb8ba611742718bd995120bd444d4bd189b60f6a5e4c60707952f0621c84c8971f173c3154b8da1fa0d3c2244b8b88660f6a5c3c2d9070d0e161a2839a86f70dec010838496f701441f78b77867e0df25bac4d5086611725b4c42b16bb48942244b5988660f325aac61305952d1e1b78b4188620f7259dc36f07bd0d062ee850f21fa015c1a0837c967310c422e4b358c26049c1654b278a3e43f2538d22509da297e39085089497184c093849b08f529261b790fc948714840174a418e92185a51dc4d7145f179c3154a098a42147c01749f3886611824e6c10b08b91fd614485ba8f8b1f1417387f49393192c38949c7851216da4d4c1c90479259638889358e96185a261c42d0985241e00e81ec8127139404980c100fa0642482c33d07720e6239fc1b70e7e022247dc051013923ae47d81a111d523ee47d8ff70352407a47dc1a7034606ac7fc48eb834a068c80348e981a203140678fc291c700ec02d80c711c201cc522866691c3060404448d58bce07c2469c4df0329233e022809c919b06b4079816c915712cc28948a981121cfc0dc489d834e0aa408a488f819600fc1f4808c846b090c0e1823490bb14f42a0c5410bc5212627085e90c55211e271862a908b)))) (q (q (ReplayFast.packedGroup 6 0x26ea4b5c35706aa25aa727c5490abe157465e4c1b996a306c65746d780661b5a467c0d9119d392e21984c89c8f178c1a18e438a4a00ba720cb0b05ce301a1e7c33b07c60f3a36bc0c50dad010e02183a70a520d6a41cc8391c82214c0f088609c8307740ef8876907320e442581e31075026e1268051013538f627281949c730cb42dd46598cb218c23a0c03b0e8138d60f6845a9c5f0a9c339473f80760604063873e9c5706040bc8fa89c4f0f841be445588aa18aa712cb7506f93886178827e9c3b060470e401980f2071400c4e1d818e022a70cc61305a1385601d817f02051a4633f86908e8306043a047398076031c39c47338e660182708c2490119383e27b863f0d15194632884229c13081c3154e058be2185a6ffc655089137ee067821d04be1a045f7865b000a01826fbc65b00c137ce16f862a9bdf07143644de784ca47223fcc2190ff1378e0cd81bc9bc346b41184ddd801609ea6edc21920a5375628e850e9ba3138459c473983021ce26e6ca450229372e1f9862a9b8f17b43184893855209ac4494dc381320ff2687c1a11a1d370626a862a8e73022c39c81029b7b18041e54db987c20e0a6dac03900c60d6c2e3865c9b6310ac88b4da985120cda16ac60705aa0f2a6d3c5c706b1366630091029b2b18d46c6c6d50ec1362626c862a9b0b40ec1108f5c9afb087410c90469aeb007c1064d6d89b20652375c41f0dd61bc26a0d0e307352dde208839a87af0cfc1eb4a7381ca05fc0af48378c1a133a41ad123041920ce02d81a9245520c61a685e290270994104480181ee11dc09747f381b201c23f8c2ed15191f8e1768a728fb7103c1a683d88e2719a438947d98b2e1f3e30484cc8f3b181c88146cf89561b3a395c4df0a2116fe3068313099516f627585bd0b8216fc2b9872b0c6116f627585bd0f0d1e460c8818f009a027a3c7c51d21f91e2e28790fd00ae2dda3c3c4eb097d1e0e04c82568f030d8c1b9802e82a700740a940a380a2028a049d05b20c615c4835400d8ede19dc0c9800d01260f2c3c08621105a15543cc47818f2e20ac2ac8832812700343b786770326024c3cb882b0ab2156c419881b1029024e00680930c4315ac2a8878e812700340c980bd01261e643c786050c02154c3c385a70f3a1e142c086210fe61e2a049c1930ada1554416881b102500363c1876f0cee064c04980bd01761f3c3018609064200343c087db106e0c0c3ec88308f0302f42b587810f3a0c0c3c887d98b4615ec847400d804a083405e808301021f6441a800d060641e441785a30ae2423a3e7c7830ede19dc3e787830fc615ac173877e8fc7064c1e587f10f071dbc33b87fd03261e0c2b6856b0fc6200440dc4b721b11fde25783868f43206c032476f8ede1fdc3d047f389da4272298c6090a611fb61248fbc8f8f13640c847c38c060f2a3b7c2e90edd1eee2c5867108911ebe338858a8f5713941fc42a5894611ea0c9cda701260b646cf8da9054a064c3b7c2e70f3d064e3d5819300fa006c040802503e209620c9c76f004a0834196807d00fe179c3158193031a1ebc3e3419381fe35d42f98d85032613643dd8d890f851eee30b8749244a0b9c3dd910b0f811f3e17387c88f5f36346a082e31b291dbe03e808104ad1d4625383da8cef01f4040828904ad0a9616c8d9f0f9e36a43d082a51ada1dba152cd851b321fcc0ed8d7d01fe1ebc14b82a50cee1d443f687829b530ba43fb419380fa01fc271810b03251fde17987ae8fdb42dc2b784870fc615643f6838f0fed365603e807f1b2a35026c6c0811b1a36a40bd817f1fcd36a66c6807d01023e140bc8faa9b4f02ec04186230642005a6d1c3c9097d126624c86052205118e041807f09aa118a6cfc7f11001366e28c822f079215d2231c43308c5366603e808104b136566ca82a91fb63fd40c08f989b2b01f403f90091fba06047d04d9191aa09626c6c07d010201fc7d1900b03023f7a6c0c259003600940f84d618aca15743cb4d4180fa01fc3f4c7e91a823fa40bf8fac8fd3358480647c385ce1f0a049c0930fd235d617587c785ce1daa3dbc08300fe10e423142e18066018c926830a8127360401180bb1aea04bc88687e9017a01f403f80931b0a064426c82e08f570b9c3d542e185ce1eec3db87c30f8212343e38083010201fc1e4907f05c240826c4c48d05ce1eea6c2c07d00fe137c0c84d818fd2008c05d8d75025e01f403f818d026635e43f8c2e70f991fa601180bb025e35b43b78d751b0204cc3f48d7910011fa66b6876f004602ec6c080ff025e44343f487cf00fa01fc2f9819109b2137c3f887f3085a123488f4d819ada1dbc6bec07d00fe06323efc7df05da1eba6bcc605070d35d603e807f026a06326b8c605094a0e1a6b6c2f50f5d35867f081811f4935060bc817b1f1534fe0bf8fb09a7b073c1074d39a54634d689d81149a63014404f497f931e25fc1a9896c9a5f07540eb85e29a3f01e412e922a9a33071c1074d0f81ce2fba5e0c3d9182e135c5e04cfb80f6101c3404cdd84d606ac8dc4cd18a0213ea667c0db049a027a63ac1af02d931ce208839e98db158c2ae8cba983715442ab854b19651d663ac87468a5714642954c1387ca0f8c7c64bff882213323f2c7e51fae10247e942358ae208d23f2c4010fc9022692680888e0301043804bfb81c6) (ReplayFast.packedGroup 6 0x122c53890f8a2570d4420b848b221f443c92046fd8e221bf49204fe18bee13b47f0512785b236f288fc4b720f143062768ee48b830f2486085c10ae6445e2bb886aa1f71e0487e50ed80ae44d41be4d4d8af23532875c35121f1437e21c9020a1a7166c2da50d18b3243fa866c51d08b5432621683c909160d4420b844907d6192e32586fe939327241f54e19824e3862851c01f005a0df25f1c5e70a3a2f8a4b2c3c912c93f6e85185570ab225b250cca191fb5428e647856f1321324e67f849119252e065c0848b16a53f9e14b85f30555326664c8c3c9bff37fc30b4e9d957a2c4c2ad892699fb33f455e8b0309162b6267eccfd1d3a12445564cfd9566123c5674c99892230825afcb5f091e2d32645c5591fcd32263f981448913122464c8c892145122624490cd219112266718cfd0912322a866c483091e325a864ccab09023472851cceb090a3242850c5ed0be617bc5c44fd587923f524e8c2ef13a1427e4ed82ef1531423e56e8af909d22baa56ec4ed09d62b72842d0850ad215ac4895085924a15bc55d50358ad615645885031a06242842839034a063140c2809030a06740cc84f85052145297e1e48a5ea0ff0dd419f83d88b7b0f242de507985b2436252fc4e914be42c2837c4e3021612b41ef50478216065281dc4ed189140ae2e9844f220540862a3901f88220e62808d0e103d9284e17982ed14253c962178f24a01b0cfc8674a1785da285a805c301242540260f181e111fd3f6e7ed8aa6a00f184429285e2a007078c0f089089ff313c42758d1c9cf7138c73d4ff78ac6255a47ec1e311f93fd60ef89289fdb07744d74fe9895a1172723c6111c8d3ea602b8053079938d61e290cf081e271c1a648579f522792429c85710a523d60f181e111e9214e71a885290af0bb417a885690c30bd44304a5785e6295a7f3caa105de278a7f2cf9907893f867a6863094330bb450c4fd79fae2a727efc5890bea18c27eec2970e7a290250cc2f314313f6e17789e89faf0bbc4ef4fd595360bbc4ee4fd39fa60bb41798a1a9fa727ac1778aa89f8713742864fbd83c2242a773c6031dcd3ec6276863090ef0bdc43b4fad851e16e2521c45f0a1e0ddc5214fab952615bc4884fa985de2a8a7d2c613024e11ea7aecf5d155121ae30084cc90af0bcc42b485390a60bbc43548318962440a1a5c34b10613e86241848d1a290d36016802106993e6605c8f989c6b0bc471a486185e6218250bc2f3142d3e661478e9a9c6b0bdc4ea434d869a0cfc71a4f5d8b122a827a6c5770b693d2e7f28fed02f63e5a7a3c2ed11593d0e30684ca9e7f351c23f8d229e77105c1f54f3986ae43da79ac345081a0f62798c5df21f9232624188c88edb0bd4173876c8ed31da417587ac9e5f188c30585e29e5315bc2ab89b49d233a4417a92669e4f0bac4364f2589e212fa791c55d0ac62aea45cc55d0ac622e2790c0bf063d3a567908e94926b17b449a4f2185da0b9c5c94f1f85ce2e9278ec029047d297e9188a5e9e3711f45c34f1185ca2a22784ca8505ca2a72782c2e717a93c0e17682e717392e9e1738ba697530b9c5d44eff85da0b9c5cd4bf585ce2fd277dca8305ca2a6a621c2ed18853bde1b58dc29deb139438c4ef18bf20c04319487385d621ca393c6710e4d075e0eb81c90a1d25962f6848d12ca1e1a776c87905e22a82775c36b0f1d3b8e1a7878e9d7f3b8c75f4ee785b20f2a772c5f50b0218c2771c2f505da22c276fd083205614148424edd8af6162465d4ed98af616246a54ed589d613b46704c89890e12446444787885a1e1a769c43d0bc53b3625b91029d9300840f84e9b881e16da3a2c745029929fe53f82e705da2e5a53fca7f05ca2a5a660c2e515211d663ac86169807300c74d4cb99972330275fc88105e22aa275dc8ed0202342275cc68d0e593a5e4458e969d6f0b9c5f24eb1951a0bac43e4ead81da044264cc48b091a11fc64c48979d5a0bd417388969d5b2a14175887498070bd4601488b85da0bd4173888a9d4f2a1c17588769d2f21a474b4ea5891a11fc574486985e20b944344ea185b63c5a74ec48b091a2af274dca8b05d621ea74bc86b05d629e274aca9305ca29ea748c86d05d629ea399c0cd0e651bae06886ea9153031c4544715833e1c52412c1a310491cd606887349d1b103c5e04741818e1d0253bc0d714ed337602e8cdc9d1303340dc4a6f8bee29ba668c40319a11c3e10f870e9cdb17c47364e1581ca3852708c03d1c21006602e80188b7b15ec2de4c6d8a9631b2398c0cb0e61238601d88e08eb7032c3ad46b384ce1aca355c0d50d551a9606986a48d4700cc351475189b61d421e7c401079d026e06d809a9c3b00ec70e4dc389ca370a741c2d90fed01ce02d80728617031418541738c4a05cc0159163017e305c0d780168fe701143f94e7f85b235c273dc10b079939e620d85088fbb0bb417387dc906f0c4c41b4e75805200740f84e71a276018a3a2c745029d204e0e288129817014c08848a798160b9417588a69cdb120c215846a9c570bd417b89e89a7f38ac69f90109cd7136c22e4e698bf617c42fb8d629ca7157c7294e658c2618441ce4e638abe154c2b48d569cc332e465f8579198932e62c0857b1971397672e85510ad625d272ec97b0aaa32f272cc0dd052939567298cb50ad625ca729c56d0ad2)) (q (ReplayFast.packedGroup 6 0x1a568d9828e84f302e414741098032042434a828904f2095c0f4823e8d2b138c34a477b869a305a118d1510ef609141184731807e1cc234ac5e70c56175c47c869508b5042600c85e716f604243158695051245e234ac191032a330434a4e358bbe072c89a41098fea04226f5c1af226104262728b7b1bd604240f6802d0a420df487e4deb89b213945bd8019031a241c89880bf0b6a169c3c78de180ae1c8a483c029120d2ece02b90fc96f700642f38b7b0c56175c22d88f98322065403f8cc101da23e402a8017067e00ba5d1cba31766123c5e64ba3891a475a501c2f314052dee00c85b51baa139426c850f08be147c87a837d0b4e02fc02a919094bb2bdc1738bf28d7f045c192c00f0d010a0e071811684f30a2412d41b7819a06da00ccba30bce0064271862b0fe6081c71c85e709c618ac00b83c3064900665d1801904f2139422f80511eb909e66ea87f30bce18ac2eb820703ee116c5bd8017065a09dc13c818f02660504897427996f6005c8ac8cc121ea026411e8de080332e8c3f985e70032137c43382790bae43f200cc04f17461fcc00c827909ca0df4016827b8fea07b213ccb7b0bce18ac1038e39002d00663f985e70032062c0c4862b040e173c2ec8141228a0b7c23d848880331e3c5d187f3003213943fa8a5c8033498c02783230b52179c315862504f2081c1188171008247d40f6824101320a2471a8277002e09ec12e9219067608b40c78deb22b20a0c07080190d7d47d60c78cc1805a00a4312913122b202fc5d4d211002d29760278a5d013d2d7e5d482ed19812d265af8491169146f608291bca3e70b2409d82d0a3df189443351ed841e468a8f4c189029d479e3128a2ea357179c5cd4d0b9742155c5c94ba39746013c8d58d0b03da148487e4a5d81b629728d5d1ab174547965bb85b89747342c22f4b9b8c4a36220b4c44109b2461426483d902d2438a5cbc16709912a761738a9c952f2a5c1738b9717262e745cd8ba321922e525a4cb49169a12345a951e1920623da511c5591445477e30891af0bc5477617e8b248c6317b430b87472172469c31851db97fa13b45f24fab85ce3eaa4beccbf0ab225f28d6d21110cd3da649d895505f625a2324d1ad0c9224b26becf691eb635f481c51d9886646128ebc4911759473e56782e71799472616680f70bc526b692089aca38f02dc18e4a5da36616da481ca5d0ade240a84dd09b2131342e68585bb01b60a3a8e2c6131da5240e2ab890294bb29742ad8908943b287c2468a1ca3870b9c4ea51af853a46ba8e0ca2714a6122c51b4a0385ce280a8dfd1290c5546f68db82daa377005c31551b78242051a8d9c0b90b4d469e21c91849ed3469c7b451af853e00ba8d6c301060624f2685cd0b235709442dd5129a252005a85ec5ed217919662f686589bf701746fd4ed59bba18aa677ced519dd3d761be851f0a1d342e02880991a152a8e7ae8aa2a137426c317908aa34f088c10b8f629a17179c28785d70a3e342a8c4c5e70b4e08fc05f840f005a0c7400b8d0b908e0df2665c165165b04140c646338c2610f414f85e28c6318cc59686309927324c17282ed121d324e8c4891098632ef41738abc957f155c48949cf957e273c665855b1ac52afe61882ed157e15bc4944c7b9a1631ec6494c25984a0bb467e4b2f8246051a596cef105fa2cbc2758b2c9e0b3c1456c51a38c26446a8cdd19b17ad326604c87aa98cb049c1634c459ee21b5c7e74b818bc20b22595c2fd06022caa5b1cb8116c530966128c2f188a122c6324c259932123c2468c249a17332c685848b1aa531ee247848d195930c663d8c710aae30c2677cce309e233ba7b4d05d1afa3da28d0c2a106852e9e5d382ed05ca2a3a5d3cba7154d2cf65cb83031679466e1738ada97532ea4554519989be1c628cbc0ef01e2178a2fcc5ed0bf1465678f856b2311464e2718194a30f461c82e82211ed14646898818ca2a7181c8a9518589b21182895c2ed20762e7254dc41723092a5e54e8a9315362a5454b84eb2255463e17e890e9a4f17bc693518d85ce30628c5c2e712a54626173893ca30f087c1148f62a30b0d4424590a4a307183c2a351818bda17c4695517d8b5e19428bac0b7063d45ce19e839ca2e32c742af8abca2df14642b9516d8a9a357a8b5c5630aca15744bc4d11885a10ac6885169896a0c3a8b3c75f1de12db624e85148a5714ac92045f98bee17e45b649ab8ace26aa047d1d3011d459630188309c87121c67245238a46390a8b0c36907e9457e9128fe08eb317b43ac4935a42624d43af4a33890e1234519490b8aca24a4179890aa2af0a5c2fc868c9fbb473420f4727885a1c9a499c56512653f5e2a5856513611c9e2f98fdc8b1717fc14b858a8a571c9c2954f258466187427b4ed987923c92509ca131fad353676c8d4d1aa123f60f088fca2ab0a5c2ff868c9feb296c1798b0c9f7b3ef41798ff49f7b3ef44f54add88fe3ce20aac15505e62b728a9c2d70795452e27584ed1a2105562758154a293042c257845ca07713ac81d51458266063a8a1c36920dd0d2e207834b182d1c4e3898572a2832ad41768c2687d70f241f54a1786aa2aaa42bca1710ad284650882f31529130637e84c0a27321141d05135a1fa44ce02b81eca1f312dc6cc50bda17a185a7f0c75d1fc110ee21d85e294e3) (q (ReplayFast.packedGroup 6 0x2e062e98b80968b31c45d0830316893f8e06280649f5f067406a867a9f4f13841ef4db39f4e39140c08db29f4f05fc0bc8db6936b26d40bf81791f5d26d67d38181201d24267c98fe302f63faa2a4c9b5222226ec4e585491385078e4dd892703c62422585c1dd03be2c2a4dad119223626e42a889b4a237152c2ae89c0a23315642b2856b1aa940460249010a22344446ad85551aad44462a785611abd43b62b38d5aa0ff00dc83f50df845201a286ec03700c5064e1698192a1b7039c08b486da4ce21b2697cd2f0479420625d816ea0ff088c03050778066018a735ce6b037941c607b812ea09b00748264a0b85ce282a53bc263227e29da826c02b06fd411e016802b234118ee31d866ea08b012487e81f08e530354394503f9cea04ba819d03120653fa60e7820c9fcb3514680848d1aad3f56206834507413f3e093814c8cab43dc32a8e049f8b0e548d791a29f8310042104935890e24d27d5c6251f33136438c468f86220cba325c47f0d1e192c87b4e69890639a2405c059101518c601a80e502f203340af863100c5010e1f180429ee306a423382829ebb140c0cf8e889e77068408b4f31888e0d62725c4d51c953b5606780649da719840314e9d82da13224e6c4e313993a6e271810b1fd111a621584689cd747540314e69a22a2da43a44e19a362018a708c36f0f1d3826697823e9be7150c1074a7784c629da693c4e32291343e27091609a17188c517486985da21a2470c0c91c21031e06388e0971713545c546d384de1b4a449c05d1125193602d864c988b066c1414c25875200e40314b638d5a1984030800704052d2603b8d0e964f01248894287850e0302558c05506f92a762548e6a952f166c0604a95862a0302531c4a90a29142e0da850a942313ac88849cf8172168a481c0bf0b450fee03e808307f5215e8d791c48f57147c1b390fc8f173d7422f4631a2fe1972084cb4916c5006600c834d021110de219843722610d36085919283d314840f4850e83af075c11f4109869a00640848dd503d22e4c084878f0c620d941a680190f56020c6ea81e903d600bc665923b24f918c6084878f069a37540f587228213042474e82e710ad04261a681090c6232642dc8e9b0b4d042631884e500320ff41a680190c621e2c08484e50bce284418284e5097212246f948d397621ede1738ab08f1713942f38a9511f218aa084c631069a00643c581e9172618c4272801907fa0064084834d0c621e2c2f381eb06ca346418284e51c120b6c0c88a9d00fe46ba3c5c4e5069a042400c85e704b2096c54a8d3d05160ddc038878703aa2a7470446318032179c318878b10ce234c0c8912f0c4a04146f580bf078a005a3c5c019069a18c4612878b03d2179c25c84890f6e095c1828df28f6f494c5c9478b8c62488c00c8109069a18c461281e903d609040bb878b21fa177c2e8851f1206095c1828d19153a446c18d8b27139e1edc0b4802e939f273c5318a96953b0b6c54e81909207494c8f2478b821200641a68631184a07ac2f3852d0f16240c12b83051a323b52481d253231216e2318c34d048200640bb84df120618c425c84891f9e30940f48b93060a3dc4622856f0d4518c6481810909be13641a68d0b03d6273c54b8d271a321c8c3188f31234518c67a68cc10c61349e26c90ed219d342e1a68019184b1e1c5bdc5210a1d298e17682e50602298a593cfc720be3dac11086d69207240c593834d0032240c54a81e903d6042426f8b7b09722e4c18291bd17a3438c5cac5a70b692e4e11f825696f7042400c834d12062a5416d8b7b21f91dee3bd8cfc96f717742ef8fa5028234640c68a9da486386254ac25908b6148411f443b8c2610ea481c90300421c8a481c34d0032240a50cce691a4d240e1be801f03d61e1e11f82588dfb1bf43c3477b85ce2e8a1a6c1091432240c3bd847d16f600642f3834d10ce23e42ec8bd09447156461449d385ca274a481c1090ef62dec00c904718491dee481878f0bce1dec5bd8019142323e443349038bce1dec08480191206436c86e83651f3246b2481c5e70ef647bc481423184ee08c40b0490382123f945bd81090bce46fc50885b690af303c5de855b12a51dee7e0877b0212240c3c7834f06ea288c8ec8a1910ae0bbc88a87472172475c17e82e72232277c27589dc90af44543a488572385240e08489031431288e7cc907e942345748dd48579446215c50882f31fa9288e3428a23153a1a141738a951e762a4a511cb95173a3cec5c947ed8c1e3b4a3bdc34d021228622a0d0710fda40fa1a6c77b16f60064481908107f23754840878f06ee07b40e38e3506ca14742f3834d1f56189486f85409207240c08482ef1a15240e4818a2323c10d361a68e9b182d3ede7db90771f8a091c8264fc182123f4a7dbcfb7048609247e04fb79f6e091482249ed86020bf44f651c3a38627e28ebc2ed13a546ce1738b98a1db147c3c550df8ba6437a7d5d18306111dee3bd8b7b23cd342e7d58d0a8ef70424876827916f600643bd83f8a2b315bc2ab89c4a1db04248ae827921da005c5bd8a2ea26b460c1cc512f8c5648bc0c850ed869a0f62840c78f21da37524e8c2ed13a12dee5bd85ba9c7342047e38249209d33067ed848d091e32a42ac897096f7042427284e316f616d434a90ed0f1d2dee6ea81090b6a) (ReplayFast.packedGroup 6 0x20541dd83bd071e0b6c7518f0d1e2e3b04294821b131e26ec241899a9047150c2da481d8bca17a46718999105a347240ac5c50b9a172c88d82cd035e1ff609e80fc854b0a2c00e87a50b6a01c401580230b8a172c20883a10182049415247a58f4a36723eac2ed15691e963d28d7b05122014153828b01c216a43ea80eb01da35cc6bb81a1022a1a2c31e87fc900b179416d8d8e8ffb04143fe80d5084e141c6d081411b1d1ff6015801d0bce17a41f08383013a365c1f48d6a8fab0a2414585a91ade35ec06a86290a22369435585050de21bcc8d48619033e00740dc81790ffa395c6c780f30fa91ff62f38e750bca0b6c153812100e6386c6b98ca7028604048148e3b0ff7120c58147c987ca060474347c19a7a346412c47b38f661f243d283a31b3a3cac60787a70f8209623e4c3af0f911f7e20586b48f931e943d98d9c8f8f00b40108d908f671e941d1828b00e2012c79587a507563cf40a18f128f4b0e9c1d187a50fe61e9c1da8d968f4f014446b47a5874618a42f385e90f4e0dec3d283f904b20cfc3d983808f83235c3d9c01f047d1e9e1da83b11b2e3cb40a18f0c8f4b18a42f385e906f6015c1fc833f07011e7e06890dd184a3aa23cbc7970442086c7ad4797a072089c7b1478d896a440a3c4c7e910bd1e1681182211ea51dde113821b1ea91dce1818d948e2703e40b646778e2640dc33b8713206e3d623b8c30123b91dbe5b28bd705f6311a3b3cbe716de0bec6284765922223d44b04713844a089c10d8f608cef087c7ab462185e20b9444643fb98520bb455b419397b64902013c0dd0f51003600687df001a0b9417387b2801b4024006401b89be0b0a006c7130f1a1dbc3c48773001a19dc00d8027010f0ee43c740278f1e064c04384bb0106009c011807f07760e3c22183fb02ba05341608be287f7184428e80bd0a8e16fc2d140878176008c1dd838f025e053200dc7130c421e5c2ac882a801b009400d87730f1212b41b7876516760f043b3878f027a177c8f6800c80371dc404387130ad6006c01281ed0c421e9c3c240878ee20fec33b881506de41bc04387768f1302d403e8081052a095a3b9c7130ee220542b587848ee31c4c2b785690f2d1d962568b47167519de03e8023003601fc3b2876b02221f1c3e0871305da0bcc40287a50cee1e223b5c4630eca1f0408587728ecf116c82283c08ecb01f403f818d0eca1d9c3b582f10f3d1d9e3b882f500fa01fc0c687668ee301f403f818d05da0bd43b8476580fa01fc0c6876510461f223b2c71300fa01fc0c6856b0ec91e9e1b790cc810f1e9c3fe808710391e7e3d9867705ee1e7a043c08300fa020403f80871f7e3e8c1e481570ff5242669f89088ecf19dc17987668ee70bd43b94b3b86de02f4013878f07410fee270837507f5208e17a87768f13208c2b587889053136c2538b3a8f1b35043c6856b105135066b087139a82367a25fc3c90e2612fa771cee321ed350605e80270046006c01291551a8202cc1d05155817a009c8a48399220b180c882477f84ce19323b2c77f05ea1d928a4c6031d9940de1108229044e40da417cf810a523e323fec7a7105e08bc3fe513f870a0fe2897c02d00560a82217c42f079245543968572a1a3138c6854d018bce3402814c7991c763114747430ba49a0c2a607c3af076a303c79550098cee1dba50bca17158d3fb607181a9022d3ade06880cf1df908160e082190409345668181e11325341648e8afb03be277a526d0091fda2932680c25103dd0cd619a82da99d703340314ce58bce01240f881c903de1fcc1828256994f179c2f48cf7131a07845674c0f80ae235a5c1c1c116db097c1014b1387de0e0a462c5e70bca231446f4abd81a23092530c3e102a525b602586e091af179c2f486e0918b179c2f488c5091a235a40bc6290a191e6623e86290bca1e6440b896d133e1234286899892db20b42f28eb715d120b623e86290bce12342b2850d1a29205e2f285e919ca33aa3ccc47d12da205c3cc848f091a18a428a85e712e226bc1c78fd68f33205c23e896d01fe179c2f2892713760404428882d0a92270c2a6897b157a0e2c2f2879914c216ea416c5e508fa25b4493810110a21e6407f85e7071e25ec7298b831395205e23e8b6d12da153c2b285670ac2205c07f85e5181e16ec1c7882d162604044738abd071629863148a60981f179c2f2838f0a912af62e285cb024a11ea45dcb1305ce303a40bc0ff0bca2af440b8cbd198e040445d8b838c5217940ca87f3029e051c093812505b616d486885ba96db11f44b686290bce17945b6848f091614546a34b6d8bce17946538cb50bca179c23e86290b960e3c6ab8b6d1a8e3e941098b8303fa3b4428185012051329e4b6848d0ab211f431485e70bca17a4653838f0a1a3f92653c6290bce1454653496d8bce17942f4896d1a0a340c2ac856f1a0134162f285e90a9e15942b38d05071e32424b6c5e70bca17a44c789930ac6152c4b6838f132134062f385e9191a0e3c6804ce58bce17a46728565131529de06b8a76a237184416848478bd2211a38ec01f0e39215e42b802e9c8f46bc72341bb8a0a06ea88cc059019e09741194dc18bd218946e0511189d6371a6d1cba9067e005a525c43114951aa62178da289e71aa48f585c30d8213ca807c0ed01e213227f5c629031d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202c2e181e70a5238c471f8697080e38ca0f2c0cd023e0a8c0e1815900be050401b82410d6e37f413387b321ba089c32d865d23e2170c91f82e703c91ade066811f051217940ac82db054e00dc628807285470a242f2815905b6017c09d8141054e0b84126811f006e388c6f88e77194e01ca02fc2890bca056416d82a705c2093408f803700be04642f487a71626051c3e381890546089c3e442a385c2017c2f2828902b2047c12682db0f4e2c4c0a385e902321f1c0c482a70482070c15180cd0d6d0a8e7408e170546391235bc2e100be17941448159023e093416d87a71626051c2f481190f8e062415380370d6e38b472d82270db51ade08f81c305c2017c2f2828902b2051c2f481190f8e062416d82a704821adc71d8e6705470a8c29946b7823e070c170805f028e17a408c87c7031200dc12087331c261acc35b91b1181d1cce0ce82e100be051c2f481190f8e05dc08f803717ae089c3994bd7833a047c14485e502b20b6c153803709fe1e94628811a96270a9c09982b91bca37c46fe8ded019a099c3fc47a7851217940ac82db054e0b84126811f00be18a407f814705722c4c7478ee91d9e033413287f88eff01e43bf42a38d06472c3594159823e089c73e80cd023e0b841268edb038600dc145824100c2197433285c30c7a079c0f287a717ae05dc15181891cae0664176815885470a8c6fc47a78b520f842948f0d0d2e3c3c789840108420e8c3d34bd791f614a478640678f66019a3e4ce511c4639dc06686da85c3047c01b82890f662f5c06880630cb629141708dc90bca0b6c3e482a71b56347409d8db700e636ba68ec7c91b5618a46eb8b138f3214543d247c98bca0b6c1538629028204cc6eb8daf0a2a351c6db42e197ae03443d9811f006e018c32e91d30232090417086a3111e0f841f28d1d05121ecc12086a302ee2f5c068811f006e018c32e91d3111e0b8432d8a45023218a42f285e905b60a9c3e48b130222050409980550a2a3a147968e311a8f1e9469fc19b02352c4e3d982410d4605dc5eb80d105c20f941f0811f006e018c32e91d3111e046431485cb1c022c4c70147c982ee0f8431485cb03021f245898e849a3b05dc31485cb1e1a3c3c589c33f16252f5e3d9811f023217a414482411a3a34fc088802100aa351c06282e107c218a42e58b1317ad36064b08d6185da247a6a3c5e71b9e089c29489611a830bc44254d3f82ee1a8c6e94d1d9c0e1ecc1208dd30d4606047454d15a2f6196c92d4ce3881e0f62643c0c505c12f5e79983e71e552c4e1ec90cf017e3a723e3c04d02211a5e02885e70bd21a5a0afc6ef13020f4208fc289023e03340628e6f21aa36da08fc7b3023e179c2f482890482057c7578f2b21aa092c02b8dd30f8e36e4170415f823e04642f4824102be2c4c5eb8e851b9e1a8c0bb8181181638025ebc24b0f8e179c2f4824100ae0e0c1f08bd705c236da5ebc5e700ae07c40e385e904961f1c1c183e1023209042d48bd718160b846d58035190d2f5e12081770d4636fc5eb86f1236208840344bd78b522f5a589c5e91cde3aa46dd86a302ee06046f48a6180aa04420afc11f0bce17a41288ea900a2057c34bc33f1625057e08f82511d52014473781190bd216a47558a6100c6001401a8de9022206240bb8e490332338c34b815f097a3ad2530cce30cc9047e14482410072298408f82511d5e0ea4031866504a23abc2d48ce38c7a1aac75a411f84820a2453080390b52047c6e983a9190f018c332863d17af1aac6ec4b6587c63f0208fc11904821ecc01c8b65023e3aba5b2c0390bd2018c351865d02ee06048e98c0b111e381a530c0391cde3a2c86a83a91b6e047e08f888e8f3f18bc64346d992420b9c4a642a584da4a120a9c5e7051649f427e807d1b01047e70c866a8233179c2f282890b5239d4152811f01d603b45eb82db02820a9c08c8eb31c36392473785330d16439431e86611d5e03342f385e90766141c3cf8a61084d04661528b650bd2179c6718153003a00ac1c08629023e17941448bd7028214541d183e105b60a9c07582a501c216a436c90dd0f4a196c3328a450c7a046470b8e370a0e109a671c2a5006e0a242f28bd705b60a9c08f80ed01d62d9468a822719c534562f28bd7023e050415286290bce17a436c8515044e14a44c789bb091a26ba36cc2890bca2f5c16d82a7023e050407680eb054a399c3d98e3b0db24372671ce5f0db638c25ebc11f01d638a40768e570bce39d475182a500be00a431485cb099239f4066814d1a2a3c345eb8ce30cb607045228ec10da214ca68ac02b003a179c2f483b90701338e152811f0bce39d475180ed1cae39f40668077006e01640708bd70cb614d419d90f11e1d20260d090e50d26186408b880902bd329e0668c51a1ca1984607c7b300c5047e0148c0f0b9a172c08f80fd035e171414485e5054a017c0a282db05a2311e6f985b4981f008c93e8bdb882216d25ebc7b321b92d9606880cd1d152d1e08a90e50cc21ecc113806696771794750482d81a20ecc212882b882a018a40acea31bf21fee3cc87a58bca17a43d287fb08fe121c56c47fb8f4a17943fd8ca68f4b179c2f287a5194e120c6a381e113651e962f385e50bd211fc2438d14854b0a2c00e87a500e20a242f38e75004617942f485b5054a1664060811f1046) (ReplayFast.packedGroup 6 0x2d1e1348f9704ba3e1c2a18b46972f06c40974b899fd23e1211bc0dd041e2e24038823701ba0b4c623829497133e24159804b1f1a050c7c983ab1f160124866882f01ba0b4c0368295184e1f6465b82fd17690f46200833b07a12e1620885a08e4b0e8c1d7839b067a3e32009c1a700b60aa400891b9023a47ac00982088023003c00887248d4f1a9c0324b479f222a5c06e8f4f1f223dfc5a38f83041e030c06e8f4f1f223dfc5a38f8303a2074c016819b00b202e46d68dab07360e840f283a308ca3e4c86e8f950a0e196c33091b1148a1c5c30c8267023613ec6f18f8b054e18b41919174968f01e41328219152e1ad206fc27100de037a361c4030d852d167c492191f011afe37886ed23521afa59dc0dd01812cce0ce82610d01099e03c8267237104ee09d8f8896273e4454bc4031f2929e67c482b91f05286e1a18be8941f10147cb49f9839e071c12c49f7838e3e040ed801f00e2074c1dd845b105e36ac6d6802d03a227b47c88f931efe141c28989ae91ff3e147c08f8704a6090c4fb41db9b5636b400f802d03a607444f681cf03b603747c3825311fd27de112890091ff073c7c282431f263e447bf85070a26089447f49ed877a07941cc8959817201c2462c0d100c922a606b85b10849207615c8f88902f35d4038481587460c22409c2b31f1114ce2998f7c900b0eec3d447fb80f237ba339c6731ef91fe60a18f888fa7034c0cf870e8f9310147c8470f8b5a14ec10f87c900f200447c2870f048245423e4c25f00ba1b248e881bf038a090411e8f84854b14ec15287a1800600443d047c180f6100494147b387c23cd23d3c0691e9d07d60fa8f7a8eff3dfc0cf8f948e6704dc7c446b78122065234bca970b6d19b608882e905de29e22d3c98d12b240cc1eac99505fa250a170cb4518220bec5c442cf970a31ac17d8c0885470a8c5a18303173d0a8e18082fd166109365a2830105fa2cca0f2c47308de178a0ecc1d913de27e41818a1a83b327b44fb82fb141d05660ac824704863e7a0accf9b048a3ff2096c12d0c2611ea08cc4d9172d044617682f305ce27e2063c0c71fe60f9c7c840c787d20f8c7c740678eea169a02fc05f00ce35ec06380670222050c09b8de51d1e385c3cc84671d2504460338e7c818f019c09e8e7c80cf017c08c85e50bd20a2c14485a900ce0a9c16d8805018e011c0988071022204fc71483a302ee2cec0cd8f1301aa141c39486a10c7a1094213840107c23cd478740c78512179403382a705b637e412081591b92031c33686190302017c40286290bce3c4c0ec8e2902722cec28a8799102a1ca42328197207d0766063866d0c3219ac8d48181007617942f4819b188a22a4394846509fe2cec1de84b882b30a242f28067054e0b6c6fc805f100a18a414582510fe6011475182c30ff61f4c59d406780be0a24120806702b207644028d9d1ae603540cd81e5028a35bc15988e301c6364c6b5824d1b0e1dfc2018da483cb0564144805f03b220146b98d9d00ce04640f287c104160a8c02988d48547019c144805f03b220143e0820b0f0d07960cd80d50bd21f1c0c481771aee14cc8d4869d037214146d241d980ce07940ec828b0fa6007c022878683cb01240a9415983b2017c09c815883b3019c2e58823042616d47d2811e838716d408fc411023d054e2f383d4823f37cc2a1802d0741019e02f80671b06047c7678ec1027a04dc6f68e1f0f32119c768411f82863b02033c05f00ce047c0a981598276363a0a9c28900be2014091815307fe049c2f285e9048216a46d0881709120e8c6ce80d50a0e10946c786ef0266474c6b780c70ff635ac1288d7e823f019c09881371bf2019c14481310272205c09b8f170c5209043fd8ea321aa092c0ca8dc91db6060406388c50cd647ac19c854f102501ce09e82cc80cf019c02f86290bca0a24120807305b605646b98d6b11c635bc0a08da10a2a36742838da10b963e9408f8da482b317342e282890bca019c03982db05a204f40a1824103b218a40ca85e50bd214540e1850702b236bc6ef81810f32230c24188d882b3141c06a86290a2a172c12085b50822054c0d78fa502b107666eb8e3b11c6382a0e1cdd31c0e238c71b415982b2038c4718db30e2a37620acce0d023f119c40e407380be18a42e285cd05160a2412082cd100a372471488e31bf2011c09f80711e2e0b0c1dd8f1307fa3c3428383e916ad019e02f86290b8a1734144825100ce0b344028ea30fe60ef410d82c31e2e24dc2838f1280cf17342e48251049a07642e285e505120b6c16885b500be0944033824d023210440a981af00e635cc6c38d7704360b3a039c07d0c5201143f9813d077600bc7f5834507ea233a033cd7f1c361fcc1de813d1d6637a43cc84671d69017e03380cd02b20a242f282db00be0ad415982a705c2093408f8037023209043d990dd0cb61974522917b0b8601cc3fc8205015e09b410c853703820ce40f38e23023614a477784651dc2104437d40738bd2387c03985331bda39340c487c680cf056414485e505b6017c15982a705c2093408f80371cee39cc10c833922f6196c033405f851217940ac82db054e047c01b805f027605040e18e811bca385c0d380e3168d070e151815900be04ec0f28e2d04ce0674066811f038601e4170803704821ecc86e82270cba)) (q (ReplayFast.packedGroup 6 0x15c419d815e864b067c36142a58a7609b411082030d6218f432084ee841318441058546804b14942bb802d0052004c6d68dab004a3dec0978801072e183c1c791232269009620280670a6e00b46d68dab00b6099c0128f83039e151441a8f8500f209a42d5922b0d0218e437685910ae23e3c20690f107b210e41f08815084100961338067037e0094009826d041201e403d8f851f1e07242068f8116763d3c10c8d1504050826136805b080a019c0df8013237247ac10482a91f121d4c7c5426783523e52007c1a72362016c03382671f0a196c007868104d63e0c2a18d3c83eb069c02d806704660a9432d91b1148a046c08a8465001e07d408f8f96854b019c147c3b500c508ce0d3805b00ce000c0028037022a3e048d48d190a863e5c0fac40504de46e20bec21d1da9010e1d1850700ce16c4021412980ce3e3c0638401083d049620880fb8026003459d40ad84be034c0cd81c104061ab48a6861d1f2a100c419850500f63e3c18490f108ca12ec27b40a596763e1a050c21b043e3e041828f86802702847a7801307463e4405b8f8902863e4c3d483a51f19028600983b51f21004e7c88a970025010e3d9842680273e440338f7f00263e2c0d881af1ef63df45fd8f9500863e4c0be87148087029460740139f22019c02180a51e9e004c7bf80a11f0601740cb826b046618647ca85050d8616a40de80b706460ca414a8f8680273e4403380a11f0602fc03d8077015a3e3c7be8345035a06bc7bd8f8b1f2a004c232846707320ef47c940a59f22019c0508f83014a01dc001800f1efa06b40d78f7b1f1639c444e40a59efe3e44033804301423e0c0cb822125063e541358f8b036206bc7bd8f7d17f601a4330817d1011019e06a8f7e808714dc7c880a11f0602fc0528f4f1efe03ec1dd83bd1f1a3e4c29d85071f2e019c7c880a11f0601740cb80431faa119409282330d021874376841f07c243cc25d84f71f2904961a280a11f0609ac7c581af1d19010e7c880a11f0601740cb8f8f018e0cec20f86f10dda1b74340804304ca097c1478f8081f73dfc7c880a11f0602fc1cd839f070a0cf41a384651f1e0fdc03d8c13024a3dec4498f8b035e3df41988f95097a31f2052c537017e029407d839b067a0c947c640a581423e0c13581ff03f63e2c15280a481f714dc0508f8302523e4c11081f5000603ea192cf9101423e0c02e81970072309407d865b03fa29143408077001e3df408a81ad1ef504a60508f83032e02fc1dc8f8d044204a401c8f971016019e03d80771f1e3df47ea81af00cd0a9689d8068846f099414741f581423e0c1108f95076e01a432d91b1148a33747c581b1035e3dec7be846717f63cea07dc0a11f0601740cb913d00ee3df40d681af01f504a6110826d054903ee0fa8f8a8177034c7bf40a7819e41fa052c1b1035e14cc7bd40a1814202947a7881d01f5029605280a11efe033402c8f9503623e2c053819700c246c405d8fe91f0a099c2018f908177207405040a5814202ec6d68dab006e00e47c08f8d038e083c1068611058204a450d40a1814a02820d9c8131f1502867bd80a11efd02963fc81b281433d3c05380cd014a3e5c6f981c71f0200dc030865b148a02840cb81af17d22fec08b40a59e9e033405381970f92029411b8003000a00dc3268f8104c609a4147cf8724a63e1211bc0a7014a03340cb823700c2003c69a423780b2029c0cb80cd014a1b6c89e8f7d04de06bc7c541b381f63dfc053814905660b4c7c589f71be63e5c11b8f870b5a0ca42dc896681f7029c4fb820c814f03ec7bd8733014d03ee0d980fb014d06ce7f48f8500f208340e881d3005a007c109805b016e36b46d580a700e23dfc1d1854313da23fc7cb8f931f223e2c13484050b56035428387551f5d03ee07d80b70416044c11b8f87044a3e04024865f03e214741dd904481f702dc68c820f04263e041128f891f0e0b4c4fc828e814f3d3c1138f811f121cdc15c82b31ef602847bf40a5854e02dc1068fe90426071c7c28f8100f209a405287df0efa3d3a052c2a7041a27dc050cf4f01423e5c05282270d923e02052c0a11f2e02941538543042502960508f971e9e03340cb80bf014a3e0401b80610cb6197452285c71f2a046c08a846508ce00547c98543120a3f547c68f8f00863e42052c0a10d923e5a050cf4f019a3e2c0cb80a71f2a18bc0508f870b5a08a405286a5054e1b0439b91b120fe3e02050cf4f019a06cc7be8f950816029c0cb80bb00b236b46d580a1044e3e047c481c70e6e346415382bb055e14fc2f180fb14363e349518d39064a196a050cf950816028415387371f020c3635a8fe900f23e12050cf8b1f2a18bc2058577019a065c8d280a10c721b4c29b84d11a321e6c35a8f80814b03341948229014a0c32364c5431a3106ce08981510365029e7a780a704d209bc1318f851f163e1c0e781b1035e3dec7be92531f0200dc11386d10db516563648681000e37da277c26d04420ffc20685951f2a3e447c783b501a21f04277842491ff082c6d68dab0a8615147cb877d22463d3c47f8f7b0362200247fc1c71f02089c0e78f8504d201e43efcf7f0fbe3e523bec1cf038e0744292802d004a007c6d68dab00e227b41c683bb0f46116c417814913f21df447f4c0f8ff23d3a5f4c54308ca00b45ebc4110741) (q (ReplayFast.packedGroup 6 0xabc50d8f8d075e3e347c58f97081a0e347ca84cf07ee031c3cf4025814a3e5c0068013004a3e0c06f80c0804b03ec0528f97001a004c060801107263e447ca81a30062438c10580248347008c7a78f91076a16ac46286650c7a1aac7bf40fb80463d3c07d815f82523e0a092d123041d03ee0528f970026037c27e8f8509a2379c8bd865b00463d3c39280230f4d037e0118f4f1f2216ac15281c51f0a494c0e08f80815b008c7a78221044e057c7c14023834602b40d98f81004603ec7c1402380463e5c0928f871f2216c40d98f81044a3dfc06f86f50c9e1a947c586f123d602ec009825f03820a143728200836702b40118f97024a3e1c0d18f91017610447bf8d191f06017412f80df0e663dec0cd806f070a0e7c7c7846508021afa06fc0ad00463e5c0928f8703463e442d880bb0822037c037839a815b008c7cb81251f0e3e442d880bb001a004429b85431f06097c10f80ad0d821b1c8f5863d040606fc0e08f81009200bc06fc33d068a3e347c783a716c902b60d98f8500463e5c0928f870a863e0c10f825f0a6e068c7c885b101763dfc39982811ef6090406f80ad009249820d9c0231f2e04947c385431f06087c12f853701763dfc3998f7b03362c4c3fd41a380463e5c052c411001a004c0604023804614dc29d8f83014a057e68c8f80814b008c29d8f830a6e029407dc1db041d029601185371f2214ec7c18d3d1f0a00347bf8013162a0e8c1dd83bd1f1a3e4c283815f01431034060406784860a02011c023017210347c88f8f00ce3e1c050838d060a1ea47c683f71826433441783a7190102862bb80231f2216ac0338f87014a3dfc7ca85051e9a352c28983bd01422efc7c140a5814a16d44e040a5881a3e3c7c880b9071a0c143d4882f07ee304c866898480cf008c2068f8f00f63dfc7ca819f1f2214142d5806707fe02e42bb827104c616e405289c10f260e3432887a9182502961388f910172087c1128f831f02058c1c6865e80470034008802301f63e1c10f82251f063e0402481c7005e0cf41a490448047003400980a503463e0c4fb8f7f00463e2c0ce83291f2210142d682710aee3e442dc87950f2629da0d1cf95081600347bf80130fa60292056c0ad1f01058e7c385b1017610442068f971f1e083c0e381cf1f023e1411282348253084c7c8811d9f1203e615382b905663dec0fa8f8a81e700dc6758f7e8153087405d86e28087067c67d402390260832008c0f31ef6099c0548f8301e63dec00882a91f160a9c0098f8900461d4c7c3402381e63dec0118f4f1626010c29b81b301c200ac05d821d01f210445b190e5022e11941cc83a30f424a0a07cc0bb16261c3c7cb40a980220a9c11540238152010c0118013071a01bc06040a981e600ac00e807101720e64873843d0ff211ea021cf911f2a019c015804307360e8c1d0843d08ca03cc7bd805b036603840d4840301523d3c1de8f7f1f2611ec2898bef0d7e1aac28186050f8a154441340a98056010c1cd83a3074211940798f7b0366038408b8bef21ca000c769404381e63dec0d980e107fe10347ca8f8f1f2206a403d806717de3e4403380f31ef6016c1ff8f95035206cc2068f8f00f61a0432d802b08ca119c1ce8f9307720ef47c68c251e9d00460088f9501e63dec1ff81a91f22019c07081b3081a3e3c03d864c80233e447ca80670056010c1cd8537073210f423280f31ef606cc0708dad1b5606a4201811d00ee00447be8f8301f20992021c3a305c6439433080431e9e02a47c181291f0e02ec86f41298052058c0d140a980863d3c17190e50cc21a248a683a30366109c19c8f870152068a021c2e30d1618f41d183bb077a3dfc7c88f8d1f26141c09480431f0e068c0928a0e86730e8c0d9822106720192213c21d02fa0ce6003820085c703cc7bd826701e63dec0708114851f08843d086c4834703cc7bd81b301c2008c00980c11676030c7c88f4f1efe066c08a864d21ca000c330828e82c71f246f98f9681e73dfc0b18f970f9203cc7be81990672149401180130346030406184271f0606cc01487fb05c50ce60b18f97084e14ec7c141638a4a008c00981a30182030c0b18f8b084e3e0c02e80f31efa01dc07b81b3005600a47ca81a509923e3c2038cfb24561af48a6823f1f0a1fec19c8537054e168418c85a9064643fc1428f868a4b008c0d1842709eb13bc7c141a382c63e2c2138f830346087c7c3874d1f11068e78e8f8501e63df407b840d08223e541988f8f233a3e5a0b1c16301ee03d46d68dab10ba068a277c013043e08847c38b3b1e9d068e015816309a203cc7be80770366068c2138f8300ba13bc91586bb01c200a411f8f85038a209417b86b28993305c1ec84d7099113be7ca84071f1e3a345eb416382c613460338f9085c708fc7c241639f2e109c7c1853b01e63df40d184271f0601740d98029047e3e140e282e302c61acc7c48241026e3d3c3e487fb0432241c7c0416380ee06cc07086b923961a4c92f8163081212ec8788f8e884f207411542658a7e15142f141b384ca00a41068265084e3e5c13781b2884f09940148df284cb3e0c1328f1d1f090d1e7a783b30a02019c1a390dd00d23e041108d191f050d1e206840300ce196c33287170c7a109420f85a90b560f847cb90f30b4a12ec31684f482bf10147c780c70252) (ReplayFast.packedGroup 6 0x21141cc4235805200b48518a43070108ce55a822b95560d5c556420d92fe08141a88972840b25ac4bf41ff87fa135c60b83f683f70b4c19941f98632132a0fac3ad03cf3d748ea8cea83b71ca43bc8700838b071447082452029071680b8247203506de076816e8367013404e41ab908a0e720d3cb2b167d003e0078e63034e158c2ab8d54834f398c6ad85271cc645b20d1d02520b2140c82b419d833a1e140d185051b09068e81e82211ebd06763bb822704363d9c2828f6482c72fd457c415f855e082c90c8da3238a286a09dc13b048a091c82483e9209504ee09d824920e60fa483a413ba0820fa4821412989d234aa08ecd332296350a07cc3c913921aa2079c49b1671037e2e88a4881770bb456f40ab8aca2662050c2e91509027e20181ab0d01018606d804f013e43145f0404387de4032012c1af0319008e06a87d08027071c68c81ef22661e3a008c3f721e2135c1fe400f983631b47278cc6800f003c15380bb1f06010c7bd8007004a1cdc7c08b471711003e00780a11f0d003e05d8f83000e010c7bd8025001e3e2c0088f85168e2d12008c00f1f1602ec7c180ab00863dec0118f4f004a030c0088013039e037c7be86db006200dc7c0824b03d9003e0128f9101763e0c05580431ef6008c7a78007016202bc061826f04663e5c030865b001e373206fcc75047a44c426c86b681773e240118f4f1efe009406180bb1f02496c32e85c3000e097c7c3826b1f160cb406f829104820704055803703ce09b47cb8f91076a20bc079917505b63e5431b8ecd0f1a14144b840f380863dec0118f4f004a030c05d8f8124b6196c8bd8a45000e09ac7c580af017236b46d582a7056e0ab408d82050686119429b83a081bf008c7a78f7f004a030c05d8f8124b6199431e8f910b520ed43558f948177001c12f82368157009405c80b509ea008c7a78f91023a02ea050c00704c23e2c12e8f8504c63e5c12f8f83102642fa003cb130142001c7c180ab102602ea055c77f000e3e0c05580431ef6009406180231e9e016489e8005006e19347c082a70e6d02ae00880131b5a36ac03d80771f1e3df489884c50c55001e06f80431ef6009406180231e9e03cc7c380ab0646001c33086630c32193c7bf827f03360bdc0db400781be009406180231e9e01843bf8003000d02ae06f80a100863dec0558267000f03cc7c380df00863dec01280c30172008c7a780590d0246e489e8dfb0cb647ac003846500d2080c1d185828157010c7bd80250186008c7a7807701563df4717914e81e7037c05080431ef6009406180231e9e3dfc0cd914f1f120a9c19680f300ee19ca079c0431ef600947bf819b1f22030c05c80231e9e0164340913d0cb6001401c871b17de3e347c984651209037e01280b9016a13ba050c0431ef6009406180231e9e3e2c0d380a108263e0a050c0431ef6008c7a78f7f01421cdc7c0830d0177008c7a78737044e3e02050c0a11f0602ec7c840c7838e286a05dc023023a3d3a050c0431ef63e2c0d380250186008c2098f4e8087028409380428153141427d40438142008c7a780431f0604a430780ba808700947bf80a11f2a067c7c8840308ea3e4c28380231e9e0ecc28980a90186016402180df071e25c45a68811018d037e4d88b7d0f8a031e0fc8680808700947bf8f91014211d47c985070a263e5405484650186008c7a780590a6e0d1c7c7804303f607fc49b40bb814236b46d58477106902a605080231e9e36b46d580a91f0604a430780bb1f2611c4891820d015229e205dc0a1004a008c7a780a91f0604a4307865b1f22030c05a80111b5a36ac1d980f3184a3e047c68737038e0b0450d40a98cb6008c7a78221004a3e4405080c300463d3c38d84751f25028609d8f911f260044009812f16260a9c01280c30172008c7a78dad1b560ecc7bf814f01f20ad415e82b11f063e2c89c826b033a14dc1474081890e123461d40258efe3e445898025018e3e0c12f80231e9e087405d801302be3e1404080a91f1a00e41d480a1101502a60af8f8501022c4c01280c71f06097c0118f4f01760164009833d015246e4050c07b01423e3a054c15f1f0a020400980c1015210347c7807b02c60e7429b80de82c7008c7a78059004a02ec0638f8304be10347c7821d1f2a33ec35e8f9108223e5c2d782850646004c0b18f8b034618b418e41a388ca00940638f8304be02ec0118f4f00b22c4c2068f8f00f619ec31f821d1f2210447cb85af23a209047ca815f1f0a36b46d58cd11f2611bc2398d2e82c700940638f8304be02ec0118f4f00b210347c7821d1f2a33ec35e8f9108223e5c2d786a51efd057e7c88b13004a031c7c1825f00463d3c10e80bb00b2004c03c81c50ff6347c8dc85370d7618e48d880fb1f1a0cf4054838516ee3e3c7cb85710b5e29dc11c859306460bf437b8f8a8153008c7a78025018e3e0c1d180a881f700e41d488c481bf2c4c01280c71f06097c0118f4f043a02ec02c8594818f3e44012827100260034060816300463d3c1da80250b6208a41388543071a16e44bc406784ba019a012c0251f0d02b610c81c1006e23140f3861f0cc500960118f4f004a14dc0af8025001a004c29d87d71f2d029601b86a6804b00340118f4f0022004c6d68dab014a00941108227015a3e0c7c08f8901821cdc0e382bb2432)))) (q (q (ReplayFast.packedGroup 6 0x41e7298e550ac225ea07ac2f510b102f60a181370a8a01c405c8399017a03ce21e847a817b003c0a1813d00e202e41cc80dd018602dc05a87f3026e15143bc802f08f6073c1058399168211942a28543219a10e4878919106be0fdc28982530a7e133c05e82d9027603d408481071e961fa44da80f3054614a47dc413b84a63edc48481a310bd04260bf88eb0f260fdc12980f502b2016c08387e904de042409d8b490d02199c0e2417f880a102c20490a682131f945fd8bee820f094c35b88390b1a04ec7da40f583b240c43c440bd8b72094c1fb85130dc602f448487e902120c0c5d18e2a81e706040bf9012817b1ac42ca400f8ef2012c1dd833d001e01c405c813d02860e6c3cd8398801f0cf41dd804b001e02f4079820b00e202d4090802e81e71de402583bb067a003c05e838111ae03cc1cc8131027202fc09780f520e21174313826481e70eec31d800f017a012c3bc8397020d02f61dd804b11ae0cf43bc9173073611e423b80bd0262049c10882352246189c079400f8776012c46b833d0ef20b2c31d879f216645cc1cd86e923ca02f405f821103a2074c11a843109364434797847b06421814289823906ea003a11cc32f0e3a233c0f482390486293c529855114a1090e71c83431a9a0cb46a48557059d08e619790331dbe076411c854104863eca3cfc3bb059618ec025877912b2041e19e83810a8a150c46b83990862126c3cd81070f3e448c006802e8f3f191c6d1479b870237446ea837e870337541c0453f899a0c82165c04b077601c419e83bb1cca012c46b80b5017246bc1cd83990596082c29f8a2508751de602481c70ef20c140f687f317251dfe2ac877e8f2b262466f856119b11a4e2f88692811b10041f2841f239a02323c9c07900ea01ec7df478586062e9221dc43b10ad1dfe60682e716211de61dd81c70ef234623bec10d07b910fe31285e3088210fc0174779809207c428e9044811f023c377477795ce39a458f4771890612344cc40f181e22f8c0f845b38836445c2d9476181e2302a3aacc0b14c2116a3a9c2d70c0e1fda1f9c3f311f51d3602781f08e670bac173887e8e5f33a46a78d2908fe3422394c0650b8600d400346df80ee1b7a392c46703411ae66418ccd06aa335a0d1c839034616362c686b911451c6e58284f115bd1c3e27584e919351bde85b90bb1de11b9637288510a962132372c54f0aca239a247c48f091a287a371cc7b1f6e28a452a8a31153628e236dcaeb09062b6a2cac8a105d2218a0c6c59503191b560c6819509b237aa2cacd6d0b290ce603c825d23710cb619c832c8d8b1b140f487808bab17542ef85468da7182c19e8bff07351b263648ab70ade2482368c8b70ab2210a364c559157d1ac68b58e550d611b1636290fc8d8f1b1c2b2856f184d1b1e7fb89608d8b28240f5845e8d8307a487d458d8b1a1ae635c86c111611b0e87a8a608d830c0c44246bd818a1cba35dcf2322e11ae617e82fb11111ade45e88bf091622ca35acc3f0b123102359cc0105ca31a2167cc2b0ee23312151c2a3059d1ac645c88dc8d5b3ac417382f5113d1aa607a8b968d4f17542ed85e11c111a9685490ad1fb23de41f28c868d2717cc2f68b6e8d2317e42ff8b908d1f13a420b80f8821b041c086802e8d1304847234631833218c20fac03903e919ce2fb8fb08cdb01e488c464d819e437a0b4c02902d10f461f183d0884f0ed42134643895a0f6a0d5c5c9035519062a18b848c77037440b4637848219b2118d1790461187e06290768b8700cc7f145a585a61a3a2c1c6150b05168626a89f28b3b182c40c4595835a451a2c9c6230c850a7e14f91c88b23157c4d54169803a05a22c1c5ed143115e614e90068ae3158c7944533992a32942768c9c8a4b383c14144f586120fe2277ca730d223852268c053222506860d090da88e309440304427806e089c46241ab8ba2177c2eb81aa882710a42ee8b8c861b0c34910434989da3652186c30d084e2c62186c4f515ca0c3458d841315fe13b41a48b1709a213ba186c41315fe13d4572847115920c342748af30a4a300a186c41315fe0d2458b841b0a66109c58c860109ea2b942848721244a0c345c38ad5096e43ac55c4533884e2c643008f1a8a4b188c2138f99163111c62138b190bca188c23890c510f513d627a84278692109a281c20f1a322dea146c28d0b7513f616c8da889f7188c42344f59cfe2c62279c6fb078113be88f8ab889a3104c57f841d05b213443b090c10f862c3a268c41315fe121436a44c988663a6a1edc10d06e20f721a4c7f506910d861b083da88e70c241fa447185d62a2a213cb170ad6248a209c72b18050e8626d8a62872713742884349a45a27921a3c10108990d0e83e8fd1048a421a19cc3391abe16246b243398af616046ae432d9ac635a42bc8d66807b085c0e08249019200f4279424786d643f20acc24702b23e7218cc9071815049609282cc861b180474142e385ce2832160cc65224a083a01fc03f06b218ec04542bd82420b4215dc4871c090ae617e9212856f441c16d42b5877e0dea158c2e712a10abe173894a855b463458e42a597760b9c55d428f833606e2142c5df053e0a7487d426b952a1dd2133c60904971674266420d86d6117a102c205041a2612123c08502b23fec1249000847302141228540846f) (ReplayFast.packedGroup 6 0x35120b3c4d902ce1e421efc5710a7e15c41ef897283b3148c0ec406d80da0b4c2c6831106651636267806d05a648ec00690ff066d151600680c08a471594228c45105ce0bcc479446d85e6007a228c90f05d223ba21bc95505ce24a21b8c8fd12350db64858ff4842b17a431284330bc501b62a284cf071e16d408f854500da085425685e9001a0e241b880b7035e392c8788d0f06da0eec597810d0216114c0d9857904633774118436d8a8a0db40364371899e08543ec831c842b1514036838f001a08541b8812308d90dc6267854500da0e3c10a8599095a17a400680c100de0f041c4811f08da0dc46d186891702114421b9145031911b61c4811f2236178432191ae86db41bc0c6421b8bd242d48ef42158b6a133a0e1cb690eb9063643485d880db01b42678545071e070a089c4610c52178a036c4cf0a8a1f64455806d099e15141c782f901562d7c7a690bc80db1514308800d022601b435b8133842a0b22089c6b10c4a133c3ec854511560e3c05581130bc217342ea85770b1a442426787d90a8a22ac79a918516be15141c780ab08da225a089c6bb0d6218942678545071e1f642ca838d115602ac30b87470e06184400682c905a247cc09981130242048c1e0927d03de06342bb853d0b1a11ac73685e30b4e3b3c10d8eb2831b00342a385dd0a4601441b6818d1e6a233419846bb8b76133a35bc389235d1ac62678545071e22ac2da85770fb22d7c0558659003e0b9c89540ab815619a42b2868d9c8633da334c98b090e263232accef1b8d182e31b817e81573e84241848d015516362c6860b217a0bf45ee8565128918ee85e8b5e8b2b17b42ca45d991161762310c2ed1231182e4ad8565189917be4b4856518d517664888565153d16562f8858d9a4a15944d04585802e0acc1034575867a407a12ac2550e9a095a2a2c6c705ca0bb42a2457385e20bb4121856f107513462b2856f0fa90f3626883cc8a8b29ec2b18a8688db44543a38703217217b449a867309da0be42bb85d52236044c2364539909e0bac4a844cf899e18542be85650aba0ac2235c61108521784168811308d5133e2678c051611133e2b5861512960b9c2be44798c2210262a3838d0b450e0663482cb85e2236a14ccc31045f08bc43682eb053208be74a84090e560e04165847d0216273411784058bb22122165c479222a1d1c85c84cf05960c0c2028a111b821eda267cb251b822d3488a874721722d2c88882e90aee271c4f843818e561dec2048e95070211e41658303217a15dc17482e7138e275a165c2cb176911e60fc9246887314cc27584f1192d10d604c84e50321102626782e70d762ad21efc559195d0e0653382e7164907e60fc8e9086ff0b9c49f435f86be0dfc1f283e31f910dfe84883e91f950d7e7e6909507ce424a125c60b049508be271845d07be10d41bf8051032907e63118847045d00960fc802509950cd612a825901b60a5211bd12f046d0b3e0d7818e84d7167413542438c42229417a8a92845f08bc21c4233956e0bd445b422f845e08cc26c840884670b3c19a82330702090c1af4233846610e619a82ce846708bc1198f35234d08ce11782cf0e56122425c84d906f643a479682e704650d7e1af82ce880b0b9c55943818702449c0834381820e0b3c11785e50c460b941758d8911490b3e23c8bb505962ef2117c343045e0b3c1218335045e0b3c14c82438c46431402f824322ee1e0a1a1c34306bf0ba417389d6868727ec1798a7a859f041c2f2822f0c464314167833585ce3c9a167c6230bca431414cc88d05ea29ea117c22f224e0e041af822f22820a64202858d24790a665d8858d177108be19a82cf08720d0c3ec822f0532328c2a58ca0853308bc14c8c910a96323a14cc42d0a7e330c65e85190a8a15dc29c8837138e2d4c51382991d72366a2a2c519079245bc39685bf16a60a642fe868c8a7f15942a58974845f327c6468cb1045e32bc2cb8544845f0f242168cb50a3617bc2b98577106e2d3c14c85850cd215d4117853e8ae70f242b9872d0b7e1a3414c8b4e8a8b0ba429fc9c714410d0e21c82cf06861f641728c2f0a9630a21a1c34308730b3c5da8bbd0a961f645db42cf866a14fc3db8107059e15142c684390a7d16361e483571b3211f492086ff0cd2445c8b745458a7e1506173830c859f0b3c29fcbb51776158449f44cf976a2eec2ae8bbc88f3449c74a443985ce2ab2204c6230e310e061c08baa880b0b94611435f86be2eb20e8c1d117690e061728c1e86bf0b94610434385ca309a19acbab05ce2aaa16bcbb5059f0b9c55a42cb8aca24fa137c2171b050996273862a84a713545ac42438132096a11cc4830ca908d60cf81b883b3218443b89e083a7074c0ec8d570ace32f20ecc55b0a9e32d20e9c97b137615344e141d185d228820e7c1cf1756106c5dd41cf882e10745e241c58a42071c28741a3862e1dd20bfca33147a120c51a41598f9e0c6a09dc04700e1003e411800e8213293468240bd9042233a035c23315a20d44563401fa11e1c6c576400f801e454c084400f80d61de400790cd003e0e6408384a50a5d01ae05c8816803f050c05e801f225a01ac31d830f066901ae05e801f00d61fcc2a1877905a60b5c08487871f5904263bc800f219a041e083916b1caa32cc2b789b8820f041c66390ed1395)) (q (ReplayFast.packedGroup 6 0x49616981248473003422f8b7b0f01002e004806d0016056e1b784ad02b5002e05d80090016048c1c582388247099424684831a2e15644cc400b8012002c05d8239071609e41a785830c2e1d3c33a874721720b2409182c5233619cc49a86b5057215641ea4279801602ec036800904720c441c58d19017e003414290fd0ba2147c13c82d10d8909e613c8bd70b710c4611c80bf00da002400580bb001a0a1422f850f16f60dcc2e88a09041e0b4609082cd863a0b42164c6170e92489487b888b15320b9454042c7827a0f02162ccf90ab22632091cce70ab2262a005c0bb001201b416981cd06de01b405d800905a61fd40068285064e002c0bf812304cb19a4235855905ce2b4a091c48d05ee0d02005c06d0012004405d82d3039a0dcc092850f0a061fd4483812302da179c00585d30b9e08e42da840f06620992091c2d30622048c163423981762e52005c0bb001201b416981cd06e6049428785030fea07b41a7800d050a0c9c2c1828d0bce1b9416482f90f4616ec2da840f047243846ee800b02723cda11cc5b50aee10a485e8dff1a0e15644ca4125801a04940908a08839b0a34006828521fa174429081250eea2f6c3d140bb801201b4708838f0a3a1e3c1dd8363071a00440068285058a0c640e6843f0f021b040e283d9082602042298be30886136411c80bb0db60b34173848317cd02ee05d846b05fa0b9c8198ace88d72f2c2438bcc8177123424180ba88a737742dd441380da00243c783bb001a0a1416f841317c510fe08291b688270024036878f06c60dcc1c6851d1baa384400881ed120e071410484430aee13641ec82391fa617b488a90bd0e8e1c0c235837705fa0bbc4ff4377a3662a6211cd243094107360368009063238441c781cd010208e40368e11114d0b3667f848719d908e624682f1068102060408c4b090630f20a5c1210c220b343bc814b040e03c20e6c06d00120e343c78011001a0a1430885e70a3a0dcc1bb81e9087e0f5c708838f0d8204841208319058a37541b183a3089e114c21482390aee0eec20985b9039a0944176801f0d49104e88a8749244a104c4534453a3be05cc3fe82de889f0484166877905be465c0a5437780da002418c88528683232446143198f1e0dcc1c68dd5001a0a1414687f50a8a07b41888123038a446a162c009010f021c0364239869e08540e682ed15b608e45754215a22a19643a48b5d19dd073645882f51551004612385d10bae17741b5820d1dd6179c0e683c12022004412891e30b710736123851f1dd6128c0cccbd70b69004e87e87430a1d002600980090c2a1754036414f85ea2132051ca2312ad00260e680130c2a01b400c87f50dc60024051814f02b60d3c0cc8b750d1e0d0a0ccc61500da006400981cd0012028c090814f08aa0b4c0ad852d0bce114c0988333040e1cea0adc7ab001a43f42ee85210ef9053e09083410fea056c89b8319029e1d0c87e414f85a6179c00685d70ba22c9c0a7415b85a6117c3c586c30096053a051c2d30fea179c051812521fa143c0a48e3508b22e3c37241258bbe1cb2051c2d30fea028c22f878b0d86012c0a540a386320522004c06d00260b4c3fa86e3039a185400c85e7097211140928121027204d446684551c6a0ddc227852d01460ccc162873b042a056c0f9817102c240340cc800909dd1a3e2b785570d6e26fc4ce89a70d1e261a1bbc61500da004c16987f50dc612e4092812108aa38d409a847d06ee006487e82530ba214843ba82f90f2210e43ac47918ade155c3c4c94d05d6213222ac00d08be143c1bc8a08824b0b4c2f381251c6a1b942e785d108aa43f2092c5e708be143c22785d70bbe174409246e385a60c9c2ef86e28ef7179c0068a09143643f23bac20f05911d8668c82d08e5b174437246e39c6a143a0e6c6e3039a004c8b946e58a060b32371c013039a01b40d590fc887b46bc017843b087a05cc07e41cd802601b430a81cd0bab0064121856f0aae175442646bb85ea2aca35bc56f0aae26c21bbd15912f907360e6837706ca0b4c00691af064f140c8d141cd85a6117c87e81cd0bbe47b2009c61500da00643c78dd500261adc02b851d0c2200346f087ab204246bc105821b005e42d40868173064d1ade30880130c2a01b43c78375091212e46ea851d06ca40843bc82df0bce015c006820b005e09ee8cb91b68027292c30a806d00261e3c6ea8057072a0df2009c00d0f1e375402b8365235e179c28e8375072e004c00c812702be1acc5f1827b0ec2051c8e380708d67189c908831d0b760fe4128915a84f714742f381e482bf049c3088b3502be0b42009c01304f61eac91d839884f709ec34ac78f1bc2375213dc78f1baa015c28e861106ca4084105827a80273754169800d0f1e015c7e287f50025142e17282ed150d0ae634a84ed0572142c44d469585ca2f7a2ecc5b50b76017c34a42cb8bb216541658d408ae300342b842cb8ab20b2a358c9630d130bb44904571a4fa16ea036c57100da190e3218d810ab21aca321c54b0aca1b622ecc6150a96159437285d585e2258a2c6c48d0b1a3f922d3c54b0aca3f5c24689908b2b31a42ac89608b1b15644c7453f8a7e1632291c523135d15c603684cf0fea15c2160c2d3058116364de85591ab115c622885650ab2295c583453f8a9615944e245238ab2) (q (ReplayFast.packedGroup 6 0x712004c06100da056c063806100da056c006800900c201b43d587d90146183431185e701e207a40f58847041e42d408691af0ef6178c090852d03e603f4129831722c503c600487d91e860c4c08886c881470184078806d001a117c1a7837906de0dd41b38dd5010e1b2428785b5024a177429087db039a168434780a282670d9487e4061801216fc030813302be0b94487856b1519057e488856b154904ce1769194818f421400485bf05da031a07bc51d067a4082063c15f0ad209e2030c00900da16d42cd87d901e2068c13280610b7e07ec2f386230c1a14b400682850bc616d42cd87d90ec203dc063813323e613ca030c1a304ca015c00485b50b36183403090a303da132c18b857084cb002403685b50b361f64078860d0c46179c87e85df22710186078800900da1f648b986230bce43f428f8f43062e434c03041a38012003403687d90c1a117c2878521041e068c86987810b7e07cc0fdc31703f507ce2ef82bc834701b400480f10fb245cc22f40a385da028a0b8c4310bce00340f940f182e203c40d18239a06a0b420d1c1a301e30e3c0784209907615ac43e40f1851a00241328087001a01b431185e7041214b402b823901e210ea11cc29d04710a36004826500da1b4c22f426582e200243ec908482e309940b88009051a0bb4166856b0ab231ba146c313058109960b881a38012167400681a301820a340fdc57103f505c61c781708437127c289417182e20024369821a847300242ce81a300ae15c40f6421b80da05c404380090413167487e851f073501862b885bb00c207fa0f9c5790f1e07161b3821a82e305c42b481758ad60dfa0b8c0090fb20bb42df815f84f215bc4b340f183d2004205dc9e305d22a22039c2f305ce281a009c2f314150026004806d002603c405d808710520dbc253875108be037c2f083c10ef204c403940bb80da03c40098a4b0175052e17988f68177136c0068e110f5602ec1cc8265047103c6009800901e2052c2ac856b1622021c17a801b11c9052e0a5806d0a3a03c42b5800921fa0d3c0af877715ad057e0368dd501e215ac004814b2302004c16284b302e20b4c0af817505a6310a0bac00909060bb4627415f801a01b428e90fd1baa015c1b183bb0ad6179c16f91df0852310c30b8749244a2e320a5c013001201b424f838f0a3a18442f3800d1baa43f402b81c503d20e541cb91af005e057c0a582b30b46151a078c00901e2021c009801b02e9079648b82e7128503c600682c500da1e3c1b181f300ae46bc28e801308a207a436084b30776015c8db90cb01e105c600984b3001a01b43c7836300ae46bc28e800902e207a40a586c082e31e3c02b851d02e207b20e2c51d21fa015c30885e7226e38d40f681c5041240842c981e50a250b160f9806d0a3a43f402b87230726004a0b8c20b08f1004e004801302e20b12168c9210aa22492166c2cd12cd0a4e05b8292859b15444b142c58012004c15c85510db10ae6158892482eb14e42a8878882e315ac3bf4087810e185472e89790ab232ea043c56f0ad2155c4e04013801201b4009808706de05d425683c0810f0024009838f04f605c41dd808684f733a42b581618ee219a2043c06d0012004c04386110a3a1022043c00d00da004c0b8837306c6147430885e7041600bc0b08087002507ce6ea806c82eb147422d86110ef210220b8c78f00d9004e036851d0c22003400881e90a1e43f400981710f560dd4810821b0ef21894867858482e301b428e90fd067a185400984b9091201b428e80110a1e07ac0f486110bce0034810802f0ef2058616f827a80270044036851d0a1e07ac87e81e90012179c006801308fa0e541cb802f235e057c0b0814a80270044036851d0a1e07ac87e81e90c2200242f3800d00260e541cb802f235e057c22781618566168c8c14013824e0044036851d0a1e07ac87e81e90482179c153800d0572050c0a082c502ea05c40f988e302c20e54128824f00261e0c21e42c58a3a143c0f581e90bce00343198395005d0ae6093801100da147428781eb21fa00240068fc50572176c312862716aa43c4320864704a20e541fc8012857301b428e80110a1e00340f590fd03d2179c319833d005d09e64ab856b1859086e28e83790435099628e84110411004e02b8a4b06f9002600488ab002508e685a81cd821a2a72009c0090742004a05dc01d06f211543d585e7001a43f42ee85d70ba20f32009c01100da00242da80bb23c601b428e801300da0cf43c740bb8bce16d42dd80bb01e6103c5ca40f3851244a486140bb8b760a242da85e70f1e37542cc836521861acc5d4401188a215bc1a1400b817213ca004c00b001201b4008801f86de41ba008c0f3039a002c05d806d0012004400681fb0d8a00ac0b48b5f0246007c1738239129215645fb4239803e160c11c401f8b06185c3a390b9061a007c32c87591fbe2a8c17e8a8884730b9c30b874721720bb4903903b1fbe2e82079c06d001200343098127094603cc05d81cd03f711440888c8a81e703cc36241cd801601b4004828d047202ec008800d050a0b4c0fd83270fea073417c8583120e34c41a7836f0b6a1b54091857701fe42f45209225089a466a11cc06d001202ec00582650472143c29085d10bba00341428121020a03f40b2820f0599099622f850f06e6) (ReplayFast.packedGroup 6 0x440098123071e3844006851d0d8203c400d827b1dd61e3c1b18169069e0494039808715ae0b9c5e941258022048c009838f001a147436080f100363bac3c7836302d20d3c708856b03ca052c173894f129225044a28125128d052e48c830d123a245448d81258792192a009c01908a215ac0094087a23a021a091c019099d046608c8f1f1549046617287f0821b142c5cf82e7153d03f62bd867281e7094444140f181e6006410482eb01e215ac48740f385ea0b9c078856b107d03c600c86ac817712342418ade815720ec175890e811f0bd41738898810f344422440738be217cc5b5405d9dda0bd47a3401980220064043801f00ba03f40394087803200440ad808680bb01cc3fa8019002238443ec85e90012185416d805d09c6053c18d8f0b0c55017603987f500320044708818c803b12b422e84ad06c2043200cc01d00e600640088ef70245007600c817700e609042d480110746002430a800d0fea0b6c02e81250bce1b140f4802b042205a486780ab017e0ffc869831f002e219c2dd801d21aa02ec84590891f8e0f94065808f0841007600480bf063e149c22f801d069e002485086170e924894078811902be1dbc2ac89ac81e30e8c846908b20be413c1df80ad1ed502ae00c801100e6003409286c50fea02ac2b885bb01e2059468581e90a1e1e1c0c580f2824b01cc091c05d01fb1fd432140ab972a017603987f500320044006805d0d8a0e346ea85bb01e249f202ec019002202ac23e8bed00b902ae03985b50aee1f643fa80aa81e717742ef85d101fa06c426540f1a1aa332a05dc11916bd02ae0a7863a81473c44550408185ce0bb45d0401980e6006405b80b90ae101761c780aa8033006400880810146017423e8fc30039017604080a300e6004400c87f5017608342dd90d500b902ee04080730fea434c05185d90012428400c853f0b7602ec2da840f01e5028e00c807300221fd4775818c80330204008838d003211f42898011003b0e2c091401980e60044040800d00321b1400e809d071a017600480730022434c3fa8213017e0c7c2d483a31d7e185400482db023242f43ac902d1f8e417c84580d500ea0174136832480330044040838d003211f428980a2803301cc008808121a600241c6853f0fea428430b8749244a03c42da85770dee0062040c073002202040b3814b115600440928072829701cc04087f50fb20b2a040c08117290466004815f0ab21922040c0111156021c03980090fea04643c7834f029621a4040414b8d260b24453408782aa063200cc019010e052a0aac7f500e504660398011001a05643ec811904d6059c3218125801a1b14685812500560f640aa84e682cf003493e869682bf0934170415980220e3c5ca40bb81e2002405186170e8e42e436581590ab2152c05d893882b303c41c085650d110556220816b06610496106836b048e16ec5f0851f03fd046624e851282233e8434640f18b2a152c2b2896281770c0477885890a763f9c18640a38b4e18542c680ba80e7028c228855900e502ee7eb85228147028c0088e1101e1028e05d80110036028c00481110b2e0564298411181460044088838f0c150446051801100120e3c34986170e8e42e408881190c6e2d7c509909f20162752051c0a301760044004800d0fb20494078838d0f1e15141a78167071e16d42bb815502fe0ba41798a7d08d62a14541830d12ca2a420aac6930c2e1d243a39225217205548cd924121ee344a0aac2150cb21954216842b02aa3432078c4510aca03c454382e913c1049605b80b90642440208cc9d116460ba44f740f5822218dc4e989d48147028c0088eeb022218dc228856513c1028e3ec80111dd60db405d800d0fb2004477585b50aee028c2cc85bb21fe431c1c780ab217a19641818125023211b2051c0a305d203d20a7c0090546057c2b285ef029e0bec49d417580a600ba0afc0090c921594151414f92aa1594604414b801220f42b28886824b23cc2b28a0481eb00244958565166102ee00881d91c221f643c7834f071e02ec07a89eb13b239a44ed40f581ea0bd44328e6910b502ee17982f710e22204734886e814700244fa856511e1021e00480870aca0bd45364087921a24e44988357068d0066004893316c10046008808700221b2409280110c2a006427180ba8033052c00886c90022021c092814f0c2a028c8688018824b004404381750022057c0e286c9024a3f6a0e2c0110c2a137c05dc0bb07bd04960088615014602ec26c81a319821564008812512ee25bc28d872683470b9c5db414b8022052a0afc1750022057a0bac011010e004430a81a302ea137c05d80a2834700440d18fdb0022185405185e70032188c68590c509b2155c2b786b7137e261c86489a6834700440bac6c9029f00442b78557029d02ee685801880e701cc05d415f8d92052e17a86d0824b0024497855916a1004e00989e705d22a32008c011210a04940ba82e7177504962b7856905610486823837c8023004405186150fb20064090856f048504862b9891105ea2102008c7f50021031e35d88b48147031c30a810702421fd405186c6824318540048563045d03c617382f31409031e06380f10aca0742078c14b1225031e2b7856312020bcc48f40a389a23582036c91f05ea212a030c51d001a1eac87e90210416))))) (q (q (q (ReplayFast.packedGroup 6 0x52e7608ec30c5502be0db9018815306143ad40958b624192046c2f9065202a41978802800341948348001005f14148134001a0ca41a42018001005e418c1a280af1f76036406d8f6320ba098c12e808d20d6416c3788ce3236202541f789a920c235f407d40afa0d24194201814f015e19ac33791b10c7a023482e80dd046102be8348001005e418c1a280b5015e3d8c06e905d204e098c12e906b20b6338c1f090f111c2387426b90391fde403c0e48174815f00bc83180af20ca100c0a780c301723b0476190270296196c33086650e2e186431e841f084a0f841f490f320c212ec27b84f908ca161c7ea890520d6217483384c71eba05ec80c414b829e187a017d0650806053c12286f10dde46c44c091d3005e417406d80dd04623eea017c14f20ca3b04761826104c6097482f906b20b609dc7dd83e511c240e40e4814b20c2015c1688f63005e07fc813414b879e1cc425d84bd02ee052c80c402f817202d419e83bb005e0e6c873853d232d0b4611485c284ef053c06c864d1ec509160a790650186107c1f28fbb01b622a482e4001a0ca41a4201814f00023eec06c80db20ba22a47b1902720ca053c061800380b21bc437691b10046000c031408d829e22a48324001a0ca41a4201814f018602e403a80011ffe016c0d486810cf61bb431f841f07c20fa41f2906120c643cc25d84f700df1194233890520cd0006813807520ca41a4201814f05a21194171802300b200047b180dd20ba01bc831808d048209241228277207101be02c8f6300de0c22171c14f20ca030c32d86ed083e0fa41f2906120c60c241dd90771ec50b46834819f00ea4194201814f01860b8c3408f250dda12ec20f83e107ca0b42171c14f00b23d8c037880d101e11d4289414fa0ca053c1d89066829f0e8c83280b91d823b0c1da83a71ec6418406e80d9067a241482e8fbb204e0e6c232847508de41a42d88505033e3ffc02d82e304c641ac0a7885c85c7419420180750186194479283e107ca12ec168d0f320c5053e12e814f20b50aee09c8ffe84ef26a482d42318c3e3d8a0ffce1d1fdd064e2408db082e73aec58e415d87661baa013c2e3002f175c09981730c4a143c87e836b002e2f8402187f30b7609dc16e85b102ba234417a8af4802f005c0139178802f189487880170462486410341338bce026486285d7026643f207ec193142101b603689b9135e266c0ff871f217203f20ffc9b9135e266c0ff82bb01fb03f44db42bb9376266c4d7875f0e960aea0ffc9b9135e266c276862d05a2261473c847f090a263c4b984c903fd0b464d7899b09ca026427a82d1137a450c4c7847f1f560b144d2431189da363433942c9859227a20f1c1e306222c2c80189e8862326ec5858a588617188c3f98071017228b40e842cd8bce0b32180c51d0c061cdc81042fd955e0b9c5d741ff937a26144db89b9135e16f44d24013802607fa10bd18b124d08060668068807b070410b803d04be0802093c1270eca2a7c0ee8a1485f7396412d42f780ae01443c342e996ee16d211bc23707310b8e2f390c285c310041f186ae85bf12dc64442db816e0a520e6c6491ed105fe2cf817f039a4272168c5e5059b188c86242cb89da14245718ee4842b085442842c9946e040443142c59b8632641a783c30df90b061b888fd03be277215fc35515810af63998a8f05ea2282159c2b113d20ba454742b185e60b8a154c41d04f1070e0e18672850b10ac2fd87ba8377105c53841b196063a9456c415b8a4e1ae41ab8284829306ec6a781b1198d049e293815a8147049c7e7813b0291020604080a28323050442a410589ca38f40c881051bd50a7606b80cf1edd0a4e0168ec8851b13b473c428586a6323a050ca0301410556232815481bf037c89040619c22018213dc0d50649044e312811284f317dc1a442439a0211c2047c08f1d4d02ae05582f5048509b61738bc284d72a24175887884cb098c8be42538c4a118c21991de811b032c046424d85ce2802123c9dd05d22a0a050c0a113bd090e173883e84730c2c35e422f8352149210ac56111d908365fe8bd508fe2f92079c9931a061584684404f809e03ca105c9531832158460342099e7e340a0b0c1611366267c23f899283ff2364463847f119507ee2fb85f51a4107ce63985b483db120446341a78ece069c1818b2b173107963b78b3d05fa0c0459441bba15e06ea0e8c6270c4a005c6d181d083b3401484582a920c9074e0e983b707560ec47b941d383a60e9c1d78f768377331c642841b195505fe0dd817e83a742941da8f7483a30ff41e241cd887214cc3878cac837739840dd4129819a06f208ec12902390716639886a83773b7466441b1882e337a08ecd1b1aa213c408e4129a29604a408e418d89e218d20bfccb9198905ae19b833305260c82087c379021e094a0b4c4b920cd059e3f9825a82cb1fcc7b140bb81762b342438ace82b723d43b281df13a9024604880c082b30f7c0e941558be21a420a7c5cd0d4d021e201808680e70354039414b835e458a099c62711f1049628f813282470afc35440f18c4e01140238194807b097c01e40d380b61afa054c0d31665008e0cf8022810f067c0544073833e06ea00cd1c1143a123c2488a3480270d0424684871181004600c801104720b9c87785510ad61b62008c0190012) (ReplayFast.packedGroup 6 0x13c03a806f20ca3d8c55e86650c7a13fc02690630d5e0f8426990f280eb065c83084ff20ca000c7f783bd0612418c1f190270e823eec39580bc809f144c83084ff20ca409c0278f63009a418c2598308809f0ef418482bb20c2419483183e3080201ec06a84ff00063fbc000805b03361d047dd807d017a05dc147870b0d361a844c0863d01820f4421184110afe41aa026cabd082a0b8201cc3c1015d000e01c8513000500a676183a307763d8c068804d0de246c401480688073013c0018ec11d8601e403a803920c2015422b833d14c21b8455880ef09ba13d489f851d0fd900e6832813f1ec601bc01c40798006000402781b309ba052a03ac4b3000500e6027800309fe00e455e84150d5d013e0018ec11d86219a026c3e107de05d420f4033818a187c33090690c3208d2011d0651ec60ecc23a90668033187c0628756800b02ec0d84003a0d201e4833906500320e8c2808403000605dc0028fff02623d8c0689027033e3d7439a869d0d4246c431e861f21ba107c7dd903907c2013c8c34005800605dc832807920ce00641d181a908ce00cc7b18023148a045c813800503cd00ce026906107760062001c003204d008e23383a301a2100c280865b0dda1c1c03484250ad61252001c079009a418400c800307760532001c19f20ca0354201807920ce1404026906100320e8c00081311ec6016400186ab083e16a41f088fb1f7601d4019861f030a196c19180a30045000e0cf80d50de21bcc00191b10c32187c03490dd02523eec139903917c24172026c07920ce419400c83a320d214042019027009a3ffc0988f63157a07d433281770c7a00e4357404d833e0354201850108ce013404384f7097601fc80c80e70e4a1c5434581770c7a00e420f407f81da01fc01c816f083e06bc37880d320be46a4183811a80ff05dc0c4809f1f75013606a861d0c7e1bcc350841f009a0a3a03cd065003204fc09a90271ec63ffc1dc906120d22af4332863d0cc2186406a850508060a3c357804d82ee00e600083e107d206cc7dd4029a30e090c3cb4019a04e006403c80c3026a3ffc0cd807f094a000409f8f630052418401c805908fa03fc7619065011a2af417e865b0cba29142e380a9009a06cc3e38ead07c2038480c811500ee17fc063906307e21c62063c67906760f441e7835b06b214d428c842d22160a6c3d740a9a0c241940548fba8187006409f8f6300fe00a4830817720ca030c3ad8fba81873b0c0c58718814709d414a905c80ff00640149061027e409c7b180a30b5201fc01c80cd00c6199431e90650d5641a2051c02920c2006403c813f1ec600e481380cd026a3ffc25c846508fa03fc03f80630cb6197452285c71a7e1a7c00a80e9020e149c6da835d07c2112c33890650e9e42dc0a4407f803200a4830808d20c90066014906120ce04ec7b183ad003201e403f84890002028c14c4019a0ce01e403f8cfd00f200a403f813b20c2419c7b183ad00720bb417982f500321a8c7dd845f04a2498c82e905b019e097403186630c9e461c13f407f9af20004187839d073e0e1c01080bf0c0e01c43a2402980aa01e47608ec30dc20cf41be83e100fe40640618a61005203bc0758fff018e14743f691970c0612240b440c7867a0e141ce839b0dd2418c23283ff20d2068425e868313020f4c11f809280ff01e402a86e100fe03b45048755018701e402a833d06fa3b0476190c480f3419403c90670186048c06d810b018d036e832807901b6419a057cabd0cca18f4330861b09260b8423280ae8277000409d412380020e941d990611ec6015403840db8a0241a2061c07921b2042c03c906720ca030c1e08b8b204e141c06d84e121e20fd206dc8cf21e60d7c0088cd48187042c03c906500020da447d83bb1f760e8c7b1861f0cc2186c833844520d21404008849680f312b424d8078815f0c24831408d875204fc7b1407988ae41848328445027e0c247b19063075200e455e83e30676369c32e406f880641a201fc3e9007d00060578fbb01b23d8c02c80db20ba41a4813819f20ca141403784030002053c06180b700f2416c046824f1afa080432d86610cca186431e8bf9037a1aac80c82750dbd01e602c819f0a0a100c03c825d0cda0ce413d8619236206f413e8200811b023400040afa0d2409c0cf90650a0a100c0a780c30246107c3798619037206dc7f7902700de02dc0bb817b015d048e83283e9024641820dbd06520d2409c2828403029e030c01d8181013e41840918fdd0115048e037906501720f841f283d720c502360ea823c80e74934447406f897601bc0399019011a3eec0bd9026811b000425d80731c9640640378177204e05e47f780ef0f8d01ce0378177000202dc389406fa04e01cc7dd906520d2100c000814f018614140cf808d20be048c7ff809f20c208c483480b900dd027e1f48fdd0e610236834819f20ca141406181b920d2067c83285050806053c34c86a10e2e18f427c86ab0c5a18bc2d489cf20d501ce8329069080600040a780c301b2036c7b1905d204e016428281b70246417c197832904c201cc34c808d013e22ac4034123833e048c232823189ee18fc35081b8836f419483490270a0a03640618fff051e1a748d881b683ff18c480c41b79ec6053c30f82011f76036c8c341858a0e39aa0bac40120c5)) (q (ReplayFast.packedGroup 6 0x9b456140bd85da30a205dc1331d2d02be0088ba6815317e40aa8d2c8147071c3a6409383c20774515400d81260034570409383c2024a050d17303a5027e11680f1061501b603689bc813b0e74016821081371214154409585ea0b9c44d409383ba28fa046c2e705da2e62045cddb1edd02260fe8b5680f3121403c408791d2035c0648f5080ff11fc0e14079883a0b2a03ac78f0772010a037c4e5031e38f43f991e905be12944fe405982e20162031c351037501860088b1c80b31844030404f8bd2094a026c37f1225010e026878f00860d9c34a4045805e0b9c020402f9e1200bc58087f5014100be186891d005e15ac581402f808a2bec017804f123a0164301878f0d2a0ee4881404f808a2bec48e804f0f1e01662aa8afc809f011457d891d06d615b4559402f8142011457d804f005e2b12027c04515f6037c559841900b20d3c24c804e80b3011457d878f18ba2bf2027cdc115da2b7c1f580f90dce1c6c386864509f6170443a8157008101366ea8125060101162b0891c808300445fe803f0081010e1808dd4805f13840174041950a0bb45ce403f85b2025c1e5403b818a02243944035806a144c45590fd072612a401987228073004461840358a261474455849f035500ce5d9850e805f005c51740298a3e116a011cfbd137a296c0ee8b0c803320e408481b5024d00560fe8000801b24640ef89da8007085446f4001a04e41940178fbb00324184000800307c223ec00a800d20c63b0c19e884700e9000e0178fbb002a000c02c8164800741a4832850501aa00348318407033e01ec0018fef0046060c3854023805e3eec00c906100a2005403e800300023b0476180231ffe00a48358263006a4172014c33d0dd2104480f860f0a7a030423a84770bc604b4095879b03960a82011d06920ca141406a819f000200a482e80330b5200d4835802323521a741e381bc8047000c7f7801920c200540114035805e3eec00c906100a23b04761826920b6372c667403380063fbc071801920c200540178fbb20d2419428280d5001a418c203819f08461bc437a86f3235218e430c8c45022a3dc40dc81bd08ca0a9c833817706460bfc48291730136417c2088f210a6e41ac049862d0b1d00a60018fef0032418400a906920ca141406a800d20c6101c0cf807b04ca41ac04a84230de246a4011cc4508ca15d200cc015005e3eec83490650a0a0034831804d02c9005683490650a0a03540069063080e000c7f783a3002a4184020833b07c6013420f8f630de20ef436e8f3120cd00561d1802f1f7641a48328505033e000c7f7800107763d8c00a802902ee23ea00ac03519d64754744401387ce1ce2006d02720ca03540018fef20d2067c282823b00264184006869d0d3246c400a8abd1ec60ef41844015801a291402190688027000c7f78033002a3eea006c00300723eec0068045002641841f783bb007d004e00981770032406483481a500063fbc072906720ca076c813401380723eec006804520d2006480c906700063fbc000809d07de3e9c8329061074a1404223803b0926125c2328615009e008c009403b80063fbc07287090cfa1c04011c179204d003683483c3001a419200cd06920ca00e47dd90670786000c7f785010076409c0cf834501aa06e434e86a1235218f47b88fff035a018c83083ef00461aac00c83d880c70354280819f03721a8431e8083078600041d286ab0032030201dd06500723eec0bb83c3001a233c1f8814a801b3d8c068800c8073000c7f78015830e0052017c0031fde060400a400da0ce418c0018fef1ec600d483283b30a02100c4168019001a418422380388033418c20785ab20d5003683390650a023d8c1d9840300063fbc01a80630cca18f420f83e107ae12ec7b1906720ca0ecc0018fef006a018c32d8a451ee23ffc00c86650c7a1404201800c8033000c7f781ad03fe409a00ac0031fde00ec00a802f004601bc7b187b3003101be0378014807f0cfc71290f2805f00bc00a80031fde00ec832906720c60f9401f8f6300df0004402403f87660062017d06500063fbc01d803f1ec600bc83183e5076a0062017c015005e01ba01fc015204e04e47ff819b20ca000c7f7807920d201bc282906307ca1d0200ad06520c20e9c83290610e62199c33c875b1ec60fa40018fef010a005483383bd00f2013c18482fd20c60fdc1e78c7f09d241a200ac7310cd619fc06584470e02005401f40798196000c7f7803b077a11d48348fff0086038c34191d30cfa1cc4045810320c20f84222804b0e4501be1dc83088087000c7f7846508ea3fb47ff403380020fbc47d814b09b2010a017c03307460efc7b1802f20c900ce19f846500063fbc011847520d23ffc0d482830d0643948e986610c3e3d8c02590270936389c70e402fa0d2409c0018fef030214140194023a0d201bc1d1833f061201e487984bb098a419423280031fde100c0118fff005e08ba011c3a3000611d40118b3900960df203cc3a30612119400083e107de3eec03c8fff0f52008a03cc0031fde06a4141868323a63874813406f87460cfc2068bc10611013e000804f100a013c19e84ff20ca000c7f78f63006a03440378399017e0ffc1da882b001901d61f083e506fa01447dd406f8772144a006c00d000210942d587d720d5013e83290610a26) (q (ReplayFast.packedGroup 6 0x16c40b0801b02e5014e2f385e50bd2111c2948d0280a3017c2dd85e70bca3c047598f3d1e5a16c42948d5a807700240a1803a8087001c00880370012017c2f385e5027a37a46fa8225137614a41dd8e00800f002402f804302ce001a021cce50011001e00487f3001200dc09e8143006a004431485e50bd20654021800700a239bc6dd8eb3030207b43cc40518022179c2f281e2800f017c6f48df50492001a021c0350012179c2f285e914b228dc164835512da380201dc13d1c1500de004803700760ef402f8ef3001217942f48f170086058403d821f019a3a8a021c05f0bce17941c785bb0a9100ee01a803b1e1a0e9c789403b8012179c2f4896c806f00242f385e91e2600c401a83a712da3c32004c00900be16ea018c62905850026004805f0bce17940218537006200dc15c803b1b163b5c75e8eb700a6379a01dc5e5006e0ae401880430a6e002402f85e701f207bc12a81bf00763adc0288ecb16da014e8bd865b1ca601a2028c5b1057100ee01b80fd057100de0048037045200ea01bc05f001203dc75e403180be179c01b81ef0392498c12088d500ae00c477e8d8b1b8a014c77c4031806200dc0e488d500ae179c0f7824124c60024028821d1d9636fc763805387d20ea464340518062002401dc0f71b0500c601b92630392235402b80530062179c0f782410012017c15c8051010e03f431483fd0bce17a42d88ecb1ba63cac12f82050746019401d86630c9e3882028c05f1dfa362c6e28ef900e603ea01bc0430a6e002402f85e70bca17a405282b901f23bf46c58e9f1d7a00dc0e080a30482096c08380751ca6109c05683890cb61574294917b01e6267c77c820300a20ee405883831e020f8423f815c81f3002405282b901f203f62d88d9c81f3002405282b901f216c476540f98086179400480a5057202f401b85370bce2e0c8bd865b1ca605f205ec5b11d5d029605280bd1afe087474c40bd844609ba052c05f1b163a7c10c8ebc8147010c29b800900be179c2f286770572394c05185b11b3a3b2c7578eb7014a2e0a051c5e50bce017c0268e9e8013179c2f2854900be18a42f380bd1dfa03f40e380f9014607bc77c83fd1b8a002412a40fd81fa017c05e8d8b1d3e089c15c40fd80be02f477e85ab0a863c1a05ec0bd0b5a16c42a18f4081f3015c0a940bd817a08a415c40bd9b3a16c402f86290bce0ae41128d7f038e054c05181ef00ae0ff46b582551b2e00267f483e9001202f207bc05f0442087c6c540ed8222082203dc5e70bca17a400281610f4a07840888d2280bf00442f2807b00be0aca001c5e70bca000a03dc5e50bce01ec2be40c3983a30642bd8c14817b179c2f2879480f70b9c10540758bce17941c78106809b00440f140438bce17942a440398bce17940ac4035806a00e45e78e94806b00e48a98039006a3b9c74a4035806a0fec02682d7006a2d440218075006a08cc01a8ca9197e00e42f28b9b194213ac647907908fa0b645238f1905f23bd40ad80fc80eb29ac01c404d808600e40128075009a00d4119803905b217945cd817e80eb00e473f804d806a0fea021c03500860fec02691050071013601c81f9004a1804026878f10d6190407b404d806a2adc05e8043806a013402181a3156d010e01c804303f1013673f8038806b013401a82a4809b00e402680250a9e0b5a01ac555009900ce0088601006600d4030810300f500d63008609117600cc2aa8926806700cc300918b0c0218242aa88ba806700cc30082ac8067180408182b0804b00cc16a9107004a447c01a839d00ea0c3a01ac021226e1eac092878a806703d4012c5bb051600cc2eb81d7004a117c01a80c304b20fcc51740c388be07a4099884705ee1e2a01ac0330ba2440c012845f077e07a428e820f02161fd406140258066147428f802501660662012c033006a16ec128851d01da00cc2e883cb22061fd48a98141004900d6019852d0bae179c2ef85d101f216d41a585bb04a20fdc5179103006a12bc27340f9a35603e2019c0f9026600cc87e85e722a6045408b86230c0243e40904117a1fa04548a991071f561fd4287834f02160c6c08b811b024616d42bb85bb04a22cb48198151034e079423f81c30982058a091d0fd06c60c3c01981e917a1046e18780ec822f454c88384b700ea03b208ad02b1a4d042e01a804482071fd405740f98fea3a5a078c21f02c103be781802e81db07cc1748391172903ae00882b280530d9c01440bb817603d203bc0770e0903a605c8a2503a1039e3c28c7881cb08ac1a982be81c3038489380f481c318b407084fd0c5a034407087d91dfe153457840e18b22034606880db01a61fd406a824681b72bd41738bf081a73bfc77d401596e634dc00a89a481a300440b180d117e60b9c06940d585e60932069c0d115ee15ac48d40d1a1f2234a067c4cb120501ee30082b280ef004403b87dd0f620b943d6407780ee2f3c0684077819e011406880770f7e0b9c3f74077a0f212bc25b82d91cfe01dc17380d280ef01dc38886870f7a1ed403d87b881a701dc38886870fce1fac3f0807b89d2064c3e187c480ef01dc03d84c32162207a067c0cf01a31f2c17387fe819f17940678b9b0ed1033e2f28b9b0ed903363bc80008197352c0fe8b7e819349ac12d40c780220af2062cfa903e1030e0ce8c928183) (ReplayFast.packedGroup 6 0x1e003801509ca031a008c0c70022188c02d800680230b9c048801101fe03ac39580170082036c066811101fa047442a80d300fa39e41658721022a489487b8f39069e1e3c08f4091802e024409040118242005c2d4872b05ce004402080db013603f40618a6e8137005c048c5550136045203ec0410836034a00fc2e70191001e0038105014a03dc00f8465022613fc0958623018203e409680ed1d4a297c048401f802e03ac00380fb000e0b9c0638101003e02bc01984cb062a092c143807d22f103ee17380fa822713ec082800681ef03dc060c2e7000f009c0038115025603442aa80c0800f001c09580d10182026e1c7809a800f029406980c702560344020841b0c46044c07e8041145e211c003811114bd036627d80c680db026c06c806c80c300bc0878060826b443424c80c6825b00bc09680608123001c007407d80fa0242098c131212904ce17380c28263426425e901c80f702c403d404d823e0784002804c820703cc188405d80ba035e02881270571035608180d509d2035a01ac3ad0069049e2ad80348237159c01a410f883a00d2079c485006903a6245803481b3157c01a40bd8976433a003c4d9000d02c626a8006810b1894003404f81b203a200bc12702350016002812700c100162d4857d002e032405e8127018e0184002801f822a1554058400580c21cac01780f30a3a00140768433221a043c07d8e7b003e0d9c181804f01e1001603080f90e5600bc20d844502621a149128005071e00d467e835107da113404280ff1ad9001622280fb000a3b8a098c445016200bc390809b071e03ec002828c813715b401a401f8136007c01a40bd824e001c0648061017a03de01780278e56031a00bc02701ee0184064802f017a001c00b8a3a81ef1fd407b82e501e504b620d80f8817b02942de80f90bd604cc05e40a1814200d2095c1270c023b3409387d9220e0712067c0d3019e10bc07e412981a60b9c07c4127815e04963fa80ea8247105c01a40bd817a0bac079412185ce0302008c0111e09047e0088e4081870044061411d8022476a054c0110151046e00882ac822f004410b4115802222ea089c01104150446008820c821700440a4410580221cca081c0111ff1040600887cc81fb00445f240fb80222ba207cc011159503de0088aa681e7004454740f1802229d2076c01115b1038600889b281b7004460e40d7802234b206ac0111aa5034e0088bc681a3004460c40cf80222cda066c01117a903260088b20818300444a940bd802221fa058c011124d02b62a68034814b00442a08c14814710cc0034095812a09aa043c1d30069018e031800680f7118400340799c96001a03bc351006901d6008832c80e7120401a406fa0f2214a032c62106ed000e001823680c7000c5cd405f8006477a02dc0032189015e001829e8093000c4334043800615e201dc00321c100c601884050d9d00c68a180c6802b000c874400f800618aa004c4d7000f034c003803b008641e423e8049006a00245358e7f148e473c67082f9001e105c13c80e102c500260188015008639fc4cb804305b239fc01d8049006a0d4400485a900be1f0c8b94009800e00ec02480350012018c4d140098086058c06d80e1001100c6003803b0086015c024803516e239fc16c8b67066e43ac03182710dfe058c32980e10b6600c200ac03b009200d41a8844507c2010c02b82d9066e016c1bd805f05121f0c0f78213002a0b04828405f800e00ec02480352126105c20c8d3280b7010c02b8049006a00943e18213000207f42b68d3a800f010c5ec800680770124021800700ae016c060803b059a017a01dc03b0086001c02b804901c2017e16c8a4700de04140b581890869016e0248043004a41e4003805705b236a43e1821303de0054160805b00de3bd409f81f680b703545614049808602cc021911f0086016c06f83a301a201246248a7f0bee017c62984ed08fe0194034c6730ebe1a1c2344065808600940248c5b074603442bd8c5880bf010c00388310b9e466202dc043223e016c0248043096e0c3c4ae854f18ad016e0248043223e315202bd1530085014e8af8adc80a3154c01a404985ca0bb454140438022297201dcbeb05ce2bba01cc419006900de1aa803480632dcc0128b78801f447c01a8a6b239e39fc16c8a6b19e2338401287c319ea33cc893807902c5002601289a4800f001c1738872800f225417a8a82800718a4004847d0a2a000c02f85b7000e179c2f285e90a920e3c39781610ac203b2004c009001e04e4004800f026e3c5a007c037000600242e485c5007600c401c8395001e151a01dc3bd001100de001805f0b6e171426686290b9217342e58f491e0238ec23d850d1e8a3cf4131840b00b606a42d780d7023a044c18483a30f6601da018c6290bca17a428884b88007002401b80430bce07bc09e805f0ef2001c00885e50bd216ec018854901e615f41c783bb00923cd442a8003020237b401d80f11be9012602f85e7008600240f7804911aa032431483f5119e010c00480370bce04f4314818f1cea172c2309131001200dc09e86290b8a0b3c0674043806e00240a18043000e004400483bb00a21e642328053023e015a029c05f0b7617942f4844700a6342405e8e9e80af1e64232805f0b76001c00885e50bd23b1c77c8f2b043e)))) (q (q (ReplayFast.packedGroup 6 0xe4000802500220a4c0048014802300841098796801300ec1ce40018012004410980008073031c010820700b5008600a80350076008405c839e802300e40648011021e022466940c98572336c0fe8b5a8073048c01c80cb0571031e06480250d5a030400480c7021e225a064c00b015602542a7808e818f00d400a40118022002205dc12b086d01de018803700ee01d2025c2e7009500a601480ba800b45a40024025804a0012062c02901cd0206014808081871e3400240c194d2001205ecbc9000902de0e28004816b00a408640b380520462058c02901e902be01482b6815300a415140a7a2ca0012052cecd0009025e04b80048147467c00240a1861e001204ec4b10009026e25a80048133440c00240938c0a0012048c603000902362558004811700a461c4087805224b2042c02918c1020e01488ac80fb00a41bb407b805230ca03cc029186d01d60148c3480e300a4420406f8052317a036c029154101ae014891080cf00a454f406580522aa2030c02918c5017e01488ae80bb00a4532405980522d0a02bc02912bd01560148c6a80a300a463b404f805231c2026c02918cd012e0148b22808f00a449e404380522e92020c029174100fe01482e7122100f68a48004806b12dc002402d8052324a013d0f90009008e014808c803b12bc0024019a20e0012009c0b300090026002881b000a454c00280290026000400480190172197c7b7841110d63c8484d8221086d00660028035094a002c1cf401380121cdc006d153000900260028009004a00340099083007a022c0008005005200243e180250026420c1488d3d0669004e006822520a500360028029006a12940328005001200943e182b9006a12d40068051136100360028029004a0ae43588005006a129423e801d038a10da004c00908a2001401490530012004c7b78035096a0424252800d0446420c148812b007e008a009c005005200d425a84a5095e04e409f87f3200a3fc481780e3003238f415a80270612424c7e6909506be004c0498a168013414c01a82410012420c0168fcd00823dbc09c813f200a3fc4817819b06561cfa020c223008100b612087f31ede088c01682b9000a00d425a84a51b7a01b2016c0051ede029c331864f04460a742d487c300ce0a0483d825f1a7a0002004c005006a12940218fcd0fe6002404580010f8600b2004c005006a12bc0138005013200d42528f150f861c6400483f1073e0e7409880bf00564202021c005048200d425280430f860a2c023802180e200841ce4047800a00d42528f6f0082022c000802d841e00b41ce40438482414c01e8f6f044e01060028035095e009c1f08238807b00a472c4035800a14bc0029097007a3dbc01a90931ae245ca01ec0050052435c02080010086414c01e82a7008e0e7c1ce80bf1e4200ac09781d8808f35c40024043800a35c41cf80b90cbd01060028d710f3a027201ec7f31f9a010406e803d210501060028071004235c41ce403f89da426201dc4a5000900c653f8029807e0012013c37b040a424a00fc0e500d5007608782ca802f0214004800e8023043c01c898280171f0c0024007800a136c6cc91030c0e180c83c8007004a0c6c0054007800a440c2e984e3000e01ba005c00b20660734151854f02bd002e002907901dd001e003801109c204d400b801d000a189c83c81f100761c740e486030016095c8da86fa80170fcc467800a803b001409a801109c211643a98017003e0fcc46780b7017200740a3401f800a00443a984e1026a116400b907905f6096c0a382db236a0076097904d061e13ca00bc005061e037c002907900b9005686c8004802300141ee813521b2440c30182c7027a0282003c3db00220f7402380068023012c09a80052206180c050400780aa021a002c0af002203640138011026a001c07d8007003e001c0028011026a005c06a801501520494173802f01e201840798772800f00140088135024a034402080fd01b6043c00e4005802200c400b8015024a001c09a80a501d60014708811f0a320b9c06180ce802f004400b80a31d36031a00bc0eb0022049409a800505ce005c02080fd01b6073c00ec0c30205005e0088085109100560928011026a0054014811f05a6013c096801d0086005c21480a301aa015c09440438022138c063401d802204d404280d51e31005e0928015009e0b4c0148007002204d4021801701aa03140949055009a016200bc0070086049400a804f0216004400b80830039005e00b801080b3038420d82b8809f004400382d300b202140518043016200a4062804f20a5015e0528519026612fa027c04d022d00a600a8125000e004428e8e110216015c22f802906f2013c16e805f00b30b4c02c405f81461dac02f4059802204d406a9098809f00441bc80071c2204d428e87a905a602d4027805f213203540514057802a049400880071c22042c09a851d0c2201643f983050cbe1de41a682d30b4a013c02b909902da035403c4059802a049400880071c22042c16e8058802b004409a84e1006200541ba8472802b04940088031020d001e00880150f5603ac3fa8007002204d4013807b00ea167c7ea8031002e004409a80d5014a001405e90ab05ce0f24069407b81ae045200bc0a300f5005600380eb000a005c08f8561024100460758011000a) (ReplayFast.packedGroup 5 0x2c00282f50105002e0068033002a0044007853700b207f400c8623001602a41098ec48033005400d8033001e00640248011000e01bc29b805903fa0074018847f0055006e00c8011002a003c019805903fa14dc014801d006a04ac031801b00aa084c03784eb20d900760038031005204ac03180550426027c024805b00de01d403b80e9024600e200cc033001e023a00ac2ed00090046007800500520094157400f800e00c4002800f001a0072007c0110a9e003a008c54f002a145c0028013002210ac0114011802600442fe829705ea1cf400f80710eba01f400d867300ad005600280150032008a00ac005052e005200fc01122ae459a007c0bb00510016014800f003e086c48c80ab000e003c48b8005004a247c01b807321ee1be485c812b086e17dc03180270319007e0078451001e00a40558007001e245c002802f01d204ac21b8025123e00dc03182c509d6443c0918914800b003c0028029025610dc01e89210022007c178801b1075007e003800f005204ac21b8013123217dc48b802f08fe00fa007c021003e003c019803d160d003e014801f0042009458380a1012200340618f4d001e00ba00fc01f005e026c00f8513005d007e01d8126801f001c010802902562c345688005001e2b841778ea700fe2784000801e8077001c29b803b004200cc56880290256004c5868ae103f6004401fc4ed00d100ee003847d004200a404c80250126173c5688ae108fe00bc024808e8043008408d403989d6443a002c0030066019c01f806d001a019402e8029000e02440508005014a11f401d8038807f019c2a7806a80670094014c0b1016600b42aa80810066010c014803e808700b40598561016900fe00381eb0f1e0cf401e837c806702cc0168561005a02d46ea85550101009e21b918f00d5007e003801e8007009c00c800d0c4600cc05b8267000500e603e8031006e10ac87b8671244a00e408d806a8073162c28c8fe100c10076176804a80233d340084007803a001c44880988023003400885810fc6004401c800d010d00e60938021812e0292008c0110b120c32008c01103fa00b2008c2ed0021005601b851700e60a12008c011015a004428b82970bea005415586cd0cae1cf43b18021006210ac015c01300f9008609a808d000e01f49098515008900562c0862d0aee16d406240118b020bb405a802505ce010a000c1910001003e05780008017028c0004009807e011a000c0bd002a00ec0008015006a002c1ce839f005602fc09740018016005401a8021018e030401c800100121144012820702ee0904423800f06f608147b6814503161b5c7e440098182)) (q (ReplayFast.packedGroup 2 0x2401e800b0129000e0038009002601f405a800d000600c40058063001e004403c808500a6013a008c007002601f401880a108fa43dc37c92250e1a004403d804d1db20182008cfe12162022c1e48050801f001c00480b50062002c1ab803d00f10036053809d0132173c0064009816a046c004400d8092) (q (ReplayFast.packedGroup 1 0x1401880b5000600b40f080090122026423e8001007a00dc17a805f0a56005a000c0b100120244001800101310026005800505ce0102001c0290006) (ReplayFast.packedGroup 0 0xcc00282ed000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35174 : (runProg 6 (evenMask 217) (s35174,get4 s35174 0) p35174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h80 h84 h87 h90 h93 h99 h104 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s35174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4416 u93 93),Z7227,(R u1 Z3 1)⟩,⟨Z938,(R Z5227 u93 93),Z938,Z938⟩,⟨(R u7 Z1981 7),(R Z5572 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3045 121),Z6138,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4951 u90 90),(R Z7688 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1205,(R (R Z5331 u90 90) u93 93),Z1205,Z1205⟩,⟨Z2244,Z5657,Z2244,Z2244⟩,⟨Z3422,(R Z6314 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z459,(R Z5067 u84 84),Z459,Z459⟩,⟨Z1560,(R Z5400 u90 90),Z1560,Z1560⟩,⟨Z2459,Z5774,Z2459,Z2459⟩,⟨Z3713,Z6518,Z3713,Z3713⟩⟩,⟨⟨Z663,(R Z5140 u84 84),Z663,Z663⟩,⟨Z1762,Z5492,Z1762,Z1762⟩,⟨Z2830,Z5976,Z2830,Z2830⟩,⟨(R Z4132 u84 84),Z6887,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4624,Z7384,(R u65 Z23 65)⟩,⟨(R u52 Z980 52),Z5252,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2053,Z5588,Z2053,Z2053⟩,⟨(R (R Z3123 u116 116) u128 128),Z6184,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z297,(R Z4977 u93 93),(R (R Z7788 u104 104) u111 111),Z297⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5347 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2276,Z5682,Z2276,Z2276⟩,⟨Z3475,Z6360,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5083 u84 84) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5417 u90 90),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R u121 Z2542 121),Z5802,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3759,(R Z6584 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z716 7),(R Z5164 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5516 u93 93),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6014,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4200 u93 93),Z6919,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4908 u84 84),Z7504,(R u1 Z44 1)⟩,⟨Z1076,Z5280,Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R Z5613 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z6224 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z5012,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1381,(R Z5363 u90 90),Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5702 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,(R Z6410 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5104 u84 84) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1694 65),Z5435,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2656 99),(R Z5834 u117 117),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3839,(R Z6686 u104 104),Z3839,Z3839⟩⟩,⟨⟨(R u1 Z814 1),(R Z5184 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5533 u93 93),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),Z6052,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4284 u90 90),Z6978,(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4931,(R Z7589 u28 28),(R Z162 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5308 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,Z5633,Z2187,Z2187⟩,⟨Z3355,Z6264,Z3355,Z3355⟩⟩,⟨⟨Z387,Z5046,Z387,Z387⟩,⟨(R u30 Z1455 30),(R Z5384 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2391 126),Z5753,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3661,Z6462,Z3661,Z3661⟩⟩,⟨⟨Z623,(R Z5121 u84 84),Z623,Z623⟩,⟨Z1740,Z5467,Z1740,Z1740⟩,⟨(R u52 Z2679 52),Z5867,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3885,Z6807,Z3885,Z3885⟩⟩,⟨⟨Z879,(R Z5202 u90 90),Z879,Z879⟩,⟨Z1924,(R (R Z5555 u93 93) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z6104,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4375 u93 93),Z7059,(R Z4375 u93 93),(R Z4375 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4453 u117 117),(R Z7294 u80 80),(R u1 Z7 1)⟩,⟨Z943,(R (R Z5231 u93 93) u117 117),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5576 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),(R Z6152 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z268,Z4965,(R Z7735 u28 28),Z268⟩,⟨Z1223,(R (R Z5335 u90 90) u93 93),Z1223,Z1223⟩,⟨Z2250,Z5663,Z2250,Z2250⟩,⟨Z3428,(R Z6328 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z477 76),(R Z5071 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1574,(R Z5405 u90 90),Z1574,Z1574⟩,⟨(R (R Z2475 u46 46) u64 64),Z5786,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3726,Z6532,Z3726,Z3726⟩⟩,⟨⟨Z683,(R Z5146 u84 84),Z683,Z683⟩,⟨(R u99 Z1794 99),Z5502,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2836,Z5984,Z2836,Z2836⟩,⟨(R Z4160 u84 84),(R Z6891 u28 28),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4684,(R (R Z7418 u80 80) u104 104),(R u65 Z31 65)⟩,⟨(R u52 Z989 52),Z5257,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2083,Z5593,Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R Z6194 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4983,(R Z7837 u111 111),(R u7 Z306 7)⟩,⟨Z1358,(R Z5351 u90 90),Z1358,Z1358⟩,⟨(R u76 Z2281 76),Z5688,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3500,Z6370,Z3500,Z3500⟩⟩,⟨⟨Z531,(R (R Z5087 u84 84) u90 90),Z531,Z531⟩,⟨Z1614,(R Z5421 u93 93),Z1614,Z1614⟩,⟨(R u52 Z2576 52),Z5814,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3801,Z6608,Z3801,Z3801⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5168 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R Z5520 u93 93),Z1831,Z1831⟩,⟨Z2878,Z6028,Z2878,Z2878⟩,⟨Z4248,Z6928,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4914 u84 84),Z7514,(R u65 Z64 65)⟩,⟨Z1088,Z5290,Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),Z5617,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3321,Z6238,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z337 7),Z5022,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R (R Z5369 u90 90) u117 117),Z1389,Z1389⟩,⟨(R Z2342 u111 111),Z5706,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3570,Z6428,Z3570,Z3570⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5108 u84 84) u93 93),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5444,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u52 Z2667 52),(R Z5843 u117 117),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3859,Z6698,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5189 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z5541 u93 93),Z1879,Z1879⟩,⟨(R u121 Z2951 121),(R Z6062 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4304 u90 90),(R Z6993 u28 28),(R Z4304 u90 90),(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4938 u90 90) u93 93),(R (R Z7594 u28 28) u111 111),(R Z166 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5317 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2210 u35 35),Z5638,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3373,Z6280,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z402 1),(R Z5051 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5388 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2402,Z5758,Z2402,Z2402⟩,⟨Z3672,Z6478,Z3672,Z3672⟩⟩,⟨⟨Z632,(R Z5126 u84 84),Z632,Z632⟩,⟨Z1749,Z5474,Z1749,Z1749⟩,⟨(R u52 Z2683 52),Z5872,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨(R Z4059 u90 90),(R Z6829 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨Z897,(R Z5206 u90 90),Z897,Z897⟩,⟨Z1937,(R Z5559 u93 93),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6114,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4384 u93 93),(R Z7073 u80 80),(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4487,(R Z7303 u80 80),(R u1 Z13 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5236,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5580 u93 93),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3059 121),Z6168,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z287,(R Z4969 u93 93),(R Z7742 u28 28),Z287⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5339 u90 90) u93 93),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2259,Z5670,Z2259,Z2259⟩,⟨Z3445,(R Z6336 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5075 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1585,(R Z5409 u90 90),Z1585,Z1585⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),Z5793,(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3737,(R Z6548 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5152 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u99 Z1802 99),Z5508,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2848,(R Z5992 u28 28),Z2848,Z2848⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z6896 u104 104),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z35,(R Z4716 u117 117),(R (R Z7456 u80 80) u104 104),Z35⟩,⟨Z1038,Z5267,Z1038,Z1038⟩,⟨(R u121 Z2112 121),Z5597,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6202,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4990,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1370,(R Z5355 u90 90),Z1370,Z1370⟩,⟨Z2285,(R Z5694 u117 117),Z2285,Z2285⟩,⟨Z3506,(R Z6384 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z574 76),(R Z5091 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5425 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5819 u117 117),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3823,Z6628,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z748 71),(R Z5173 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1835 52),(R Z5524 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2897 52),Z6036,(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨(R Z4263 u90 90),(R Z6942 u80 80),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4919 u84 84),(R Z7523 u28 28),(R u65 Z68 65)⟩,⟨Z1114,Z5295,Z1114,Z1114⟩,⟨Z2167,Z5624,Z2167,Z2167⟩,⟨Z3328,Z6246,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z341 7),Z5033,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,(R Z5376 u90 90),Z1393,Z1393⟩,⟨(R Z2347 u111 111),Z5731,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3609,(R Z6438 u111 111),Z3609,Z3609⟩⟩,⟨⟨Z599,(R (R Z5112 u84 84) u93 93),Z599,Z599⟩,⟨Z1723,Z5449,Z1723,Z1723⟩,⟨(R u52 Z2671 52),Z5851,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3864,(R Z6726 u104 104),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z851 65),(R Z5193 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R (R Z5547 u93 93) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z6080,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4319,(R Z7000 u28 28),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4943 u90 90),(R Z7633 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨Z1182,(R (R Z5323 u90 90) u117 117),Z1182,Z1182⟩,⟨Z2219,Z5646,Z2219,Z2219⟩,⟨Z3382,(R Z6296 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),(R Z5058 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5392 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2413,Z5762,Z2413,Z2413⟩,⟨Z3691,Z6492,Z3691,Z3691⟩⟩,⟨⟨(R Z649 u93 93),(R Z5131 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1753,Z5481,Z1753,Z1753⟩,⟨Z2735,Z5960,Z2735,Z2735⟩,⟨Z4072,(R Z6844 u28 28),Z4072,Z4072⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5210,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1959,(R Z5563 u93 93),Z1959,Z1959⟩,⟨(R u57 Z3021 57),Z6122,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4392 u93 93),(R (R Z7132 u28 28) u104 104),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4524,(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨Z973,Z5245,Z973,Z973⟩,⟨Z2042,(R Z5584 u93 93),Z2042,Z2042⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6176 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z293,(R Z4973 u93 93),(R (R (R Z7760 u28 28) u104 104) u111 111),Z293⟩,⟨(R u57 Z1248 57),(R Z5343 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2271,Z5678,Z2271,Z2271⟩,⟨Z3469,Z6350,Z3469,Z3469⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5079 u84 84) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5413 u90 90) u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u57 Z2512 57),(R Z5798 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,(R (R Z6560 u28 28) u111 111),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z707 7),(R Z5158 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5512 u93 93),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2857,Z6000,Z2857,Z2857⟩,⟨(R Z4184 u84 84),Z6901,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4904 u84 84),(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨Z1049,Z5276,Z1049,Z1049⟩,⟨(R u121 Z2121 121),Z5607,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6216 u104 104),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4999,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,(R (R Z5359 u90 90) u117 117),Z1375,Z1375⟩,⟨Z2289,(R Z5698 u117 117),Z2289,Z2289⟩,⟨Z3522,Z6400,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z581 76),(R Z5096 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1659,(R Z5430 u93 93),Z1659,Z1659⟩,⟨(R u52 Z2618 52),(R Z5828 u117 117),(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3830,(R Z6664 u111 111),Z3830,Z3830⟩⟩,⟨⟨(R Z780 u12 12),(R Z5180 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u99 Z1846 99),(R (R Z5528 u93 93) u117 117),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6044 u80 80),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R Z4275 u90 90),Z6958,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4927,(R Z7536 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5301,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2180,(R Z5628 u117 117),Z2180,Z2180⟩,⟨Z3341,(R Z6256 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z361 71),Z5040,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u76 Z1439 76),(R Z5380 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2384 126),Z5741,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3620,Z6452,Z3620,Z3620⟩⟩,⟨⟨Z615,(R Z5117 u84 84),Z615,Z615⟩,⟨Z1734,Z5459,Z1734,Z1734⟩,⟨(R u52 Z2675 52),Z5856,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3880,Z6795,Z3880,Z3880⟩⟩,⟨⟨Z859,(R Z5198 u90 90),Z859,Z859⟩,⟨(R Z1920 u117 117),(R Z5551 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),(R Z6090 u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4360,(R Z7031 u111 111),Z4360,Z4360⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4947 u90 90),(R Z7643 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1195,(R (R Z5327 u90 90) u93 93),Z1195,Z1195⟩,⟨(R u99 Z2235 99),Z5651,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3388,(R Z6304 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z430 65),(R Z5063 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R Z5396 u90 90),Z1553,Z1553⟩,⟨Z2425,Z5769,Z2425,Z2425⟩,⟨Z3707,Z6502,Z3707,Z3707⟩⟩,⟨⟨Z653,(R Z5135 u84 84),Z653,Z653⟩,⟨Z1758,Z5485,Z1758,Z1758⟩,⟨Z2826,Z5968,Z2826,Z2826⟩,⟨(R Z4121 u84 84),(R Z6878 u111 111),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩,⟨⟨Z922,(R Z5222 u93 93),Z922,Z922⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5568 u93 93) u117 117),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3031 57),(R Z6130 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4405 u93 93) u117 117),(R Z7185 u111 111),(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4423,(R Z7251 u28 28),(R u1 Z4 1)⟩,⟨Z940,(R Z5228 u93 93),Z940,Z940⟩,⟨(R u7 Z1986 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z6146,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4952 u93 93),(R (R Z7692 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1206,(R (R Z5332 u90 90) u93 93),Z1206,Z1206⟩,⟨Z2245,Z5658,Z2245,Z2245⟩,⟨Z3424,(R Z6316 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z462 u12 12),(R Z5068 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1566,(R Z5401 u90 90),Z1566,Z1566⟩,⟨Z2461,Z5777,Z2461,Z2461⟩,⟨Z3716,Z6520,Z3716,Z3716⟩⟩,⟨⟨(R u30 Z664 30),(R Z5141 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1763,Z5497,Z1763,Z1763⟩,⟨Z2831,Z5978,Z2831,Z2831⟩,⟨(R (R Z4136 u84 84) u93 93),Z6888,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4640,(R Z7398 u80 80),(R u65 Z28 65)⟩,⟨Z982,Z5253,Z982,Z982⟩,⟨Z2054,Z5590,Z2054,Z2054⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6186,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z298,(R Z4978 u93 93),(R Z7791 u111 111),Z298⟩,⟨(R u30 Z1305 30),(R (R Z5348 u90 90) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u76 Z2277 76),Z5685,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3489,(R Z6362 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1606,(R Z5418 u93 93),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z5805,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3762,Z6588,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z719 7),(R Z5165 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R (R Z5517 u93 93) u117 117),Z1818,Z1818⟩,⟨(R (R Z2875 u87 87) u117 117),Z6016,(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩,⟨Z4221,Z6920,Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4909 u84 84),(R Z7507 u104 104),(R u1 Z45 1)⟩,⟨Z1077,Z5285,Z1077,Z1077⟩,⟨Z2131,Z5614,Z2131,Z2131⟩,⟨Z3318,Z6232,Z3318,Z3318⟩⟩,⟨⟨Z334,Z5014,Z334,Z334⟩,⟨Z1384,(R Z5365 u90 90),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5703 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3548,(R Z6412 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5105 u84 84) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1695 65),Z5437,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2658 99),Z5836,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3840,(R Z6688 u104 104),Z3840,Z3840⟩⟩,⟨⟨(R u1 Z817 1),(R Z5185 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5534 u93 93),Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6056,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4288 u90 90),(R Z6987 u104 104),(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4935,(R Z7591 u28 28),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),(R (R Z5313 u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2188,(R Z5634 u117 117),Z2188,Z2188⟩,⟨Z3357,Z6272,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),(R Z5047 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5385 u90 90),Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z5754,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3663,Z6464,Z3663,Z3663⟩⟩,⟨⟨Z625,(R Z5122 u84 84),Z625,Z625⟩,⟨Z1741,Z5471,Z1741,Z1741⟩,⟨(R u52 Z2680 52),Z5868,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3886,(R Z6808 u28 28),Z3886,Z3886⟩⟩,⟨⟨Z882,(R Z5203 u90 90),Z882,Z882⟩,⟨Z1925,(R Z5556 u93 93),Z1925,Z1925⟩,⟨(R u121 Z2964 121),Z6108,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4376 u93 93),Z7064,(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4467,(R Z7295 u80 80),(R u1 Z10 1)⟩,⟨Z958,(R Z5232 u93 93),Z958,Z958⟩,⟨(R u7 Z1997 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3056 121),Z6154,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z269,(R Z4966 u93 93),(R (R Z7736 u28 28) u104 104),Z269⟩,⟨Z1224,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1224,Z1224⟩,⟨Z2253,Z5665,Z2253,Z2253⟩,⟨Z3430,(R (R Z6330 u80 80) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z479 76),(R Z5072 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1577,(R Z5406 u90 90),Z1577,Z1577⟩,⟨(R (R Z2477 u46 46) u64 64),Z5788,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3729,(R Z6536 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z696,(R Z5148 u84 84),Z696,Z696⟩,⟨(R u99 Z1796 99),(R Z5503 u117 117),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2837,Z5986,Z2837,Z2837⟩,⟨(R Z4164 u84 84),Z6892,(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4700,(R (R Z7434 u28 28) u80 80),(R u65 Z32 65)⟩,⟨Z1023,Z5262,Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R Z5594 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z6196 u28 28),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4985,(R Z7841 u111 111),(R u7 Z308 7)⟩,⟨(R Z1363 u28 28),(R Z5352 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2282,Z5691,Z2282,Z2282⟩,⟨Z3501,Z6378,Z3501,Z3501⟩⟩,⟨⟨Z532,(R (R Z5088 u84 84) u93 93),Z532,Z532⟩,⟨(R u30 Z1620 30),(R Z5422 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5815,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3803,(R Z6610 u104 104),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z725 7),(R Z5169 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u52 Z1832 52),(R Z5521 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2884 52),Z6030,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R Z4256 u90 90),(R Z6934 u80 80),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4915 u84 84),(R Z7517 u104 104),(R u65 Z65 65)⟩,⟨Z1103,Z5291,Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),Z5618,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3322,Z6240,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z338 7),Z5027,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,(R Z5371 u90 90),Z1390,Z1390⟩,⟨(R Z2344 u111 111),Z5707,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3572,(R Z6430 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5109 u84 84) u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1703 65),Z5446,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2668 52),Z5844,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3860,Z6700,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z845 65),(R Z5190 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,(R Z5542 u93 93),Z1885,Z1885⟩,⟨(R u121 Z2952 121),(R Z6064 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4307 u90 90),(R Z6995 u28 28),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4939 u90 90),(R Z7596 u28 28),(R u76 Z178 76)⟩,⟨(R u7 Z1146 7),(R Z5318 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2213 u35 35),Z5642,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3375,(R Z6284 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R Z5053 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5389 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2404,Z5759,Z2404,Z2404⟩,⟨Z3675,Z6480,Z3675,Z3675⟩⟩,⟨⟨Z638,(R Z5127 u84 84),Z638,Z638⟩,⟨Z1750,Z5478,Z1750,Z1750⟩,⟨(R u52 Z2684 52),Z5954,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨(R Z4060 u90 90),(R Z6839 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨Z909,(R Z5207 u90 90),Z909,Z909⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5560 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3018,Z6116,Z3018,Z3018⟩,⟨(R Z4387 u93 93),(R Z7078 u80 80),(R Z4387 u93 93),(R Z4387 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4496,(R Z7306 u80 80),(R u1 Z15 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5240,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2035,(R (R Z5581 u93 93) u117 117),Z2035,Z2035⟩,⟨(R u121 Z3060 121),Z6170,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z288,(R Z4970 u93 93),(R (R Z7743 u28 28) u104 104),Z288⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5340 u90 90),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2264 u12 12),Z5671,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3446,(R (R Z6338 u80 80) u111 111),Z3446,Z3446⟩⟩,⟨⟨Z493,(R (R Z5076 u84 84) u90 90),Z493,Z493⟩,⟨Z1586,(R Z5410 u90 90),Z1586,Z1586⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),Z5795,(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3738,(R (R Z6550 u28 28) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R Z703 u94 94),(R Z5155 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 Z1803 99),(R Z5509 u93 93),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2849,Z5994,Z2849,Z2849⟩,⟨(R Z4177 u84 84),Z6897,(R Z4177 u84 84),(R Z4177 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4724,(R Z7457 u80 80),(R u1 Z36 1)⟩,⟨Z1044,Z5268,Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z5601,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6210,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4991,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R Z5356 u90 90),Z1372,Z1372⟩,⟨(R u76 Z2286 76),Z5695,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3517,Z6386,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z575 76),(R Z5092 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5426 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2611 u118 118),Z5820,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3824,(R Z6654 u104 104),Z3824,Z3824⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5176 u84 84),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1836,(R Z5525 u93 93),Z1836,Z1836⟩,⟨(R (R Z2902 u54 54) u64 64),Z6038,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4264 u90 90),(R Z6949 u28 28),(R Z4264 u90 90),(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4921 u90 90),(R (R Z7526 u28 28) u104 104),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),Z5296,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2171,Z5625,Z2171,Z2171⟩,⟨Z3335,Z6248,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z342 7),Z5034,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1426 76),(R Z5377 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2377 126),Z5733,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3610,(R Z6440 u111 111),Z3610,Z3610⟩⟩,⟨⟨Z603,(R (R Z5113 u84 84) u93 93),Z603,Z603⟩,⟨Z1724,Z5452,Z1724,Z1724⟩,⟨(R u52 Z2672 52),Z5852,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3866,(R Z6779 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5194 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,(R Z5548 u93 93),Z1895,Z1895⟩,⟨(R u121 Z2956 121),(R Z6082 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4328,(R Z7022 u104 104),Z4328,Z4328⟩⟩⟩,⟨⟨⟨Z194,(R Z4944 u90 90),Z7635,Z194⟩,⟨Z1187,(R Z5324 u90 90),Z1187,Z1187⟩,⟨(R u99 Z2223 99),(R Z5647 u117 117),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3384,(R Z6298 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5059 u84 84) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5393 u90 90) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2417,Z5763,Z2417,Z2417⟩,⟨Z3692,(R Z6494 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R Z650 u93 93),(R Z5132 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1754,Z5482,Z1754,Z1754⟩,⟨(R (R Z2740 u54 54) u61 61),Z5962,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4092,(R Z6858 u104 104),Z4092,Z4092⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5214,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1968,(R Z5564 u93 93),Z1968,Z1968⟩,⟨(R u57 Z3022 57),Z6124,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4396 u93 93),(R Z7158 u104 104),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4528,Z7332,(R u65 Z20 65)⟩,⟨(R u52 Z974 52),Z5246,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2044,(R Z5585 u93 93),Z2044,Z2044⟩,⟨(R (R Z3119 u116 116) u128 128),Z6178,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z294,(R Z4974 u93 93),(R (R Z7762 u28 28) u104 104),Z294⟩,⟨(R u57 Z1250 57),(R Z5344 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2272 76),Z5679,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3470,Z6352,Z3470,Z3470⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5080 u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R Z5414 u90 90) u117 117),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u57 Z2518 57),Z5799,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R Z6568 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z710 7),(R Z5159 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5513 u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2859,Z6008,Z2859,Z2859⟩,⟨(R Z4187 u84 84),Z6903,(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4905 u84 84) u90 90),(R Z7496 u104 104),(R u1 Z40 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5277,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2123 121),Z5608,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3259 u128 128),Z6218,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z5000,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1376,(R Z5360 u90 90),Z1376,Z1376⟩,⟨Z2295,Z5699,Z2295,Z2295⟩,⟨Z3524,Z6404,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z582 76),(R Z5101 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1666 1),Z5432,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2620 52),Z5829,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3833,Z6672,Z3833,Z3833⟩⟩,⟨⟨Z782,(R Z5181 u84 84),Z782,Z782⟩,⟨(R u99 Z1848 99),(R Z5529 u93 93),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6046,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,⟨(R Z4276 u90 90),(R Z6961 u28 28),(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4928,(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5302,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2183,Z5629,Z2183,Z2183⟩,⟨Z3351,Z6258,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),Z5042,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5381 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z5744,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3633,(R Z6454 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z618,(R Z5118 u84 84),Z618,Z618⟩,⟨Z1735,Z5461,Z1735,Z1735⟩,⟨(R u52 Z2676 52),Z5860,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3881,(R Z6796 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z864,(R Z5199 u90 90),Z864,Z864⟩,⟨(R Z1921 u117 117),(R Z5552 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),(R Z6092 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4364,Z7037,Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4948 u90 90) u117 117),(R (R Z7647 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R (R Z5328 u90 90) u93 93),Z1197,Z1197⟩,⟨(R Z2238 u111 111),Z5652,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3390,(R Z6308 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z431 65),(R Z5064 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,(R Z5397 u90 90),Z1554,Z1554⟩,⟨Z2426,Z5771,Z2426,Z2426⟩,⟨Z3708,Z6512,Z3708,Z3708⟩⟩,⟨⟨Z654,(R Z5136 u84 84),Z654,Z654⟩,⟨Z1759,Z5487,Z1759,Z1759⟩,⟨Z2827,(R Z5970 u80 80),Z2827,Z2827⟩,⟨(R Z4123 u84 84),Z6884,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z924,(R Z5223 u93 93),Z924,Z924⟩,⟨(R Z1975 u118 118),(R Z5569 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3032 57),(R Z6132 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4408 u93 93) u117 117),Z7203,(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4440,(R (R Z7252 u28 28) u104 104),(R u1 Z5 1)⟩,⟨Z941,(R Z5229 u93 93),Z941,Z941⟩,⟨(R u7 Z1987 7),(R Z5574 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),Z6148,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z247,Z4953,(R (R Z7694 u28 28) u111 111),Z247⟩,⟨Z1207,(R (R Z5333 u90 90) u93 93),Z1207,Z1207⟩,⟨Z2247,Z5661,Z2247,Z2247⟩,⟨Z3425,(R Z6318 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5069 u84 84) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1568,(R Z5402 u90 90),Z1568,Z1568⟩,⟨Z2463,Z5781,Z2463,Z2463⟩,⟨Z3719,(R Z6524 u111 111),Z3719,Z3719⟩⟩,⟨⟨(R u30 Z666 30),(R Z5142 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1764,Z5498,Z1764,Z1764⟩,⟨Z2833,Z5980,Z2833,Z2833⟩,⟨(R Z4144 u84 84),Z6889,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4648,(R Z7402 u80 80),(R u65 Z29 65)⟩,⟨(R u52 Z983 52),Z5255,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2055,Z5591,Z2055,Z2055⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6188,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4979,(R Z7808 u104 104),(R u7 Z304 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5349 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2278 76),Z5686,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3495,(R Z6364 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5085 u84 84) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u30 Z1608 30),(R Z5419 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2548 121),Z5806,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,(R Z6592 u111 111),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z720 7),(R Z5166 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R Z5518 u93 93),Z1829,Z1829⟩,⟨(R Z2876 u87 87),(R Z6018 u111 111),(R Z2876 u87 87),(R Z2876 u87 87)⟩,⟨Z4224,Z6923,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4910 u84 84),Z7508,(R u65 Z62 65)⟩,⟨Z1079,(R Z5288 u117 117),Z1079,Z1079⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨Z3319,(R Z6234 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z335 7),Z5015,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,(R Z5366 u90 90),Z1386,Z1386⟩,⟨Z2330,(R Z5704 u117 117),Z2330,Z2330⟩,⟨Z3550,Z6416,Z3550,Z3550⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5106 u84 84) u93 93),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5438,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2659 99),Z5838,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3854,(R Z6690 u111 111),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z823 1),(R Z5186 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,(R Z5539 u93 93),Z1876,Z1876⟩,⟨(R u121 Z2949 121),Z6058,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4295 u90 90),Z6988,(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨Z164,Z4936,(R (R Z7592 u28 28) u104 104),Z164⟩,⟨(R u7 Z1141 7),(R Z5314 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z5636,Z2189,Z2189⟩,⟨Z3359,(R Z6276 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z392 1),Z5048,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5386 u90 90) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2394 126),Z5755,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3666,Z6472,Z3666,Z3666⟩⟩,⟨⟨Z626,(R (R Z5123 u84 84) u117 117),Z626,Z626⟩,⟨Z1744,Z5472,Z1744,Z1744⟩,⟨(R u52 Z2681 52),(R Z5869 u117 117),(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨(R Z4052 u84 84),(R Z6813 u104 104),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z885,(R (R Z5204 u90 90) u117 117),Z885,Z885⟩,⟨Z1928,(R Z5557 u93 93),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6110 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4380 u93 93),Z7067,(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4477,(R Z7298 u80 80),(R u1 Z11 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5233 u93 93),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5578 u93 93),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z3057 121),(R Z6158 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z270,(R Z4967 u93 93),(R Z7737 u28 28),Z270⟩,⟨Z1228,(R (R Z5337 u90 90) u93 93),Z1228,Z1228⟩,⟨Z2254,Z5666,Z2254,Z2254⟩,⟨Z3441,(R (R Z6332 u80 80) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5073 u84 84) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1578,(R Z5407 u90 90),Z1578,Z1578⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z5789,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3733,(R Z6538 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5150 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u99 Z1797 99),(R Z5505 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2839,Z5988,Z2839,Z2839⟩,⟨(R Z4168 u84 84),Z6893,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4704,(R (R Z7444 u28 28) u80 80),(R u65 Z33 65)⟩,⟨Z1027,Z5265,Z1027,Z1027⟩,⟨(R u57 Z2089 57),Z5595,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3211,Z6198,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z309 7),Z4986,(R (R Z7843 u104 104) u111 111),(R u7 Z309 7)⟩,⟨Z1368,(R Z5353 u90 90),Z1368,Z1368⟩,⟨(R u76 Z2283 76),Z5692,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3503,Z6380,Z3503,Z3503⟩⟩,⟨⟨Z538,(R Z5089 u84 84),Z538,Z538⟩,⟨Z1637,(R Z5423 u93 93),Z1637,Z1637⟩,⟨Z2596,Z5816,Z2596,Z2596⟩,⟨Z3805,Z6614,Z3805,Z3805⟩⟩,⟨⟨(R u71 Z742 71),(R Z5171 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,(R Z5522 u93 93),Z1833,Z1833⟩,⟨(R u52 Z2885 52),Z6032,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z6937 u80 80),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4916 u84 84),Z7518,(R u65 Z66 65)⟩,⟨Z1105,Z5292,Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z5619,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3324,Z6242,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z339 7),Z5029,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,(R Z5373 u90 90),Z1391,Z1391⟩,⟨(R Z2345 u111 111),Z5712,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3574,(R Z6432 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5110 u84 84) u93 93),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1704 65),Z5447,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2669 52),Z5846,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3861,(R Z6708 u111 111),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z847 65),(R Z5191 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z5544 u93 93),Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z6068,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4308 u90 90),(R (R Z6996 u28 28) u104 104),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4940 u90 90),(R Z7627 u111 111),(R u76 Z182 76)⟩,⟨(R u7 Z1148 7),(R Z5321 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2214 u35 35),(R Z5643 u117 117),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3376,Z6292,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),Z5054,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5390 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2407,Z5760,Z2407,Z2407⟩,⟨Z3689,(R Z6484 u111 111),Z3689,Z3689⟩⟩,⟨⟨(R Z646 u93 93),(R Z5128 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1751,Z5479,Z1751,Z1751⟩,⟨(R u52 Z2685 52),Z5956,(R u52 Z2685 52),(R u52 Z2685 52)⟩,⟨(R Z4067 u93 93),(R Z6840 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5208 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5561 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3019 57),Z6118,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4388 u93 93),(R Z7081 u80 80),(R Z4388 u93 93),(R Z4388 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4504,Z7308,(R u1 Z16 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5241,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2036,(R (R Z5582 u93 93) u117 117),Z2036,Z2036⟩,⟨Z3071,Z6172,Z3071,Z3071⟩⟩,⟨⟨Z289,(R Z4971 u93 93),(R (R Z7754 u28 28) u104 104),Z289⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5341 u90 90),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2267 u12 12),Z5672,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3447,(R (R Z6340 u80 80) u111 111),Z3447,Z3447⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5077 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1589,(R Z5411 u90 90),Z1589,Z1589⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z5796,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3739,(R (R Z6552 u28 28) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5156 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u99 Z1805 99),(R Z5510 u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2850,Z5996,Z2850,Z2850⟩,⟨(R Z4179 u84 84),(R Z6898 u111 111),(R Z4179 u84 84),(R Z4179 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4728,(R (R Z7458 u80 80) u111 111),(R u1 Z37 1)⟩,⟨Z1046,Z5270,Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z5602,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6212,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4995,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R Z5357 u90 90),Z1373,Z1373⟩,⟨(R u76 Z2287 76),Z5696,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3519,(R Z6390 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z576 76),(R Z5094 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5427 u93 93) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2612 u116 116) u118 118),Z5822,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3825,(R Z6656 u104 104),Z3825,Z3825⟩⟩,⟨⟨Z774,(R Z5178 u84 84),Z774,Z774⟩,⟨(R u52 Z1837 52),(R Z5526 u93 93),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z6040,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨(R Z4267 u90 90),Z6950,(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4923 u93 93),(R (R Z7528 u28 28) u111 111),(R u65 Z70 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5297,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2173,Z5626,Z2173,Z2173⟩,⟨Z3337,Z6252,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z343 7),Z5035,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1427,(R (R Z5378 u90 90) u117 117),Z1427,Z1427⟩,⟨(R u126 Z2380 126),Z5736,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3611,Z6448,Z3611,Z3611⟩⟩,⟨⟨Z606,(R (R Z5114 u84 84) u93 93),Z606,Z606⟩,⟨Z1726,Z5456,Z1726,Z1726⟩,⟨(R u52 Z2673 52),Z5854,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3868,(R Z6780 u80 80),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z854 65),(R Z5195 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R Z5549 u93 93),Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R Z6084 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4340,Z7026,Z4340,Z4340⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4945 u90 90),(R Z7638 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1191,(R Z5325 u90 90),Z1191,Z1191⟩,⟨(R u99 Z2224 99),(R Z5648 u117 117),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3385,(R Z6300 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z427 65),(R Z5060 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5394 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2422,Z5765,Z2422,Z2422⟩,⟨Z3694,(R Z6496 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R Z651 u93 93),(R Z5133 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1755,Z5483,Z1755,Z1755⟩,⟨(R (R Z2744 u54 54) u61 61),Z5964,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4108 u117 117),Z6859,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z917,Z5216,Z917,Z917⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5565 u93 93),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3029 57),Z6126,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4403 u93 93),(R Z7173 u80 80),(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4544,(R (R Z7357 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z976,Z5248,Z976,Z976⟩,⟨Z2047,(R Z5586 u93 93),Z2047,Z2047⟩,⟨(R Z3120 u128 128),Z6180,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z295,(R (R Z4975 u93 93) u117 117),(R (R Z7767 u28 28) u111 111),Z295⟩,⟨(R u121 Z1276 121),(R Z5345 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2273,Z5680,Z2273,Z2273⟩,⟨Z3471,Z6356,Z3471,Z3471⟩⟩,⟨⟨Z519,(R (R Z5081 u84 84) u90 90),Z519,Z519⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5415 u90 90),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R u121 Z2535 121),Z5800,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3757,Z6572,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z713 7),(R Z5160 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5514 u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2868,(R Z6010 u104 104),Z2868,Z2868⟩,⟨(R Z4188 u84 84),Z6905,(R Z4188 u84 84),(R Z4188 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4906 u84 84),(R Z7498 u111 111),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5278,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),Z5610,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6220,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z5002,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1377,(R Z5361 u90 90),Z1377,Z1377⟩,⟨Z2310,Z5700,Z2310,Z2310⟩,⟨Z3545,Z6406,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5102 u84 84) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5433,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2651 99),Z5831,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3835,(R Z6674 u104 104),Z3835,Z3835⟩⟩,⟨⟨(R Z783 u12 12),(R Z5182 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 Z1853 99),(R Z5530 u93 93),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u57 Z2939 57),Z6048,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4279 u90 90),(R Z6972 u28 28),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4929,(R Z7578 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2185,Z5631,Z2185,Z2185⟩,⟨Z3352,Z6260,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z366 71),Z5044,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1449 30),(R Z5382 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2388 126),Z5746,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3635,(R Z6456 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z620,(R Z5119 u84 84),Z620,Z620⟩,⟨Z1736,Z5463,Z1736,Z1736⟩,⟨(R u52 Z2677 52),(R Z5864 u117 117),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3882,(R Z6801 u104 104),Z3882,Z3882⟩⟩,⟨⟨Z875,(R Z5200 u90 90),Z875,Z875⟩,⟨(R Z1922 u117 117),(R Z5553 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),Z6100,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4371 u93 93),Z7055,(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4949 u90 90),(R Z7651 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1200,(R (R Z5329 u90 90) u93 93),Z1200,Z1200⟩,⟨Z2242,Z5655,Z2242,Z2242⟩,⟨Z3413,(R (R Z6310 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z436,(R Z5065 u84 84),Z436,Z436⟩,⟨Z1557,(R Z5398 u90 90),Z1557,Z1557⟩,⟨Z2427,Z5772,Z2427,Z2427⟩,⟨Z3710,(R Z6514 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u30 Z655 30),(R Z5137 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1760,Z5489,Z1760,Z1760⟩,⟨Z2828,(R Z5972 u80 80),Z2828,Z2828⟩,⟨(R Z4124 u84 84),Z6885,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨Z926,(R Z5225 u93 93),Z926,Z926⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5570 u93 93),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3033 57),Z6134,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4412 u93 93),Z7204,(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4443,(R Z7262 u111 111),(R u1 Z6 1)⟩,⟨Z942,(R Z5230 u93 93),Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z5575 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z6150 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z267,Z4960,(R Z7696 u28 28),Z267⟩,⟨Z1222,(R (R Z5334 u90 90) u93 93),Z1222,Z1222⟩,⟨Z2248,Z5662,Z2248,Z2248⟩,⟨Z3427,(R Z6326 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z470 76),(R Z5070 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1571,(R Z5403 u90 90),Z1571,Z1571⟩,⟨Z2472,Z5782,Z2472,Z2472⟩,⟨Z3725,Z6530,Z3725,Z3725⟩⟩,⟨⟨(R u30 Z669 30),(R Z5143 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u99 Z1792 99),(R Z5499 u117 117),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2834,Z5982,Z2834,Z2834⟩,⟨(R Z4156 u84 84),Z6890,(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4667,(R (R Z7413 u28 28) u80 80),(R u65 Z30 65)⟩,⟨(R u52 Z986 52),Z5256,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2056,Z5592,Z2056,Z2056⟩,⟨(R u126 Z3198 126),Z6192,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4981,(R (R Z7834 u104 104) u111 111),(R u7 Z305 7)⟩,⟨Z1341,(R Z5350 u90 90),Z1341,Z1341⟩,⟨Z2279,Z5687,Z2279,Z2279⟩,⟨Z3498,Z6368,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5086 u84 84) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u30 Z1609 30),(R Z5420 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2560,Z5810,Z2560,Z2560⟩,⟨Z3782,Z6600,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z722 7),(R Z5167 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1830 52),(R Z5519 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6020 u111 111),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z4244,Z6924,Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4913 u84 84),(R Z7512 u28 28),(R u65 Z63 65)⟩,⟨Z1082,Z5289,Z1082,Z1082⟩,⟨Z2151,Z5616,Z2151,Z2151⟩,⟨Z3320,(R Z6236 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z336 7),Z5019,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,(R Z5367 u90 90),Z1388,Z1388⟩,⟨Z2339,Z5705,Z2339,Z2339⟩,⟨Z3551,Z6418,Z3551,Z3551⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5107 u84 84) u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5439 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2661 u116 116),Z5841,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3858,(R Z6692 u111 111),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5187 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1877,(R Z5540 u93 93),Z1877,Z1877⟩,⟨(R u121 Z2950 121),Z6060,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4300 u90 90) u117 117),(R Z6992 u28 28),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4937 u90 90),(R Z7593 u28 28),(R Z165 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5315 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,Z5637,Z2196,Z2196⟩,⟨Z3372,Z6278,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),Z5049,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5387 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2396,Z5756,Z2396,Z2396⟩,⟨Z3671,(R Z6476 u104 104),Z3671,Z3671⟩⟩,⟨⟨Z629,(R Z5124 u84 84),Z629,Z629⟩,⟨Z1746,Z5473,Z1746,Z1746⟩,⟨(R u52 Z2682 52),(R Z5871 u117 117),(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z4056,(R Z6815 u111 111),Z4056,Z4056⟩⟩,⟨⟨Z887,(R Z5205 u90 90),Z887,Z887⟩,⟨Z1931,(R Z5558 u93 93),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6112 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4383 u93 93),(R Z7070 u80 80),(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4485,(R Z7299 u80 80),(R u1 Z12 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5234 u93 93),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u71 Z2019 71),(R Z5579 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),(R Z6160 u111 111),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z271,(R Z4968 u93 93),(R Z7740 u28 28),Z271⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5338 u90 90) u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2256,Z5667,Z2256,Z2256⟩,⟨Z3443,(R Z6334 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z484,(R (R (R Z5074 u84 84) u90 90) u93 93),Z484,Z484⟩,⟨Z1579,(R (R Z5408 u90 90) u117 117),Z1579,Z1579⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z5792 u117 117),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3735,(R Z6546 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5151 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u99 Z1799 99),Z5507,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2846,(R Z5990 u28 28),Z2846,Z2846⟩,⟨(R Z4172 u84 84),Z6895,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4712 u117 117),(R (R (R Z7448 u28 28) u80 80) u104 104),(R (R u65 Z34 65) u67 67)⟩,⟨Z1032,Z5266,Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z5596,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,Z6200,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z314 7),(R Z4987 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1369,(R Z5354 u90 90),Z1369,Z1369⟩,⟨(R u76 Z2284 76),Z5693,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3505,(R Z6382 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z545 u67 67),(R Z5090 u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5424 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5818,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3806,(R Z6620 u111 111),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z745 71),(R Z5172 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1834 52),(R Z5523 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2888,Z6034,Z2888,Z2888⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z6938 u80 80),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4918 u84 84),(R Z7522 u28 28),(R u65 Z67 65)⟩,⟨Z1108,Z5293,Z1108,Z1108⟩,⟨Z2164,Z5622,Z2164,Z2164⟩,⟨Z3326,Z6244,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),(R Z5032 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,(R Z5375 u90 90),Z1392,Z1392⟩,⟨Z2346,Z5725,Z2346,Z2346⟩,⟨Z3579,Z6434,Z3579,Z3579⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1712,Z5448,Z1712,Z1712⟩,⟨(R u52 Z2670 52),Z5850,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3863,Z6713,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z849 65),(R Z5192 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5546 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2954 121),Z6070,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4316 u93 93),(R Z6997 u28 28),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4942 u90 90),(R Z7631 u111 111),(R u76 Z185 76)⟩,⟨(R u7 Z1149 7),(R Z5322 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 Z2217 99),Z5644,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3380,(R Z6294 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5057 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5391 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2411,Z5761,Z2411,Z2411⟩,⟨Z3690,Z6490,Z3690,Z3690⟩⟩,⟨⟨Z647,(R Z5130 u84 84),Z647,Z647⟩,⟨Z1752,Z5480,Z1752,Z1752⟩,⟨(R u52 Z2686 52),Z5958,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨(R Z4068 u93 93),(R (R Z6843 u28 28) u104 104),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5209,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,(R (R Z5562 u93 93) u117 117),Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z6120,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4391 u93 93),(R Z7097 u28 28),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4508,Z7309,(R u1 Z17 1)⟩,⟨Z971,(R Z5243 u117 117),Z971,Z971⟩,⟨Z2041,(R (R Z5583 u93 93) u117 117),Z2041,Z2041⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6174 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z290,(R Z4972 u93 93),(R (R Z7759 u28 28) u104 104),Z290⟩,⟨(R u57 Z1239 57),(R Z5342 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2268 u12 12),Z5673,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3449,(R Z6348 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5078 u84 84) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1598,(R (R Z5412 u90 90) u117 117),Z1598,Z1598⟩,⟨(R u57 Z2509 57),Z5797,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3750,(R Z6554 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z705,(R Z5157 u84 84),Z705,Z705⟩,⟨(R u99 Z1808 99),(R Z5511 u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2856,Z5998,Z2856,Z2856⟩,⟨(R Z4180 u84 84),Z6900,(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4732,Z7490,(R u1 Z38 1)⟩,⟨Z1047,Z5275,Z1047,Z1047⟩,⟨(R u121 Z2119 121),Z5603,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3255,(R Z6214 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z320 71),Z4997,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1374,(R Z5358 u90 90),Z1374,Z1374⟩,⟨(R u76 Z2288 76),Z5697,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3521,(R Z6392 u111 111),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z580 76),(R Z5095 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5429 u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2613,Z5823,Z2613,Z2613⟩,⟨Z3829,Z6660,Z3829,Z3829⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5179 u84 84) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 Z1838 52),(R Z5527 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6042 u80 80),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨(R Z4272 u90 90),Z6955,(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4924,Z7535,(R u65 Z71 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5298,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2177,Z5627,Z2177,Z2177⟩,⟨Z3339,(R Z6254 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z344 7),Z5036,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u76 Z1430 76),(R Z5379 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2382 126),Z5738,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,Z6450,Z3613,Z3613⟩⟩,⟨⟨Z609,(R Z5115 u84 84),Z609,Z609⟩,⟨Z1729,Z5457,Z1729,Z1729⟩,⟨(R u52 Z2674 52),Z5855,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3875,Z6793,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z856 65),(R Z5196 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R Z5550 u93 93),Z1919,Z1919⟩,⟨(R u121 Z2958 121),Z6086,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4356 u117 117),(R Z7030 u104 104),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4946 u90 90),Z7639,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R Z5326 u90 90),Z1193,Z1193⟩,⟨(R u99 Z2230 99),(R Z5649 u117 117),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3386,(R Z6302 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z428 65),(R Z5061 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5395 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2423,Z5768,Z2423,Z2423⟩,⟨Z3696,Z6500,Z3696,Z3696⟩⟩,⟨⟨Z652,(R (R Z5134 u84 84) u117 117),Z652,Z652⟩,⟨Z1757,(R Z5484 u117 117),Z1757,Z1757⟩,⟨Z2825,Z5966,Z2825,Z2825⟩,⟨Z4112,(R Z6874 u104 104),Z4112,Z4112⟩⟩,⟨⟨Z919,Z5221,Z919,Z919⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5567 u93 93),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3030 57),Z6128,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4404 u93 93),Z7179,(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4555,(R Z7367 u111 111),(R u65 Z22 65)⟩,⟨(R u52 Z977 52),Z5251,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2052,Z5587,Z2052,Z2052⟩,⟨(R Z3121 u116 116),Z6182,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z296,(R Z4976 u93 93),(R Z7787 u104 104),Z296⟩,⟨(R u121 Z1277 121),(R Z5346 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2275 76),Z5681,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3472,Z6358,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5082 u84 84) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1604 u87 87),(R Z5416 u90 90),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u121 Z2541 121),Z5801,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3758,Z6580,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z714 7),(R Z5163 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5515 u93 93),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2873 u87 87) u117 117),(R Z6012 u104 104),(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,⟨(R Z4192 u90 90),Z6906,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4907 u84 84) u93 93),(R Z7502 u28 28),(R u1 Z42 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5279,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2126 121),Z5612,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z6222 u111 111),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z5005,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,(R Z5362 u90 90),Z1379,Z1379⟩,⟨(R (R Z2316 u46 46) u61 61),Z5701,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,Z6408,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5103 u84 84) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1692 65),Z5434,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2655 99),(R Z5832 u117 117),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3837,(R (R Z6680 u104 104) u111 111),Z3837,Z3837⟩⟩,⟨⟨Z811,(R (R Z5183 u84 84) u117 117),Z811,Z811⟩,⟨Z1859,(R Z5531 u93 93),Z1859,Z1859⟩,⟨(R u57 Z2940 57),Z6050,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4283 u90 90),Z6976,(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨Z141,Z4930,(R Z7588 u28 28),Z141⟩,⟨(R u7 Z1135 7),(R Z5307 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2186,Z5632,Z2186,Z2186⟩,⟨Z3353,Z6262,Z3353,Z3353⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5045,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u30 Z1450 30),(R Z5383 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2390 126),Z5750,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3641,Z6460,Z3641,Z3641⟩⟩,⟨⟨Z621,(R Z5120 u84 84),Z621,Z621⟩,⟨Z1739,Z5466,Z1739,Z1739⟩,⟨(R u52 Z2678 52),Z5866,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3883,(R Z6803 u111 111),Z3883,Z3883⟩⟩,⟨⟨Z877,(R Z5201 u90 90),Z877,Z877⟩,⟨(R Z1923 u117 117),(R Z5554 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),Z6102,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4372 u93 93),Z7056,(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4950 u90 90),Z7674,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R (R Z5330 u90 90) u93 93),Z1203,Z1203⟩,⟨Z2243,Z5656,Z2243,Z2243⟩,⟨Z3415,(R (R Z6312 u28 28) u80 80),Z3415,Z3415⟩⟩,⟨⟨Z440,(R Z5066 u84 84),Z440,Z440⟩,⟨Z1558,(R (R Z5399 u90 90) u117 117),Z1558,Z1558⟩,⟨Z2454,Z5773,Z2454,Z2454⟩,⟨Z3712,(R Z6516 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z657,(R Z5138 u84 84),Z657,Z657⟩,⟨Z1761,Z5491,Z1761,Z1761⟩,⟨Z2829,Z5974,Z2829,Z2829⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z6886 u80 80),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨Z935,(R Z5226 u93 93),Z935,Z935⟩,⟨Z1977,(R Z5571 u93 93),Z1977,Z1977⟩,⟨(R u57 Z3034 57),Z6136,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4415 u93 93),(R Z7217 u28 28),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35174 ok35174)
