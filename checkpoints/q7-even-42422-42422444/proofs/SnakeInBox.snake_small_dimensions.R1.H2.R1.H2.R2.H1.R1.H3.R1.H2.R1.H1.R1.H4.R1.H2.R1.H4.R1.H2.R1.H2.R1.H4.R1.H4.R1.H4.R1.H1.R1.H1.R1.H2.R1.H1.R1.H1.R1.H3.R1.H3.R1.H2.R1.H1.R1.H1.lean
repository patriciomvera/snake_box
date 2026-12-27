import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s24666 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 112162400469046) (lf 286725) (lf 286725)) (node (lf 4362477585) (lf 891789696731086860) (lf 4362477585) (lf 4362477585)) (lf 52232775720983) (lf 3547567)) (node (node (lf 1140957193) (lf 136353669906516) (lf 1140957193) (lf 1140957193)) (node (lf 4362592311) (lf 7969759141945038684196) (lf 4362592311) (lf 4362592311)) (lf 23623041056) (lf 3211591)) (node (node (lf 88521223397517) (lf 1130525562327777302) (lf 88521223397517) (lf 88521223397517)) (lf 125907840311429) (lf 61030076801099) (lf 116558702215196)) (node (node (lf 3691307043) (lf 1130511271360757822) (lf 3691307043) (lf 3691307043)) (lf 1495254455082844172) (lf 17248952497) (lf 9150359765465805717532))) (node (node (node (lf 4630585349) (lf 9150503900445091135552) (lf 4630585349) (lf 4630585349)) (node (lf 12282388643) (lf 7969714092754625363980) (lf 12282388643) (lf 12282388643)) (lf 9076798002144061571222) (lf 3293455)) (node (node (lf 1204243) (lf 1130493675550572552) (lf 1204243) (lf 1204243)) (node (lf 106115691389089) (lf 1071957877524906022) (lf 106115691389089) (lf 106115691389089)) (lf 59930162520133) (lf 3359067)) (node (node (lf 4228112407) (lf 1130494776672829472) (lf 4228112407) (lf 4228112407)) (lf 127008023060679) (lf 7315693645) (lf 1409068)) (node (node (lf 162730942431240) (lf 630578715964833800) (lf 162730942431240) (lf 162730942431240)) (lf 7449731147) (lf 1126035161941164210) (lf 9150611967044938924060))) (node (node (node (lf 1188989885118226436) (lf 7896161336625625464904) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 101717107957927) (lf 972865486348091412) (lf 101717107957927) (lf 101717107957927)) (lf 119311441764553) (lf 3227943)) (node (node (lf 1252030385236402194) (lf 1130491476795719692) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 5033746499) (lf 7305793455477668479024) (lf 5033746499) (lf 5033746499)) (lf 16040911075) (lf 3162479)) (node (node (lf 10625612834976808796176) (lf 1130525563267301412) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 13490512069) (lf 62129856897071) (lf 125358016593996)) (node (node (lf 26941055082509) (lf 828750301493461000) (lf 26941055082509) (lf 26941055082509)) (lf 16174915785) (lf 1693419988264583256) (lf 9150449846254446313516))) (node (node (node (lf 112711552835717) (lf 8855464088253328293964) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622839) (lf 828753601236353050) (lf 16711622839) (lf 16711622839)) (lf 14832738461) (lf 3391803)) (node (node (lf 86871888846994) (lf 138000118136852) (lf 86871888846994) (lf 86871888846994)) (node (lf 55531042086981) (lf 8781623061066245931070) (lf 55531042086981) (lf 55531042086981)) (lf 16711999717) (lf 3539321)) (node (node (lf 11476983971) (lf 1130512369530224682) (lf 11476983971) (lf 11476983971)) (lf 5167996995) (lf 1974385) (lf 136354743648356)) (node (node (lf 1062946280693858444) (lf 8191210127429340741640) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14430134467) (lf 2105565) (lf 8855464070661142249516)))) (node (node (node (node (lf 1161964990027153412) (lf 117659958689846) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 106114751766673) (lf 1071933684510261260) (lf 106114751766673) (lf 106114751766673)) (lf 122610110881991) (lf 3227913)) (node (node (lf 3288473609) (lf 131956697071716) (lf 3288473609) (lf 3288473609)) (node (lf 11732417495893667069982) (lf 8191210142822503530532) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7181492323) (lf 3457353)) (node (node (lf 120957017759898) (lf 1130494776270176282) (lf 120957017759898) (lf 120957017759898)) (lf 8412634141899923931268) (lf 9224444023324234498250) (lf 131951865233436)) (node (node (lf 127005875298467) (lf 1130525565012131902) (lf 127005875298467) (lf 127005875298467)) (lf 121509793849541) (lf 679987) (lf 100066027552796))) (node (node (node (lf 2483200005) (lf 9150539929242110165056) (lf 2483200005) (lf 2483200005)) (node (lf 1507506) (lf 7969786150348663422988) (lf 1507506) (lf 1507506)) (lf 1777753) (lf 3227925)) (node (node (lf 1812127763) (lf 138001058430984) (lf 1812127763) (lf 1812127763)) (node (lf 106115288670369) (lf 8191327237512327004198) (lf 106115288670369) (lf 106115288670369)) (lf 13134604257418382180388) (lf 3408225)) (node (node (lf 10805829783) (lf 1130507970812559392) (lf 10805829783) (lf 10805829783)) (lf 963883583378350274) (lf 15906726117) (lf 116561118134336)) (node (node (lf 7181033515) (lf 693629111150739464) (lf 7181033515) (lf 7181033515)) (lf 1695947) (lf 2023543) (lf 128653330300956))) (node (node (node (lf 13422895236) (lf 117661166649416) (lf 13422895236) (lf 13422895236)) (node (lf 101717107859607) (lf 999903577189629972) (lf 101717107859607) (lf 101717107859607)) (lf 119311374647496) (lf 3195179)) (node (node (lf 10256777044239291965458) (lf 1130500272888872972) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 13624713411) (lf 8191327243009885143088) (lf 13624713411) (lf 13624713411)) (lf 16040911047) (lf 3342703)) (node (node (lf 88521290514576) (lf 101166210785318) (lf 88521290514576) (lf 88521290514576)) (lf 13490512009) (lf 13503521126143666798638) (lf 117661971955796)) (node (node (lf 97318390292621) (lf 828753600028393480) (lf 97318390292621) (lf 97318390292621)) (lf 113263389507728) (lf 16712130745) (lf 109962706092076))) (node (node (node (lf 918828891648401540) (lf 8855491109851092566092) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228358171) (lf 828753601639006240) (lf 4228358171) (lf 4228358171)) (lf 778319) (lf 3309887)) (node (node (lf 10604470418) (lf 138004682096660) (lf 10604470418) (lf 10604470418)) (lf 117111478853827) (lf 16711999689) (lf 3391869)) (node (node (lf 15235113123) (lf 138001058758704) (lf 15235113123) (lf 15235113123)) (lf 12175328513094859710530) (lf 16175194349) (lf 1917034)) (node (node (lf 7449485359) (lf 8191327221019652587528) (lf 7449485359) (lf 7449485359)) (lf 12544308436063486623812) (lf 17249018049) (lf 8855473077860397006892)))) (node (node (node (node (lf 1335443) (lf 131953610063926) (lf 1335443) (lf 1335443)) (node (lf 131954281685164) (lf 7231817308207136849932) (lf 131954281685164) (lf 131954281685164)) (lf 135804250415255) (lf 3195149)) (node (node (lf 11879456909) (lf 136355146301546) (lf 11879456909) (lf 11879456909)) (node (lf 12819284126) (lf 828759099599880230) (lf 12819284126) (lf 12819284126)) (lf 15369789603) (lf 3391821)) (node (node (lf 1302559) (lf 1130507970409906202) (lf 1302559) (lf 1302559)) (lf 56630151028807) (lf 1941613) (lf 105564659515436)) (node (node (lf 15436529831) (lf 1130514570432561222) (lf 15436529831) (lf 15436529831)) (lf 13758931085) (lf 2023635) (lf 9150449837458353291292))) (node (node (node (lf 13221568645) (lf 125357211287616) (lf 13221568645) (lf 13221568645)) (node (lf 34638307680295) (lf 882790193923571732) (lf 34638307680295) (lf 34638307680295)) (lf 5973401673) (lf 3277079)) (node (node (lf 12013756563) (lf 1130514566271811592) (lf 12013756563) (lf 12013756563)) (node (lf 869299194036617376) (lf 855785096081817648) (lf 869299194036617376) (lf 869299194036617376)) (lf 15906676901) (lf 3514795)) (node (node (lf 12819095707) (lf 1130525562998865952) (lf 12819095707) (lf 12819095707)) (lf 1035945575865442498) (lf 16175177933) (lf 1572928)) (node (node (lf 128654404575394) (lf 882780298318872584) (lf 128654404575394) (lf 128654404575394)) (lf 13893198023) (lf 7986798647) (lf 7379517379178834346028))) (node (node (node (lf 42334217805837) (lf 131954818023496) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642742935) (lf 8191147084731138834454) (lf 105015642742935) (lf 105015642742935)) (lf 136354006204616) (lf 3391789)) (node (node (lf 117658348609682) (lf 1130512367516958732) (lf 117658348609682) (lf 117658348609682)) (node (lf 14161600707) (lf 972886383511928902) (lf 14161600707) (lf 14161600707)) (lf 15503777959) (lf 3391859)) (node (node (lf 1335331) (lf 1130512369261789222) (lf 1335331) (lf 1335331)) (lf 119310502109321) (lf 132507192090831) (lf 131955623329876)) (node (node (lf 97318390243469) (lf 7969786148149640167432) (lf 97318390243469) (lf 97318390243469)) (lf 131955087179920) (lf 1153058410315055288) (lf 8633995055385167888428))) (node (node (node (lf 647185) (lf 136353133035596) (lf 647185) (lf 647185)) (node (lf 1414163271698956314) (lf 1071957877122252832) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 14967029918) (lf 3440961)) (node (node (lf 33537319477275) (lf 1130494776001740822) (lf 33537319477275) (lf 33537319477275)) (lf 125908377182403) (lf 1117024664420122824) (lf 3506557)) (node (node (lf 11611185315) (lf 1130514568956166192) (lf 11611185315) (lf 11611185315)) (lf 128656686547147) (lf 17248952559) (lf 6715389547731715719196)) (node (node (lf 4228243495) (lf 720652908340871180) (lf 4228243495) (lf 4228243495)) (lf 121510599237829) (lf 3219847) (lf 131952938975276)))) (node (node (node (node (lf 1089541) (lf 9150485886046581620800) (lf 1089541) (lf 1089541)) (node (lf 450611) (lf 6125039685380314759180) (lf 450611) (lf 450611)) (lf 122609976533143) (lf 3162383)) (node (node (lf 1187977) (lf 137997836255240) (lf 1187977) (lf 1187977)) (node (lf 1441187619047702576) (lf 891813892429758502) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15772442819) (lf 3473749)) (node (node (lf 6375612447) (lf 1130522264061280282) (lf 6375612447) (lf 6375612447)) (lf 12027736550504451858498) (lf 7315742765) (lf 117659287601196)) (node (node (lf 3288653833) (lf 1130525565817438282) (lf 3288653833) (lf 3288653833)) (lf 8707854107422429315212) (lf 2056371) (lf 9150503880653881835548))) (node (node (node (lf 882795696314450053) (lf 131954281152576) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 65425170161687) (lf 747685501624123412) (lf 65425170161687) (lf 65425170161687)) (lf 8120901717) (lf 3178785)) (node (node (lf 10182981046450943836164) (lf 76973665845260) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1153027619828400288) (lf 7231979457584931782704) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 65428391780423) (lf 3457381)) (node (node (lf 14966841503) (lf 1130500274499485732) (lf 14966841503) (lf 14966841503)) (lf 48933166964745) (lf 15906480301) (lf 128656283091016)) (node (node (lf 1417261) (lf 5682272789415183171592) (lf 1417261) (lf 1417261)) (lf 16040714439) (lf 16577781975) (lf 8412580083304722071596))) (node (node (node (lf 9887797121271134789636) (lf 8634031101774372962380) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9076626847213796245654) (lf 828750302701420570) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 190221820510234) (lf 3359031)) (node (node (lf 1946378259) (lf 137998775795732) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 7305793463174249873470) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 3424633)) (node (node (lf 11208532131) (lf 1130500274902138922) (lf 11208532131) (lf 11208532131)) (lf 1646729) (lf 1080995317913796814) (lf 131955757547606)) (node (node (lf 792728653582860428) (lf 1071957875511640072) (lf 792728653582860428) (lf 792728653582860428)) (lf 712787) (lf 2105595) (lf 8634031084182186917932))) (node (node (node (lf 1695889) (lf 8634112170965712289876) (lf 1695889) (lf 1695889)) (node (lf 4362575917) (lf 7969885240535582031904) (lf 4362575917) (lf 4362575917)) (lf 6376071201) (lf 3547567)) (node (node (lf 33537319477261) (lf 1130507970141470742) (lf 33537319477261) (lf 33537319477261)) (lf 117111478853765) (lf 136355549855944) (lf 100066027552796)) (node (node (lf 15369347237) (lf 138001998348358) (lf 15369347237) (lf 15369347237)) (lf 42336231399437) (lf 16175177905) (lf 8412490002516081475612)) (node (node (lf 4362477615) (lf 792710503452540940) (lf 4362477615) (lf 4362477615)) (lf 120960574963908) (lf 3318163) (lf 105565330604086))))) (node (node (node (node (node (lf 286739) (lf 8486457137089800208438) (lf 286739) (lf 286739)) (node (lf 7583834161) (lf 909804095509004300) (lf 7583834161) (lf 7583834161)) (lf 48934106488855) (lf 3383707)) (node (node (lf 2214731789) (lf 131955757547606) (lf 2214731789) (lf 2214731789)) (node (lf 4362592303) (lf 828759099465662500) (lf 4362592303) (lf 4362592303)) (lf 1859683) (lf 3227975)) (node (node (lf 121506840682651) (lf 1130534358420930582) (lf 121506840682651) (lf 121506840682651)) (lf 125908377182341) (lf 61030076604459) (lf 117658213859356)) (node (node (lf 3691372583) (lf 1130512370872401982) (lf 3691372583) (lf 3691372583)) (lf 13758980293) (lf 974947) (lf 94568469331996))) (node (node (node (lf 1409392645) (lf 112163071557696) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 7969732107153134878732) (lf 12282388627) (lf 12282388627)) (lf 9076770979996205891734) (lf 3326223)) (node (node (lf 1543675923) (lf 1130494775062216712) (lf 1543675923) (lf 1543675923)) (node (lf 141300197744825) (lf 7231979452087373643814) (lf 141300197744825) (lf 141300197744825)) (lf 13134604257418382426180) (lf 3391835)) (node (node (lf 6375596055) (lf 1130496975696117792) (lf 6375596055) (lf 6375596055)) (lf 127007486173379) (lf 7315693613) (lf 109963377180726)) (node (node (lf 1400875) (lf 5682227753418909384712) (lf 1400875) (lf 1400875)) (lf 6375989319) (lf 991349) (lf 125354795368476))) (node (node (node (lf 9664798852) (lf 9150539933640156676168) (lf 9664798852) (lf 9664798852)) (node (lf 105015777091751) (lf 101166210138132) (lf 105015777091751) (lf 105015777091751)) (lf 136903762043093) (lf 3260711)) (node (node (lf 1252047977422446610) (lf 1130493675819008012) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 5570617411) (lf 7969876242132420296752) (lf 5570617411) (lf 5570617411)) (lf 15504007367) (lf 3244399)) (node (node (lf 106113677910173) (lf 1130534359360454692) (lf 106113677910173) (lf 106113677910173)) (lf 14564270279) (lf 61030076833871) (lf 128656551526476)) (node (node (lf 90673421238059478307651620) (lf 7969714090555602108424) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13758963857) (lf 206716307161204) (lf 105564659515436))) (node (node (node (lf 112711552966797) (lf 9150611993433217990732) (lf 112711552966797) (lf 112711552966797)) (node (lf 136902151184567) (lf 7010555466210603302938) (lf 136902151184567) (lf 136902151184567)) (lf 121510263619740) (lf 3162431)) (node (node (lf 86871888846994) (lf 138001460477972) (lf 86871888846994) (lf 86871888846994)) (lf 97926090784102505085681668) (lf 15504023753) (lf 3187075)) (node (node (lf 12013854883) (lf 1130514568553513002) (lf 12013854883) (lf 12013854883)) (lf 58829040083011) (lf 202317723713644) (lf 1867876)) (node (node (lf 3288719403) (lf 8781505937789120135176) (lf 3288719403) (lf 3288719403)) (lf 14430134419) (lf 1941725) (lf 9150611975841031946284)))) (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (node (lf 132504104607917) (lf 6051225687487578062860) (lf 132504104607917) (lf 132504104607917)) (lf 122610110881943) (lf 3260681)) (node (node (lf 3288604689) (lf 8855491124144743727206) (lf 3288604689) (lf 3288604689)) (node (lf 12886466742) (lf 8781505953182282924068) (lf 12886466742) (lf 12886466742)) (lf 15504023779) (lf 3195211)) (node (node (lf 990879889489084556) (lf 1130496975293464602) (lf 990879889489084556) (lf 990879889489084556)) (lf 8412670170696942895236) (lf 9224444023324234498218) (lf 136349911810076)) (node (node (lf 12215181474) (lf 1130534361105285182) (lf 12215181474) (lf 12215181474)) (lf 112713566560397) (lf 13651122103079349665842) (lf 7527136358968959959068))) (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (node (lf 1458340) (lf 738675003700232212) (lf 1458340) (lf 1458340)) (lf 5973401685) (lf 3162391)) (node (node (lf 10403111059) (lf 1130507969201946632) (lf 10403111059) (lf 10403111059)) (node (lf 141300197695665) (lf 7969786166841337839658) (lf 141300197695665) (lf 141300197695665)) (lf 15369789637) (lf 3440993)) (node (node (lf 12819112095) (lf 1130511269347491872) (lf 12819112095) (lf 12819112095)) (lf 1035941177416278210) (lf 15906726093) (lf 125357211287616)) (node (node (lf 10994736874783114616866) (lf 720650709317615624) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1695943) (lf 8121147495) (lf 131951865233436))) (node (node (node (lf 13422952585) (lf 8634103157169387765832) (lf 13422952585) (lf 13422952585)) (node (lf 135802102669479) (lf 828753600967917590) (lf 135802102669479) (lf 135802102669479)) (lf 136354006221012) (lf 3260715)) (node (node (lf 100615985488019) (lf 138001058463756) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161584323) (lf 891817192172601406) (lf 14161584323) (lf 14161584323)) (lf 16040911015) (lf 3457393)) (node (node (lf 105563922088092) (lf 138001058676774) (lf 105563922088092) (lf 105563922088092)) (lf 14564270277) (lf 13503521126143398363182) (lf 125358553464916)) (node (node (lf 130304007577771) (lf 7969741112153366380552) (lf 130304007577771) (lf 130304007577771)) (lf 1080977173958426768) (lf 17249018073) (lf 7822338316140471222316))) (node (node (node (lf 918828892453707908) (lf 9150639015030982262860) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228210715) (lf 855785095008075808) (lf 4228210715) (lf 4228210715)) (lf 778271) (lf 3350935)) (node (node (lf 1286173) (lf 1130488178931875862) (lf 1286173) (lf 1286173)) (lf 125907571876035) (lf 16712081637) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 1130507971886301232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 113813212455107) (lf 17248952559) (lf 136355548954736)) (node (node (lf 3154468903) (lf 8781623031379431981064) (lf 3154468903) (lf 3154468903)) (lf 12544308436063486509076) (lf 17248952513) (lf 126455380754476)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (node (lf 131953275011216) (lf 7305604284502109274124) (lf 131953275011216) (lf 131953275011216)) (lf 122609976631495) (lf 3244301)) (node (node (lf 1187981) (lf 137999850315814) (lf 1187981) (lf 1187981)) (node (lf 1581121) (lf 7969786164642314584102) (lf 1581121) (lf 1581121)) (lf 15772475619) (lf 3440973)) (node (node (lf 2214846491) (lf 1130511268944838682) (lf 2214846491) (lf 2214846491)) (lf 56630687899719) (lf 7584194667) (lf 109962706092076)) (node (node (lf 126456052375714) (lf 1130525565549002822) (lf 126456052375714) (lf 126456052375714)) (lf 14832738445) (lf 2023603) (lf 105563585773596))) (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (node (lf 34638307680279) (lf 891797393312530452) (lf 34638307680279) (lf 34638307680279)) (lf 8120901719) (lf 3293463)) (node (node (lf 14161240211) (lf 1130522262853320712) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231119024) (lf 882806693846089776) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15369543845) (lf 3375461)) (node (node (lf 14966579355) (lf 1130534359092019232) (lf 14966579355) (lf 14966579355)) (lf 1646665) (lf 16175177901) (lf 116561655005256)) (node (node (lf 15704883371) (lf 891787497707831304) (lf 15704883371) (lf 15704883371)) (lf 14966972619) (lf 16712130791) (lf 100067101294636))) (node (node (node (lf 9887652997286160605188) (lf 136352864600136) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7010591510958326464662) (lf 972878684648833046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6375956507) (lf 3457325)) (node (node (lf 117659959222418) (lf 1130514566540247052) (lf 117659959222418) (lf 117659959222418)) (node (lf 15235342531) (lf 999907981276201030) (lf 15235342531) (lf 15235342531)) (lf 131407143526567) (lf 3252619)) (node (node (lf 2617548835) (lf 1130514568285077542) (lf 2617548835) (lf 2617548835)) (lf 13490495625) (lf 132507192058063) (lf 136353669906516)) (node (node (lf 130304007577765) (lf 855785093397463048) (lf 130304007577765) (lf 130304007577765)) (lf 1728595) (lf 2056427) (lf 8855355984270085161004))) (node (node (node (lf 647199) (lf 8855401042256591503444) (lf 647199) (lf 647199)) (node (lf 532541) (lf 7969849211738563002400) (lf 532541) (lf 532541)) (lf 14966964382) (lf 3473729)) (node (node (lf 15944730714125) (lf 1130496975025029142) (lf 15944730714125) (lf 15944730714125)) (lf 117111747322053) (lf 136355549855972) (lf 3539325)) (node (node (lf 125905692565667) (lf 1130525564072607792) (lf 125905692565667) (lf 125905692565667)) (lf 128656552321218) (lf 16175194289) (lf 7084324429206577840156)) (node (node (lf 7449468967) (lf 738667307118788620) (lf 7449468967) (lf 7449468967)) (lf 990910679573217476) (lf 3227907) (lf 136350985551916)))) (node (node (node (node (lf 872488965) (lf 109964048269376) (lf 872488965) (lf 872488965)) (node (lf 1499315) (lf 828750301761896460) (lf 1499315) (lf 1499315)) (lf 135804653068439) (lf 3211535)) (node (node (lf 11879587985) (lf 1130485978969063432) (lf 11879587985) (lf 11879587985)) (node (lf 1441187619047702560) (lf 909828290939273254) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15772442787) (lf 3490133)) (node (node (lf 2080595991) (lf 1130525562596212762) (lf 2080595991) (lf 2080595991)) (lf 12027736550504854519879) (lf 7584194661) (lf 125355869110316)) (node (node (lf 3288637449) (lf 1130534361910591562) (lf 3288637449) (lf 3288637449)) (lf 1695823) (lf 1859795) (lf 112160655638556))) (node (node (node (lf 1122313) (lf 136352327729216) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578662) (lf 101165807435796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 66526426865737) (lf 3211553)) (node (node (lf 1243039678052057092) (lf 137998104690700) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1597507) (lf 7453340386469849055280) (lf 1597507) (lf 1597507)) (lf 61029808136231) (lf 3506533)) (node (node (lf 8191210140627843104918) (lf 138001058660388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 48933166948361) (lf 1957999) (lf 136352864600136)) (node (node (lf 26941055131685) (lf 5903633718300100444168) (lf 26941055131685) (lf 26941055131685)) (lf 16040845519) (lf 16577781943) (lf 8486367059599694495788))) (node (node (node (lf 95118293082253) (lf 8855392030659290234956) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651826838) (lf 7231844337501482516506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 190221015138330) (lf 3408183)) (node (node (lf 237595) (lf 137999044263956) (lf 237595) (lf 237595)) (node (lf 46734412161093) (lf 7969876249829001691198) (lf 46734412161093) (lf 46734412161093)) (lf 135805189808295) (lf 3449251)) (node (node (lf 11476967587) (lf 138001058709546) (lf 11476967587) (lf 11476967587)) (lf 14564270217) (lf 131957436268750) (lf 136353804124246)) (node (node (lf 1062946280693907620) (lf 7231979435594699227144) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14430150867) (lf 2056429) (lf 116559775957036))) (node (node (node (lf 1695903) (lf 126458065109076) (lf 1695903) (lf 1695903)) (node (lf 4362575901) (lf 8191327234213792120864) (lf 4362575901) (lf 4362575901)) (lf 23623090264) (lf 3195205)) (node (node (lf 33537050976269) (lf 1130511268676403222) (lf 33537050976269) (lf 33537050976269)) (lf 125907571875973) (lf 136355549839560) (lf 105563585773596)) (node (node (lf 125905692565637) (lf 138002266783818) (lf 125905692565637) (lf 125905692565637)) (lf 59928551661581) (lf 2105585) (lf 8486276978811053899804)) (node (node (lf 4362477613) (lf 101164465160204) (lf 4362477613) (lf 4362477613)) (lf 120960776315076) (lf 3449251) (lf 7896107283534492270646))))) (node (node (node (node (node (lf 548883) (lf 116560447045686) (lf 548883) (lf 548883)) (node (lf 7583703057) (lf 972854491231715340) (lf 7583703057) (lf 7583703057)) (lf 52232641372183) (lf 3178761)) (node (node (lf 3288473613) (lf 8855491123045232099428) (lf 3288473613) (lf 3288473613)) (node (lf 4362592287) (lf 7969786163542802956324) (lf 4362592287) (lf 4362592287)) (lf 6913040483) (lf 3260743)) (node (node (lf 121506840682637) (lf 1130491477735243802) (lf 121506840682637) (lf 121506840682637)) (lf 8412670172896167502018) (lf 131407411962027) (lf 125354795368476)) (node (node (lf 6912663591) (lf 1130514569895690302) (lf 6912663591) (lf 6912663591)) (lf 14832738507) (lf 974931) (lf 8486322014807327686684))) (node (node (node (lf 2483134469) (lf 8486457142587358347328) (lf 2483134469) (lf 2483134469)) (node (lf 12416606373) (lf 828753600296828940) (lf 12416606373) (lf 12416606373)) (lf 9076798002144061472918) (lf 3178773)) (node (node (lf 1812111379) (lf 1130496974085505032) (lf 1812111379) (lf 1812111379)) (node (lf 106115691323553) (lf 7969876236634862157862) (lf 106115691323553) (lf 106115691323553)) (lf 13134604257418382426148) (lf 3318163)) (node (node (lf 6375858207) (lf 1130500274231050272) (lf 6375858207) (lf 6375858207)) (lf 127008023044291) (lf 7315497005) (lf 1490998)) (node (node (lf 58826892337187) (lf 5903588682303826657288) (lf 58826892337187) (lf 58826892337187)) (lf 7449731143) (lf 958565) (lf 8634112140179386712092))) (node (node (node (lf 109960827576452) (lf 116561655005256) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015777091735) (lf 882802288551657492) (lf 105015777091735) (lf 105015777091735)) (lf 136903762043081) (lf 3309863)) (node (node (lf 1252047979033059346) (lf 1130494775330652172) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 6644359235) (lf 7969885249331675054128) (lf 6644359235) (lf 6644359235)) (lf 15504007335) (lf 3285391)) (node (node (lf 106113677893777) (lf 1130496976098770982) (lf 106113677893777) (lf 106113677893777)) (lf 1646791) (lf 61030076833839) (lf 136353133035596)) (node (node (lf 90673421238059478307602444) (lf 828752500516749320) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 16174915729) (lf 1693419988264583256) (lf 8412616112101741101100))) (node (node (node (lf 774704907479523460) (lf 125358016593996) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16711688377) (lf 972878684917268506) (lf 16711688377) (lf 16711688377)) (lf 1826911) (lf 3244351)) (node (node (lf 10604478619) (lf 138002265882644) (lf 10604478619) (lf 10604478619)) (lf 97926681115941660810297348) (lf 16712081639) (lf 3219847)) (node (node (lf 15235080355) (lf 1130525563669954602) (lf 15235080355) (lf 15235080355)) (lf 7181279307) (lf 1657386792662171696) (lf 136354877866086)) (node (node (lf 3288719399) (lf 7969876220142187741192) (lf 3288719399) (lf 3288719399)) (lf 1744981) (lf 140754267504860) (lf 125355869110316)))) (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (node (lf 132504104607889) (lf 6125012663782550487052) (lf 132504104607889) (lf 132504104607889)) (lf 135804250415303) (lf 3326217)) (node (node (lf 9731940489) (lf 136354877866086) (lf 9731940489) (lf 9731940489)) (node (lf 12886466718) (lf 828755801064947750) (lf 12886466718) (lf 12886466718)) (lf 15772459235) (lf 3244363)) (node (node (lf 120956816408716) (lf 1130500273828397082) (lf 120956816408716) (lf 120956816408716)) (lf 8412670172896167501956) (lf 9224444023324234301610) (lf 1277980)) (node (node (lf 15436406946) (lf 1130525565414785092) (lf 15436406946) (lf 15436406946)) (lf 14832738501) (lf 2056439) (lf 8486367050803601473564))) (node (node (node (lf 9463472261) (lf 117660629778496) (lf 9463472261) (lf 9463472261)) (node (lf 1507492) (lf 747682203089190932) (lf 1507492) (lf 1507492)) (lf 48934106603593) (lf 3211543)) (node (node (lf 12013723795) (lf 1130511267736879112) (lf 12013723795) (lf 12013723795)) (node (lf 141300197695649) (lf 972878685991010346) (lf 141300197695649) (lf 141300197695649)) (lf 15369789605) (lf 3473761)) (node (node (lf 14966595743) (lf 1130512368859136032) (lf 14966595743) (lf 14966595743)) (lf 1035945575462789314) (lf 15906726061) (lf 126456722931776)) (node (node (lf 129204227498147) (lf 747672307484491784) (lf 129204227498147) (lf 129204227498147)) (lf 1827023) (lf 8121147479) (lf 136349911810076))) (node (node (node (lf 109960827576452) (lf 126457259802696) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015642841255) (lf 7453250300183650320406) (lf 105015642841255) (lf 105015642841255)) (lf 1117012018962530504) (lf 3309867)) (node (node (lf 118209782145171) (lf 1130507969470382092) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235326147) (lf 972881985465417790) (lf 15235326147) (lf 15235326147)) (lf 16577781959) (lf 3482023)) (node (node (lf 105563922088080) (lf 1130507971215212582) (lf 105563922088080) (lf 105563922088080)) (lf 1646789) (lf 13503516619794991923246) (lf 126458065109076)) (node (node (lf 95119232770189) (lf 7969759126551875895304) (lf 95119232770189) (lf 95119232770189)) (lf 131955221430416) (lf 17249018041) (lf 8412634126500250615852))) (node (node (node (lf 253969) (lf 128656551526476) (lf 253969) (lf 253969)) (node (lf 1414164371881738282) (lf 882806692772347936) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 14967029966) (lf 3375425)) (node (node (lf 18143888236565) (lf 1130491477466808342) (lf 18143888236565) (lf 18143888236565)) (lf 117111747289283) (lf 16175112393) (lf 3441021)) (node (node (lf 1351717) (lf 1130511270421233712) (lf 1351717) (lf 1351717)) (lf 129206375243971) (lf 1974511) (lf 1966192)) (node (node (lf 4228243499) (lf 675616911396077580) (lf 4228243499) (lf 4228243499)) (lf 119311307530437) (lf 141303889133760) (lf 8855491092258906521644)))) (node (node (node (node (lf 1597603) (lf 7822320312737077985344) (lf 1597603) (lf 1597603)) (node (lf 131954281685136) (lf 7969687071156861091852) (lf 131954281685136) (lf 131954281685136)) (lf 118211661586583) (lf 3260685)) (node (node (lf 10805715081) (lf 138000521404464) (lf 10805715081) (lf 10805715081)) (node (lf 35738356260897) (lf 855785095410728998) (lf 35738356260897) (lf 35738356260897)) (lf 15504007363) (lf 3457357)) (node (node (lf 2214846487) (lf 1130512368456482842) (lf 2214846487) (lf 2214846487)) (lf 12027664488512367419458) (lf 7315742821) (lf 112161729380396)) (node (node (lf 3288653861) (lf 1130534361642156102) (lf 3288653861) (lf 3288653861)) (lf 15906480269) (lf 2056419) (lf 109961632350236))) (node (node (node (lf 13221601413) (lf 128655746220096) (lf 13221601413) (lf 13221601413)) (node (lf 34638307581975) (lf 972862187813158932) (lf 34638307581975) (lf 34638307581975)) (lf 66526426882121) (lf 3326231)) (node (node (lf 945853788618670227) (lf 1130525561388253192) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1153027620231119008) (lf 891813893100847152) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1062975421309026468) (lf 3391845)) (node (node (lf 12819095703) (lf 1130494776941264932) (lf 12819095703) (lf 12819095703)) (lf 48933166964805) (lf 15906676941) (lf 117661166649416)) (node (node (lf 128654404575394) (lf 972852292208459784) (lf 128654404575394) (lf 128654404575394)) (lf 16040714443) (lf 16712130775) (lf 7527136367765052981292))) (node (node (node (lf 9887797112474236461060) (lf 7896161338824648720460) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9076653869361651925158) (lf 6051252716781923729434) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5570650139) (lf 3178801)) (node (node (lf 117659959279767) (lf 1130525561656688652) (lf 117659959279767) (lf 117659959279767)) (node (lf 14161633475) (lf 1071975470918910040) (lf 14161633475) (lf 14161633475)) (lf 127008828350631) (lf 3375481)) (node (node (lf 3422855203) (lf 1130525563401519142) (lf 3422855203) (lf 3422855203)) (lf 1777865) (lf 131407411994831) (lf 1736788)) (node (node (lf 130304007577741) (lf 891813890416492552) (lf 130304007577741) (lf 130304007577741)) (lf 5839167571) (lf 892989) (lf 9150503889449974857772))) (node (node (node (lf 1216014783430770704) (lf 9150548947436481200212) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 499757) (lf 8191210140623480274976) (lf 499757) (lf 499757)) (lf 122609909481630) (lf 3506497)) (node (node (lf 33537051025421) (lf 1130500273559961622) (lf 33537051025421) (lf 33537051025421)) (lf 125907840344261) (lf 131956832239816) (lf 3383707)) (node (node (lf 15369281699) (lf 1130534360165761072) (lf 15369281699) (lf 15369281699)) (lf 128656686538946) (lf 1974509) (lf 7527046286976412385308)) (node (node (lf 7449600047) (lf 747674506507747340) (lf 7449600047) (lf 7449600047)) (lf 120960776315090) (lf 3252619) (lf 7379562420672666271798)))) (node (node (node (node (lf 1409359877) (lf 7822338327135587500096) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 7231844329804901122060) (lf 1466531) (lf 1466531)) (lf 9076798002144061571270) (lf 3244303)) (node (node (lf 1319057) (lf 1130488177992351752) (lf 1319057) (lf 1319057)) (node (lf 1441187618913386528) (lf 972878685722574886) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 8634112179769926238370) (lf 3178841)) (node (node (lf 4228112411) (lf 1130534358689366042) (lf 4228112411) (lf 4228112411)) (lf 12027736550504854511682) (lf 7584194637) (lf 131952938975276)) (node (node (lf 162730942447652) (lf 1130534362850115672) (lf 162730942447652) (lf 162730942447652)) (lf 5302214727) (lf 1859763) (lf 117658213859356))) (node (node (node (lf 4899020805) (lf 7822338331533634011208) (lf 4899020805) (lf 4899020805)) (node (lf 11437512780695877238806) (lf 882793492458504212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 8120901705) (lf 3244321)) (node (node (lf 1243039678521843716) (lf 1130485979237498892) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 4765294659) (lf 8191210149419573297200) (lf 4765294659) (lf 4765294659)) (lf 13208400242012121219110) (lf 3359079)) (node (node (lf 1318945) (lf 1130507971080994852) (lf 1318945) (lf 1318945)) (lf 1477229061188665412) (lf 62129856929895) (lf 1638472)) (node (node (lf 26941055131661) (lf 7969669054559328321544) (lf 26941055131661) (lf 26941055131661)) (lf 13893214409) (lf 16577650871) (lf 8633941012189639344172))) (node (node (node (lf 112710479126669) (lf 116561923440716) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653868811560468630) (lf 7305631313796454940698) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832804045) (lf 3522871)) (node (node (lf 253979) (lf 137999446966292) (lf 253979) (lf 253979)) (node (lf 55530505183301) (lf 7969885257028256448574) (lf 55530505183301) (lf 55530505183301)) (lf 9076870067985174806694) (lf 3473785)) (node (node (lf 12013838499) (lf 1130507971483648042) (lf 12013838499) (lf 12013838499)) (lf 1663051) (lf 131957436235982) (lf 1753174)) (node (node (lf 1062946280693907596) (lf 7305766411889671651336) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14295916739) (lf 2056413) (lf 117659287601196))) (node (node (node (lf 13825720464) (lf 128657088397396) (lf 13825720464) (lf 13825720464)) (node (lf 4094009373) (lf 828753601907441700) (lf 4094009373) (lf 4094009373)) (lf 193520355442720) (lf 3227973)) (node (node (lf 10478020867438799962132) (lf 1130512368188047382) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 125908377247941) (lf 1925227) (lf 109961632350236)) (node (node (lf 15369281669) (lf 138003608961118) (lf 15369281669) (lf 15369281669)) (lf 1495254455082893380) (lf 17248952497) (lf 8633850931400998748188)) (node (node (lf 3288702993) (lf 855760899175251980) (lf 3288702993) (lf 3288702993)) (lf 1761367) (lf 3482023) (lf 109963377180726))))) (node (node (node (node (node (lf 548899) (lf 8486466144289054965814) (lf 548899) (lf 548899)) (node (lf 91882494649641645491191824) (lf 999876089398591500) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 119311441748167) (lf 3211529)) (node (node (lf 2214731785) (lf 9150639028225121796196) (lf 2214731785) (lf 2214731785)) (node (lf 35738356211759) (lf 855785095276511268) (lf 35738356211759) (lf 35738356211759)) (lf 7181475939) (lf 3342663)) (node (node (lf 87971467575436) (lf 1130493676758532122) (lf 87971467575436) (lf 87971467575436)) (lf 7822338331541218279556) (lf 131407411765419) (lf 126454307012636)) (node (node (lf 10847144912193109418018) (lf 1130522266477199422) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 13758980237) (lf 811091) (lf 8633895967397272535068))) (node (node (node (lf 4630618117) (lf 8855392024062220468288) (lf 4630618117) (lf 4630618117)) (node (lf 12349489316) (lf 7969759128750899150860) (lf 12349489316) (lf 12349489316)) (lf 9076798001593970114710) (lf 3195157)) (node (node (lf 5570207763) (lf 1130500272620437512) (lf 5570207763) (lf 5570207763)) (node (lf 141300197744801) (lf 7969885243834116915238) (lf 141300197744801) (lf 141300197744801)) (lf 13134604253569890156580) (lf 3375457)) (node (node (lf 10805829787) (lf 138001058627616) (lf 10805829787) (lf 10805829787)) (lf 127008023109831) (lf 16175177963) (lf 109964048269376)) (node (node (lf 7181017131) (lf 7969624018563054534664) (lf 7181017131) (lf 7181017131)) (lf 7449862223) (lf 958549) (lf 126454307012636))) (node (node (node (lf 109960827576452) (lf 9150548940839411433544) (lf 109960827576452) (lf 109960827576452)) (node (lf 135802505339063) (lf 972881979022753812) (lf 135802505339063) (lf 135802505339063)) (lf 1117012018962530504) (lf 3457321)) (node (node (lf 1252047979033116695) (lf 1130496974353940492) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 13356277955) (lf 8191246178216592326704) (lf 13356277955) (lf 13356277955)) (lf 16577847527) (lf 3309935)) (node (node (lf 864779649745649808) (lf 1130500274633703462) (lf 864779649745649808) (lf 864779649745649808)) (lf 13490512009) (lf 110620845065368920025317422) (lf 1671244)) (node (node (lf 97318390292645) (lf 7969732104954111623176) (lf 97318390292645) (lf 97318390292645)) (lf 131955221430472) (lf 206716307144792) (lf 8633977040986658373676))) (node (node (node (lf 918820095555379332) (lf 126457528238156) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 136352328261814) (lf 8191210137324945391642) (lf 136352328261814) (lf 136352328261814)) (lf 778327) (lf 3277119)) (node (node (lf 10470252690) (lf 138003608223764) (lf 10470252690) (lf 10470252690)) (lf 112713432342723) (lf 16175128777) (lf 3375485)) (node (node (lf 12013887651) (lf 1130534359763107882) (lf 12013887651) (lf 12013887651)) (lf 7181295691) (lf 202317723697200) (lf 1884262)) (node (node (lf 4228259887) (lf 7969903241739952013320) (lf 4228259887) (lf 4228259887)) (lf 48933972254741) (lf 17249018097) (lf 8634112148975479734316)))) (node (node (node (node (lf 1597573) (lf 128655075131446) (lf 1597573) (lf 1597573)) (node (lf 105564995944592) (lf 828747003226963980) (lf 105564995944592) (lf 105564995944592)) (lf 119311441649815) (lf 3178765)) (node (node (lf 10805715085) (lf 131957099724906) (lf 10805715085) (lf 10805715085)) (node (lf 105565935550622) (lf 7453250308979743342630) (lf 105565935550622) (lf 105565935550622)) (lf 15369789635) (lf 3375437)) (node (node (lf 120957017759884) (lf 138001058578458) (lf 120957017759884) (lf 120957017759884)) (lf 1630279) (lf 9224435015574619766954) (lf 100067101294636)) (node (node (lf 126456052375714) (lf 1130534361507938372) (lf 126456052375714) (lf 126456052375714)) (lf 15906480325) (lf 2023651) (lf 8633941003393546321948))) (node (node (node (lf 11074084997) (lf 9150611986836148224064) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 101165404733460) (lf 1499191) (lf 1499191)) (lf 66526426882133) (lf 3227927)) (node (node (lf 14161207443) (lf 1130512367248523272) (lf 14161207443) (lf 14161207443)) (node (lf 141300197630113) (lf 7453340383171314171946) (lf 141300197630113) (lf 141300197630113)) (lf 125909316706469) (lf 3490145)) (node (node (lf 10671579287) (lf 1130514567882424352) (lf 10671579287) (lf 10671579287)) (lf 1035945575865450695) (lf 16175177957) (lf 136352327729216)) (node (node (lf 11544125602) (lf 792708304429285384) (lf 11544125602) (lf 11544125602)) (lf 1958095) (lf 8121147447) (lf 7084369473998944649260))) (node (node (node (lf 1155085) (lf 128656283091016) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 7305703369191469744150) (lf 100617327796375) (lf 100617327796375)) (lf 136354006221000) (lf 3326251)) (node (node (lf 100066162565266) (lf 1130511268005314572) (lf 100066162565266) (lf 100066162565266)) (node (lf 13624729795) (lf 1071961177267748926) (lf 13624729795) (lf 13624729795)) (lf 16577781927) (lf 3359091)) (node (node (lf 105563922071696) (lf 1130511269750145062) (lf 105563922071696) (lf 105563922071696)) (lf 13490495625) (lf 132507192090855) (lf 128657088397396)) (node (node (lf 130303739125925) (lf 828759097586614280) (lf 130303739125925) (lf 130303739125925)) (lf 131955221397648) (lf 16711884985) (lf 8486421102795223040044))) (node (node (node (lf 385041) (lf 131955086458956) (lf 385041) (lf 385041)) (node (lf 1414164371881738266) (lf 891813892027105312) (lf 1414164371881738266) (lf 1414164371881738266)) (lf 122609909481630) (lf 3408193)) (node (node (lf 18143888236557) (lf 1130493676490096662) (lf 18143888236557) (lf 18143888236557)) (lf 125907840311491) (lf 16712081609) (lf 3473789)) (node (node (lf 6778363941) (lf 1130512369932877872) (lf 6778363941) (lf 6778363941)) (lf 113263389532354) (lf 16175194289) (lf 2031736)) (node (node (lf 7449468971) (lf 693631310173995020) (lf 7449468971) (lf 7449468971)) (lf 121510330785989) (lf 3195139) (lf 128654404042796)))) (node (node (node (node (lf 106663500726404) (lf 8486403099391829803072) (lf 106663500726404) (lf 106663500726404)) (node (lf 1466419) (lf 6051252709085342334988) (lf 1466419) (lf 1466419)) (lf 135804653068487) (lf 3293453)) (node (node (lf 11879456905) (lf 1130480481410842632) (lf 11879456905) (lf 11879456905)) (node (lf 35738356162593) (lf 882806693175001126) (lf 35738356162593) (lf 35738356162593)) (lf 15504007331) (lf 3391829)) (node (node (lf 4228128799) (lf 1130514567479771162) (lf 4228128799) (lf 4228128799)) (lf 12027736546106405347394) (lf 7315742797) (lf 116559775957036)) (node (node (lf 2617548809) (lf 1130522267282505802) (lf 2617548809) (lf 2617548809)) (lf 121509793800333) (lf 2056403) (lf 8486421093999130017820))) (node (node (node (lf 13221798021) (lf 9150666030031676768320) (lf 13221798021) (lf 13221798021)) (node (lf 65425170161703) (lf 738678302235164692) (lf 65425170161703) (lf 65425170161703)) (lf 5973385289) (lf 3391773)) (node (node (lf 1243008891726479364) (lf 1130534357481406472) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1153027620231053472) (lf 972878686393663536) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1892455) (lf 3424613)) (node (node (lf 14966579351) (lf 1130496975964553252) (lf 14966579351) (lf 14966579351)) (lf 40136939708425) (lf 15906676909) (lf 125357748158536)) (node (node (lf 15704875170) (lf 1071931485487005704) (lf 15704875170) (lf 15704875170)) (lf 14966972615) (lf 16712130743) (lf 7822284272944942678060))) (node (node (node (lf 9887797121270329483268) (lf 8486457149184428113996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9076653869361651925142) (lf 6125039693076896153626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 190221820510282) (lf 3309873)) (node (node (lf 1269787) (lf 1130534357749841932) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 1071978769453793374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941351) (lf 3408249)) (node (node (lf 2886000675) (lf 1130534359494672422) (lf 2886000675) (lf 2886000675)) (lf 14564270217) (lf 131957436268774) (lf 125358687682646)) (node (node (lf 130303739076749) (lf 972878683709308936) (lf 130303739076749) (lf 130303739076749)) (lf 696403) (lf 208914994790460) (lf 112161729380396))) (node (node (node (lf 1302673) (lf 125358553464916) (lf 1302673) (lf 1302673)) (node (lf 499741) (lf 7969876233336327274528) (lf 499741) (lf 499741)) (lf 122609909481630) (lf 3522881)) (node (node (lf 18143888187405) (lf 138001058545686) (lf 18143888187405) (lf 18143888187405)) (lf 125908377215173) (lf 136354878750920) (lf 94568469331996)) (node (node (lf 11611185285) (lf 138001461477438) (lf 11611185285) (lf 11611185285)) (lf 1679437) (lf 16175177905) (lf 7822194192156302082076)) (node (node (lf 1450033) (lf 765688905285664780) (lf 1450033) (lf 1450033)) (lf 118761551708356) (lf 3260675) (lf 7822284278442500816950)))) (node (node (node (node (lf 2483101701) (lf 8855355995265201438784) (lf 2483101701) (lf 2483101701)) (node (lf 1466515) (lf 7305631306099873546252) (lf 1466515) (lf 1466515)) (lf 8191327264458147414166) (lf 3260687)) (node (node (lf 1450129) (lf 1130491476527284232) (lf 1450129) (lf 1450129)) (node (lf 106115691389105) (lf 999900283486847014) (lf 106115691389105) (lf 106115691389105)) (lf 1876069) (lf 3277145)) (node (node (lf 6375596059) (lf 1130493677161185312) (lf 6375596059) (lf 6375596059)) (lf 118210990497987) (lf 7584194605) (lf 136350985551916)) (node (node (lf 162730271342600) (lf 1130534363252768862) (lf 162730271342600) (lf 162730271342600)) (lf 6375989323) (lf 1728691) (lf 8634103132980131954716))) (node (node (node (lf 4899086345) (lf 112163608428616) (lf 4899086345) (lf 4899086345)) (node (lf 105015777091763) (lf 891800691847462932) (lf 105015777091763) (lf 105015777091763)) (lf 12691900403601495457864) (lf 3277089)) (node (node (lf 1237015) (lf 1130488178260787212) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 8781505959779352690736) (lf 5033730115) (lf 5033730115)) (lf 13208400238163494748198) (lf 3457383)) (node (node (lf 4362346525) (lf 1130514568150859812) (lf 4362346525) (lf 4362346525)) (lf 13490512069) (lf 62129856929871) (lf 116561923440716)) (node (node (lf 24741897609229) (lf 5903651732698609958920) (lf 24741897609229) (lf 24741897609229)) (lf 16174932173) (lf 2039929) (lf 8855301941074556616748))) (node (node (node (lf 95118293049477) (lf 117661435084876) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953526455) (lf 7969714100451206758426) (lf 12953526455) (lf 12953526455)) (lf 14832803997) (lf 3359035)) (node (node (lf 221203) (lf 137999849668628) (lf 221203) (lf 221203)) (node (lf 55531042054213) (lf 8191327250706466537534) (lf 55531042054213) (lf 55531042054213)) (lf 16175128805) (lf 3506553)) (node (node (lf 15235063971) (lf 1130511270018580522) (lf 15235063971) (lf 15235063971)) (lf 5302231115) (lf 131407344877774) (lf 128658162139236)) (node (node (lf 1062944631225090188) (lf 7969849198544423469064) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14295916691) (lf 2105581) (lf 8634103141776224976940))) (node (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 7969741127546529169444) (lf 1564735) (lf 1564735)) (lf 23623090208) (lf 3162439)) (node (node (lf 10478020867438799962124) (lf 1130514567211335702) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 117111747289221) (lf 61030211084363) (lf 112160655638556)) (node (node (lf 1026915284114751620) (lf 138004682702958) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1495254455082893324) (lf 1974449) (lf 8855211860285916020764)) (node (node (lf 7583703085) (lf 882782497342128140) (lf 7583703085) (lf 7583703085)) (lf 52232775721031) (lf 3514795) (lf 7822338321638029361206))))))
set_option maxRecDepth 524288 in
private def p24666 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1925fdc5dd005a04325c5c3a917152fe61d083a513212fde2fa8bf58c3a01d25f9c6d30d052e2e2e98b8a97e317642cc858d04b20ae41454bef85822fb6202831c97d703a400881b697d32e444924be78ba60e841d28be592e22d144b74be3968a264a5eac3a7162225925bac0a101522e74485414f8352053c5ba8bd0964700bc59146578cae01d25e9c40512f12f462cc8228978f0ea403e4b75976e2e342e9824317522dec148818b00f6044409c8131001a00540a8815906ea2f545e28b7517a206ec0de88c296eb2f4c49f496988a625920a7cbc702b22f345e381a90bb22dd40a78111027204d4098812b05720a2c117896897c32f7c03a4bdb97b601d25ebc6d30c5d25a64b48bd70066010a5efc62f0da618725ebc8f7115207a4044890f17ae2f760548bdb8c3e2cec060414f96ea2f1c0ac803303521764146829100fa0ae41178251172206345ed890f12d207a41cd84d1008623dc054814f011201d44bc861d0bea18bc0648405075a25f20a7c3a9029d195e31082070bf2195a5edc8f70236243a5e5c6e30c552f1e5e58599178e062a5c0c075170218125ecc40501912f5e4be83a700e92f36121818a979725fc0d485d3001a004400a8b9d179601dc03d8111027204ac1ba8bc500222e740a8800d179a2f4c5eac90d12e6114c4b84bd3833606ec5e8804311612f460f783a10a0606ac32485f10c3601d40458905179f114c4984bcd920e2504229893e97970a441218b75008624ec4b4819b11512f2647f845312012f1e121822696eb176403b808f16e92f164858b8f92ca2db6229896292ff174c5e141a98bb6174c5c78b6d035225fc0ed8bc382c206da4bfc1a9177a25fa5e0c4b706392efe1498140977b0a7c5dcc243051506a65b6894303522ee44ab8197171222da5c2c293045e0a2a5b6c1a9171e07444ba803317722db44ab819917092db60ac8b6d03152eee08d80c0972304040724b85964622da0d4c8d7171e2edc5d88933010617745dd8967172204e409a8131133e240c48e810b01de2dfc5c285d3174601d40d487a897232e3c5db8b9105192eee2e981b7002200545ce891d17760a3403d813906ea267c229899a97772e3c5c88bb78bb6174c5db4bb9971e176c2e98077051a08240498bb783ba2ed60f08bb382b606da33fc6e30cfd2ec609582a505192e3e5c7897e974702a45d14bad81162eb25bbc5d916ed2ebe146807d05260e6c5d6c14100ea2e0431c4bab80ee083a5d4c12b05420a325d3c0a9174b01d45d1c61d0bea18bc5d0c46701852e7e0cc8956973b04c40744b998c621b143214b8f9732097c5c78b8d12ce17741468077026204ac1078975037606f44a188d700662e6e084806497332e3c5c689670bba0a2c5bd829305420a7c4998975170a022c0dd81bd1286235c019806511d2010c0758109116e04c4074801d01422e5e0a080b70c762e4e3728626971f2e3c5c9897f172b097c1484b93851a2e3e2e985970b1a04e409a8131133e240c48e845313362d145c7899497230a7c4bf4b8f884e10143ee4b8d8ba606ca5c5c38706e119162fc8644971300b40214b87848a033a1a8c35100912e160888113022a24744818b83815603a25c0c6e30c312dfe2e983a3073e2df64ca8b4513352dee03b829096f305640c546cb82b206322fec5fd0d952dde04b8b7585720a325b9c5db0b2a00bc01884b496e300c45864b6f8b2e1634195832d076e10825b6c24312fd2dae03d828c96d30bcc32ec45d07e51806300865c96cf110c2e8416582c605942d045ff8bfe1b7a336c66d05352d962d585c081fb036c07e4b5596aa197a2fdc6d90bf619c414c4b59843608a223fc5d708fe2d6437445b78b6e09842e842638b6e17a413185d08c07180c3364b6382b600cc0bf4b6187b6110c1fa4b5f87b62d7622f83f496b719b432cc6f50cb12d6637586a896af04fc14d46a18dea1a825aac6f50da92d4e04d820e96a3083403e4b4f8ad21792355c5c108f60f4636c86db0d550f1e1e3807907a12d360058013060d06c60ad81b09697106420980b49693025c021435b86b601225a3c5e10296052409582b2884b0b3c2124b4587620b3c1ba4b4380ee01e42394b41883211ba331c6e30cc52cfe03c807b0291011604a8044967b1a1459dc6c50c612ce61958b37898613342d0415f8bae1adc36d86ec82bb05740af85a0966b0ec41944b3387660dd2598c09d165f0d5c0224b2d877601f2595c3ad025a11ba594c12902912c9e04a8b22964b02541a88044829f2c4458b414b829e01dc0a54b2386b2011a590c5390bc92c7e1d683ce963b13ec27a85b30ba217642d04b1b812e011a58cc09b05520852212c3b106dd107e2128591083d2c5e458845311692c56096814896130b245844b13875611c619f82c7065511b6238807b08d92c460968b0f875a11ca586c09916170d3c0224b0987062c1e1d4836e960b0eac1a3832896070f841f1859f044e2c060be8175002d2bfe29c8afd8b2e2bee23085e495f30d9428b84570bae1a8457bc6f50dcd2bd60b081ae95e7168c2e184a515e31b5c35ac6eb0d692bbe0e186538bae194c36686ee95db0d9422d40e38b3e08a2059c0b301c52bae2d1843d0b8d17162d185af0b892ba61ee83df002d09b610c828104e609b2573c46715cb0f6422b4ae3830a06722e0c5a30b81) (q (ReplayFast.packedGroup 6 0x2e0c5df88bd003604cc4808cd3026223e40f8812711da021c08880750c361b942f786190dc618e4307866d00ee06041b180e701d6050402982930372083a1b1cb83024e23b403d85d3002602841ba800911b223fc1b180f700a92efe5c181331202334c09888f903e2049c4768087022201d430c86e30c72065c4778bbf1809334e2e9839f074623fc5a288fc99a303ac0734ccf8262049c49480870266262408885d311c6028c061840513062d144c2839f00e931d64b5823511e92efe07581271706044447788ed177e31d2666c1eb02ae174c30f864300ea061c25b85430abe3332649c07f010e020448288bf0552324a666cb7f133d24e62e9893917662562665c15719930a242e986650cd21b4c35286410c42061c03a84b7074e157c5bf4cc799862472657c15b195d33161ba893e998709ac4b3467d8da619f2660c56f16311a1e3358686997f024465e894503da07bc4a68957053e15bc10a4cbd8ba607240d94c278ba60e6c6138cbb98fa255a5ffcbff00e932e630d8074996f007404380ed0082189c05b4c5b810e02044908c5b118930ce05280a312122e0c4784c118bba043c60880410c0a1b8c3158c3311da236447988bd01ee19b40d38cac986730cc06080a101cd304608880e5182132d64ac826b12d532ce338829c996303ac0778c05119532be2e981c703692f360ac8bcc995b02040298041195718243094ca9815203021ecc3d908ce1162653c131051932960ce8ca38c8e1b72650c5dd041e01dc0488c9f821e039264ec27903f60a7264dc1b703bd198637586608c9b021c08a814101822f5c31e46178c9a1a9430b4c998afe085264bc907192b0244649c1d1041d301604881d1180932465d8890c8ce31b643384c8f81360532646c16d0455322e19b89129913166412f8228990f170c642c5d70dae1bac37446478d9a191a641c043005e08aa640c00b005a31fe08780e698fb15cc2ad45ff8bfe1a6a63dc3d108f931e60cd890698eb177403b812718ea083a63bc29f051531d60e8810e8d471bac3514c73868a0f2a638c203053119b62e987688cbf197c37a866c8db31b6c36c4c6f8c4201d2636c911170623e2635cbb1176d23de47b8c699706243a34bc6eb0d2d319e0db895c98cb0a4c4074c63853e243a407c5d3101e0a0441a46038532180c32f4c61982a261262fc9850742262a62ec1310521316e0938b90970704bc5c14c5982fe08aa62bc5d3075e31562b6855a8c4f189c3728606988b242c281891697a707dc5e9814f188a252c0ca8199127622a45918b7780ee02545bb4bd3988a2f4c4a58195033224ec4548c53805e30c258bcb1711392f4e629828d052231142e9825117a60ebc2af4bd38bb207dc15c858d0b2e1364588842711ee25f45e987dc98a731140fb85d90ba601ec0888131026a04e4095855f05722fc426c828b045e1f0c4bc897d074607e410088f7121e10140548c20989f0ebc03e4c4d83c607944a24bd9877611ca5bac96512c22dd40918bd8988b31346228c4e984b0e8c1cf8c24989f2ea42ee8109189e090c5bd818b001a019446d8782989f177408489211212237c07686f6988b04c46224bfd833624d246ec08d17f9236e46e88db117603b445f48db81ee03bc46d48dd91ba241407988c0989b3134618800b173a06540178bfb120e036c37b4b87826a2e1a626cc4d173a2ea40cc8c4f113931462e985570abe15841cd8656989f177406d81090ded31362cc8597188a04d409880b4989724bc08a88fe988b31141484c11982223ac08988ec989304444918113022a242c5c188f2988f004c0744c33818202a405188da8be307dc2f84c0f9866303c4634c4584be0a322f8cc430be10d6e017835a98870264620c359009530fe1d48374985704e423945f981320d1c02545f1835217d40cc85f107420e9461145f1835217d46158199011607a40a78c3f114a01d430d86210be217e4324868b0d8e310462181bd188a225a621c1a903d201d430d85f10c92310a622cc3503d200cc62181ff171622c42818547096e12ec457809307560d14034832b06ee0aec1b44c4382ae174c2ca858d0356140c4588c23168a12ec26e87ea9883055c0f481b9176e06ac2818b8b116130fe2e981b3176e073461a4c2f8ba6258c5a28960985717d46178ba9185530f62e98371182a0ddc61dc01b00a930e606088f2986f02240428896986b06540cc88a0986707040de8936985f30bc09582a1012a051c0218bfb001603a2617cc2f186302640214c2f805e30b60ca891e8c131b4c3044c2b8332227a611c5d311622d1445745f58bea307e09a8245052117d60a78c1f11e217d408a81231846248260fc07f183d17d60a788f10352309c0f480750c3a17d43178c1901860ff4236846712a930a60468042984f174c1d083a5184b254c5a2895098472c444aa4c2180ea2f7c0644c1f811202144518b891189306605080a9183130761fe840508ee255260dc09d029930665ce8908982f01ec1484c158ba62d141b8838711a1304e0458089113d304608a811b1209303e0dd88c2901f174c4074c0d8b3216340958ba904b20a42605c95309762642604c6e50c21301e2e98909122e12ec5a2891495ef162c2eb8af70d9d3016019806498071b943244b41876e2d02600c11301de01d402a8bff8c321b8c3074bfd805a) (ReplayFast.packedGroup 6 0x30c325c3fd08d913661498287045e0a2c140894c850f0a4c0438181022201dc1438001121232a431586310dc61b14307861f09b201d43258935003e066c4a3894b041e32fc0dc87a91189192e0c089090526021c03b81f9128e301410788c50372150e00d87a889b330944aa8139129a0a5c61389468003060403b8199000232644864001822206640438ca90c621b1430f86430002065c46f4001822232a431886c50c561b8c30784d90c96021c03b8197041e08540dc80010a8607cc2b7898c8003174c0a88001036e231c3d4c0ef00a5150e30f811100ea190c03d85d3030e12dc2af898d0a86036c3d4498d92ce32bc4a1464b822232a431886c50c96190c30f808700f601dc2e9815703d601d40c384b7041e157c0dc81ab199a150c135813913151366043811100ee136465486310d8a187c321864b0332065c46f8cbd041e085464a81b9126e055c0f5856f035601d40c385431285237e088807b0ba624e40ab81eb00ea061c5f384b70abe25d22a5ccbd192a250449b813904d624f226cc1810332065c26c4287827a0a1a26ccc9712190a1e2ee81090303174c0988133024e06042a5828709b2316c4a68955124233946678945171a06dc0dc801101ce03ac46f8297128e332465e86c5118a185402948df8c9a30cc46f44d9931a2dfc26c4ce19716258a26cc97f024e04c408884d912ba248c0438ce319c201d2671c97f00f6174c0fa81e712ce31f44ac4ce199c2263226ccce7131a0a1c2a58131022201ec2e98ce301ce004400980a106ea030431886c50c3e1a1403a81ed03de06344c2898b096e13645f7898299cf049c01d808718260204673892499c7049c01d8ceb19c604c46758ced131a0444670807499db07b40f1896a99d72634098811100f6174c6758ce719c201d40f681ef18fa262a670c2870a96338430f4ce78cda049c03d85d3010e23045c58ce7125d33ae09385dd009e043a4c6c97f050e152c0938133026204444c4893112ca021c0f6898d00ea1874369862f0182028c473498d92fe04cc4b2807b0ba62f044cc8b4506ea264c00982c9074a039c4c6899f01d6008419b8b8b0ab623542b98cad037a25ca5e0c07b0ba60e741d08993133e18ee26c855e850f0a1c099822f030225544bf89650cda01ec2e9818b002a22f41ba899f0a062662143c181024e04c408885d31782316c4a68921184a33946678945171a06dc0dc801102b6039c49a80eb050e1b943088053118a32f40cd8946850f186c31d8075050e0502667c181184a152c098894d18b619b4088807b0ba607b403a861d0da61a0c66789530a06255c2af84b717de13244a84ce5803a237a667c181184a152c03d85d3168a0dd44a882bb0592101418a8337129d30962e98c2497832f045bfc3a7117a2dfa5e0c97f0a9604c45e086830d0a1b4c362861d0c6233944ae8ccf03de22f44c54ce597821a0c369861d12fe049c0888ce51246021c45e807519d307d44b34ce597821a0c369861d0cda049c088807b0076174c0f68075010e304c4928ce519cf140c63e893297db25fc5bc893697832fb4672419380f6174c4c28b4506ea260c00a82bb080a2f040c94ce592fe08bc0938131022201ec2e9818b00220054073837501d624bc4c28963010e07b403a86190dc618e466ac28102812fb64bf822f0a9619b45f68503032212dc2688bef12c12fb6117854b032212dc5f788bd09a226522a5c1810cda049c09981311706044447888ed11f224044bf808719a623cc0f680750c3a1b4c341854b045e2fb447f8503117a240a5f6c07b0ba62d141ba88fd002a0aec164819311f612dc5dfc337062d188625b818c8a972e0c099890119a604c447c818111e225fc47981ed024e23b4043811100ea187c36286670a9623d414b82888a972e0c099890119a604c447c818111e225fc47981ed024e23b4043811100ea188435286c70c3e1b14333807b0ba62efc4778159031a12dc66a811100ee152c1448561052608525dfcb8302662404669813111f20604478897f11e607b409388ed010e044403a861f0d8a199c336807b00ee176c2e9816d117a240c281828911fe0a4c1b88375041e004c0ef806301cd22f603d85d306c7132c2af41818cda049c0998131170604440c088ed11f2240404381f119a62fb45df8075117a186430d801b0dc61b9430785ef032e23bc65788f302ae0d8c07380eb034e014a5f6cb830302066447a4181824e00ec5f6818119c7021c609892483032fb40c0866d0266044403d8199032e25cc49c8ccd19c31b146644cdf874e2dfa66ec56f12652fb603b8bed193133464978b4512593326318811108ce031a5f6c127032e336c0c08133022201ec2e9829317da07c46688cdd126e25040db8151199133760998caf12ca15fc657811100f6174c2ad8967074e01d4144861f0d8a199a48fc923195e247a66dc077010e020448f88c103a233662bf821299a307c40c0866d0266044403d8ccd0d8a199c1444bed830219b409381330262044403d8929127a021c657895d199a1b14318863f018205040508cd0830319b409381330262044403d85d3030208d449489890332065c0c18185010e25ac49e8caf12ba15fc2ad898b074e140c03a89850c3a2d141ba86d313060aec3418bec99af01dc64c418182622e0c0c0819918e9335663e89028303))) (q (ReplayFast.packedGroup 6 0x244446f88ce91a32fe44ca839d1335233e4c4813711f1192e09e81810002066c4a088cf026e006c46881bd126e244447c864b01de32b249bc2970f8523462ee813d0302013c085800112fe242c4ae80ef052e1e4a467c13d000225fc0c08941026e233c49b893c919f00044bf8159031a062c26884df045e05fc00c80370066233c46883371821250609d8b6d12812f8e30c8074977f2e2c4c24ba388ca04f40c0800112fe24e40a7813b033624ac5b68937920e09ac49b4b6d8b3205640c58249045124ae495893c927322f4000492b92ee09245bc48cb99da079c4ae400180f6174c62a8000807b174c1cf83a3130a2d144c14001800204d401e8183830607cc0fa894c8307255c0f8898a807b000409a85d3007a255c4c5818312ce06dc0ad81971285060e0c0826b123900f600081351196060401e89551312246c0c188c184d625922a1cbe31331060e2e981b702b6065c4a0403d918204441d38543007a2db403a861d0da61a0c49581830332065c49c4b6d8302263201ec543030200f44c6c909033224322a1c3a711820604088807b0ba6150c3368909131a242c62280750a062d141ba861d180e245415d82c90da6244c3418bbe931b060448fccaf032e241a2a1c001025200f42a18921032e247a461c57f079d150e1d388c1022201d430e86d30d0600f44958183074e044403a86190dc6183c2e98b6d036632f465781b9032e150c461492b80f6174c1ae8375002a0aec16481b712be25145d18c2e807b0e9c460811100ea187436986830c321b8c3078001025204d403d85d3131a2d141b8837506ee0aec1648b8b12562fc401e88d101de30f25f8c94f118a00840778054807b12ec18b803d066e3004467492b924224b44958ba389762efa4c6c26b1277114c4c248d984d624a2460c001025204d40c08087011202044828929124a230465e828784d6248a000c00111e20a1c48181990c2a23d2143c00111e2232c4808cd3030223ac143845311fd0a1e143818111d601ec2e98b4506ea23f415d82c9097623ec0108337062e1a0437285ef0012029446c48cb8002060409c813711f223ac4788199032e23d44778caf04d623ca30ac07b09b3174c63e42878ba605440ab81b711e500062cc858d017e000414384d90c2a09fc12e88ca8ccb174c1d083a519a1190632086d30cca0a22465c23503e20604088807b0332065c46585f5121e24344838caf1926332c48548cb832e0664465892504d6247a465c197033208d4135893911960aa43fc48cb92b632bc49d4615850e000430a8929033225dc4b582a91195185605f800117ba18541438c0d0302241408880770332065c4938925123e31dc14f898c89b3000405f818109b22f745d18911181a24125eec12d027224a25d1c4d905260a1c00080bf022201dc30a8199032e232c606828b124a247c4c6c22f042a336c0f58cdd074e2f7403a48df8c5e32a2465ccd712d51b4637586d10b1518564c48c0d1261136614380bf0b32163413f825d09b117d648d812d1209136611a8724850f000449080bf181a25340c08909050e09ac4a242878002248409689550302242403d85d3036e00541ba818388a6254a000c28709b200040c185f5045e31dc4a545f583060a1c26c8001027225546128c1903022424043811100f6174c654864d0c6203bc36288c50c3e32f403a894503de32ea0c1c4d9050e000409e80bf128e2fc462b85f48003185400088cb0c621b1430f8087022206640c1807517ce315c4ba48cb8222185409c8181033224344b980a917411856000822f027231dc4be8615032e24ea30ac181121e021c088807b195e32c44ad8141174607ac31f80750d8a0e7c1d18615187a25ea000c139010e0604088807b0332232c3368197121a241c657890b199a1b1431f890f02820a7c0758000919704440cc8087015232a4326863101d603bc36280010c3e190c0cb88df053e232c602893a89b30a1c0438181022213644c68199184e24444b580a91952193431580eb01de1b8c32588cd0c0a0104602801f1279309e26c898d03320a1c09e85d90ba6065c61381b3186602a432680eb01de000415b826b118e301449b4c33830201dc66c890c984f263426c8197033202fc2cc858d04ba0a1c09e818100f617742ca85d316fe19b44868907195e0744485810b0002082c2ad891d188a140c5a28c0709ba20325bfc0a901b6193226cc4d9131b25344c688c5030224242e9826b128a06dc65e815b17fa251a4c6c18112120a1c04381110ba603bc0a0863f04d61b144a28615036606e42a5c01b00a5136609e81810bba042411a898c850f0a4c143822f0516136411a854b131b192c0c08911015204f405f813b010e04444c680410c0a1b8c31587a8931b01dc00c801b004223344c68980930f174c0a8815718cd192e09e80bf030204ec199864b13020cdc19d8983130e238e204846c8c97060448880a9027a02fc09d8087022201ec03b864b018618ac371860f11c60f241bb839118762332471c0ed11c526361c880668a97177409e8181021608bc1458235122202a405f813b022201ec03b846d07fa030c31586e30c0a152c1998b7f130e10244c1833713192dfe199807b00ee0cec4c6c3c9072226022a5c5dd027a0604085822f051608d448880bf027611940438041003e06642a58c748f53) (q (ReplayFast.packedGroup 6 0x6a44c5495b8be6174c49b8b4518ae337c08f8967128a25740f9896f17ee18bc0008291045e2dd44798c1f12b5199e5c588c88be724dc62b8cdf023e174c4b785f312fe18ec45e807516120ea44af866706e925be000807f178d17ce2e989370be6253e0db8015187d24ee00d80568be7315c66f811f04fe060c03a86190dc6183c2e9893701b617cc1d4801b11be015249bcc5708a6266c66f811f000224dc4b181ef12da2614148822f11b201d430e86d30c5e253c49d48d9810e022446c892e92db09ac4b1493788a624da4a7c25119522f2249dc00112a609ac4c2893b051924de2e98936927706644bd829f12e124de4bf81b712a6056c0cb893e925b0ed42e981810ab5249e14f897c91fb25440cc896e9193022404088c891f71a0c18b8337129e06644b648e792b206644a248e58332254a46ccbb112e106062e9818106e11ea618a83fd01a106061e2807c807b174c62a40018ba601ec0c0803d01120204000890d117e2e2c63e8af68277267c2028902800304ec096812b007a0204000897f0be609ac30a46239716235230ac989119a114c5df45f392ca231c2298ce0827700f404480870002249409d8bbd124d04ee01e8087000225fc46c8922807b00040c0807b0ba6185401e8915168a08e457b40df8c4601d201ec615000225fc01e812b025a20d4135863a807b1854000807b0ba600f409c87a901be04ec2f98b45047209ac62f45f382721854000897f0be504ee4bf8961047204ea3d4c7a903da07bc4c1823913151ea64bf895d12c208e445e40df822201d401e80db11ca1874369862f0272119408880df04d61ea2472c61d0da618bc30c86e30c7204e4000897f12ba24dc49145f392c209ac4c141938da617ca09dcc2f0742259a01ec615007a0604000897f022218ec0c988fb027624ec0d481ef00ea186430e86e30da618e431788e511ce24045c2893091cf00044bf86150c76060447d813b127606a40f7803d032604442e9845311ce2d145d388fe91cf18540888ba711f9239647386150ba6114c4968b45125e03b4472492d88a601ec496899101de305249dc03d0002060409d8bbd0c2a01ec11c897891f7000430a897f0c7604d41358834832701ec2e984d919be264c5e0819291cf24c407688e691c3174c5be48358ba6260c4c48b45127518ee4b48c2e8c2b0604000897f0222185431d8835123a242c47081ef00e920d647d8835027a04ac4c0854291f7036c5b688350c761854000897f0222037c47d8075174604e44ae81ef13152e8e000897f0302044403d85d3027606a40f788f312ca101422980c312c618c41ba86c505760b243428315066e257a47dc83502221874369862f11f6119409c87a98f52233a47dc61d0da618bc30c86e30c722db401e80010302044409d8bbd124e23ec5c2c141170a32a247dcb6d0c76000403d85d31202114c47f83750cce0b2447d4b6d906a02fc09a88cf130324ec000897f0c76044441a8615131625740f7807500f6174c1ba866705922602470c63b0c2a00040c0807b0ba62bdc1ba86670592244a46fc37706e120d6000897f0c76044430a88bd00ea1874369862f0c321b8c31c883515ee2db44b188df1246238449b896891c300044bf80ed11c12db630a883504d62bde000897f030225063368c45123924e61348af6926f0604000897f1216044409b88f319aa32a246fc12d12d122f60f68ce8906b18ec30a800112fe044403d85d306e20dd41c1883512ce257c0fa866700e920d631d8181000204440f680750cce09ac48946678c3a1b4c34182bb002a0cdc31083168c9708bc0c5463b8c2a00044bf8181074a24744b381a904d6262a30ac6150079150e5ee8989025624c229fcbbd12f900f6000803d0a7e25ac45e814e8a7f00044bf803d12b20604135890c8473174c31d403d800222f429f8181000225fc0a788cb007a14fc41a8543074208e22a1c00112fe053c465811100ea187c36286670a860a24117864b03362fb2325c181000209ac5bc8c788a8700044bf814f119614fc0c0803d198e0604000853f029e25fc465803d022201ec2e9866d0c96140c11c80750c3a1b4c341826b120a17d448b8129168a0dd4475891505760b242028c8b062908e62e98665074e150a119c23904662bda32bc2ef0969192e088892312162f54094812d00ea23cc4b2861d01521b4c3178453185e101414080c88a870e94096854283272d144cc403d97ba24a44888989025223e40548453022200f403a861d0da61a0c2e9898503262d141178983080a308229fc8df0406192c000807b0ba6156c0a785d9027a0adc46f897f1196060432b853f198d20d6000897f0302331a29fc00100f6174c0cd853f03162fb4407801502b2140c662453f822214fc03a861f0d8a199c11782888caf060400081111222262c32b853f8ba614fc41a48df8bb204f4000807b0ba6192c2ad814f056e237c495c1fb1071237e000897f00f6174c325855b029e232c2ec813d056e06042ee85db10720a5c46f8911009e03bc08581dd0efd237e03d82971316237c1d083a518c1237e14b818112220004088865780ea066c30e893d12561b4c5bc88f90c5e08bc654464b827a0604000897f022217642ed8561174624e40a782b71196192c0dc81db03ba05645c5818d0316134411788d100ea195c30e82970da6) (ReplayFast.packedGroup 6 0x2574333850312be1ea445e8123022a237c4c448bd91ae01d23d4c39b073a08e44c146658c62256c09dc63101b2000409d88bd12fe199c49686650c462dfa332c5d3168a036400087a90cca24523d4c5d300021ea433280d900022434475891d01120e9403a861d0da61a0c1d488c105760b244898337062a0ff4202847712351ea606c80011706243448e8089074a01d430e86d30d060ea4460801305760b2448983370f5122f6318813b0ba60004465866581d218ae0098c3e827719b462b862b12fe247c5c18bdd18ae18ac4bf891f000203a405080110c6223245c1866d12ea22f409d85d9118a238447f88d700ea337c4cc8b11056e199414b873091af1874369862f0c960302462cc570c5625fc48f800101d2028400980110c6223245c1866d117a04ec462836700e92316336897f12061874369862f118a140c3258c38918b1874369862f0c321b8c30288e9132a007402080c306660ff4268832c8c5718c406c88cb17062644318813b0c5623944c5462b98ae060c318813b11962e0c464800101d20044050899d0c56068c4628b6d07422dd2462cb8d0372000407480a101ca03ac4648b8300ea186430e86e30da6183c31788d70332339402988c5039a2ff246bc8f517aa251a315c00101d2028400980e501d62e0c4aa862b11ad04ee62b86310cda25e44bf891f170623245ee8001117a2c3c09d4981852e050209dc91f000203a40508b83061e2344336898100ea1874369862f12062634281813b018526365de896492072f64481498191fe266420288fc92eb25c44ac850312e925e606c897916fe0eb44c649798c62315c0c188cb000203a40508011170623244ce847318ae060c31888cb1706232400080e9002202844ce830f11a201d430e86d30c5e25e462b86310306232c5c1800101d20284464830f11a2066463a88f5130230824cec5d3036e2f7a4c7c98f01c92646090811716fe2c44476498f80fa177404e8093021d263606c800108e62dfa464c001010e02245f488c892f323c460e80c2919703644c6466799da232c4ac463181b219b400085d31716199c488895f01d2004c31885030c8730fc4c246318cce2e12315c00108ee240c474896712ae26540908235003a055c2048be5133a18ac31886e30d8a189432180b9030e0f9c25b898f06820caa4aac00101d202845c1866d0742140c4a288f3046a030431886c50c3e01d4043808112462e4446348d781b22dfc00080e901422e0c4cf8be519be18c4362861f11ae01d2333c66712a9235e043808111ad2556000894e926717745d1491f81b22502333c91f171625fc4aa8b83000203a400880a101ca03ac2cc858d031608bc12b897900f219b42bf8b19042a0a4c4bd89330a06199a499c9030c9a24ca4bdc8f30c9a248a4aac0d90cda000448e89791889247e06c83ad0cda00042e9891f12f62f040748011036e25542818979075626425e0c3ab1229247e000897901b22dfc5c581830cda00042cc858d0ba6247c5c180e904ba004405081b717be021c0408bc111ae140c4978b9111a52f062c68595061e13745e48bc0923f0364336891d1212247c6224bdf873619b45ef80750c3a1b4c3178be50a06254c5ea88fe97cb240c5ea895697bf0e6c4a288f3046a01d45ef8c3897bb048448188ff17b3140c4794bd5846a03025dfcbbf11fd235e4998b9111ad2f264b384bb12892f064a288f3177f08d44064bbd880a030a5d3c1f112892e8e072807d0122026c0874b9f8cfe18125c5c3af09b12e1606c80010ba624445f5895c96ff048409289011706246a5bec6790cee0a725bac96712fe2e7a5b6cbe712e92bde1fe847686c7174c1d7836293270eac1a283ce9317174c5f2498192e6101447a497d989a07ac4a3497b875e0eac4ca49558756258208fc11d023e262249dc33311851a2e372868a926f251465e88c4924f233465e895c91fb01d45ef80c291bf2c4449448c18ba60dd2333c92f0c9a23fa311c3b308e50d8608e836081b303641d6800108e5185614982888be7079c0f889468a7f00045ec4361815208d461040d998ae17cc06c83610c46262430a853e8c47188c08e86668c4702043114667933e07bc2e98b4513260e9403a86190dc6183c4be897317160ea446f88d486c317cc06c896512fe25544be836081b317cc06c808701120204498897311aa2ec44c48cbd1181036662b85f3133203644c486670a7f255429f814e8ccf17cc30ac3610002249c14640d98be603644bf88c081b317cc46085f312aa315c4cf83a1023a07d403a80d906c306644b940d98c361b942f786190dc6183c2f985d3197a06cc0db88d50372054400d893b00a60d8406c80088be7315c00089370be6199c13588fd010218544bc814e91fb17cc62b89370cce09ac4af81ef19be047c2e980750c321b8c3078981029e25ac47e861491bf06f446f48fd837a0ea446fc8df127523ee03c82148ccf24dc00088fb12f2199a47dc5f318ae25ec4af81ef0ba624dc5a28cdf023e000403a86190c3a1b8c369860f130223f45c58b0907520dc41ba8377057601f447d809d09762fc44904981926e25f6000897892f709ac2f94181875206024bcc3a9129f027c03e45f398ae00042f9894f12fe2574148828d029e08bc1288293176223cc5bf892292b706644b5494f92b624dc2e9894e92bf)))) (q (q (ReplayFast.packedGroup 6 0x36c3c98bfb0216023423c8b2f132d150e05f85f90a862c3c326c0bf0c9a060c09d464d8bb20adc2ee810b179e0a5c22985f511a9150e2a1863b8bb6174c5da81b28bf32c3c08f45f581de1e4a01ec0bf0ba600f40db815b001a17d403b807b0abe156c32685f90c75193600680010bf2229a2fac5db0ba606cc0db815b03c200342fa8c290c77000461a88a28beb0004453808d189d00f62fa807b007917e627380468beb25b41d78473023d150e0008183114d0d2630f807484a300b45934183805a30a206cc02f164d02fe00085990b1a174c2cb80d9022202fc4888917113a24240f88b8b128224746578cbd036606dc1d08907117e06e400680250306015c04185f5120a11940948b3104ba23ac48c8421046a10044044183800222741bc8b0d122502fe06c80bf000222ac03b8599190503760178b48817f037405f80010bf222c206ecb8b030602fc06c85dd0b3216342e9825104ba03740968543195e32f40db810b069200042e988a3113622dc44f88a1112e08d41d0802501de020c3c383651801150e06c80dd025a094405f80770c620d1c32185990b1a09742ee810b04d6251446388f3124608d4077878884a302fc06c85d3026e04ec1a38251001a06dc08f425180ee011a08fc26b12d102fe06c811100f613644688183023e26144a6895f1306261c16084bb017e23e405482510a0625744938caf127a009400485ef0dca186c340807517de020c2a142518b1a253403d84d912be260c25d859509ba17742e9845301b626243d2814f825a042205fc0bf08a6233a08fc58d01b201ec26c859509ba166408f89531336302c31d807b09b2266c605858d0b2a13742ee812904d6036c4b187a7197a042a08fc0d900f613642c6859509ba01dc2ee85990ba6053c12e80dd025a193433281a3195e32f40d981b7021606e40a8868304a225444788921126e24d416080a901de00940418009023e014a128c001046a094444d468380021a0c12888a28d07094400088af112e227c25d80ef0f0919962c6859509ba0944318464d8b1a165426e800104a222da06ec0d900ee174c135813b171e03740db463b84ba2efa318c00104d622920a7c0d90ba604dc09d826b029e2e3a1a4c097001a0d240234619813e14fe1d5807c829f053c0db40d981b2174c0db814f027606a604f8193875a01f20a7c09701b904ee0008b16823f064c30940dd801a010a02bcbff00ad036606c811f01ba250208fc11f1222053c5bf411f829e047a06cc0010bb6174c5c5894101b204ec13588ab130a257c04b850312ee06a41a38047005e00b45fd88db03be24f446681bf0ef906a604b82a90a7e051a09dc0d9171625042c680010b2a174c26e813b115626144a6898312be025c30c413b971618c406ccb8b128216642c6813b04ba036400088a512ba258c4a288f312ce025c11a83a103520c3c31d83b708ee0ff41b08b11068e248c04188c70c8700b402341a98b2a16344b084dd1792203209dc13b171625040d48b41061e20d4318c26b128106a62c6859509ba06a404b85d304d626144a6898312be186625d850301b61e9429fcbfb008509462bf835909ea2dcc02341a9800209ac455413b82762c445e2413b92c62e2c4b383a10002229404b890b01b2248c09d81a900ea020c5c488c68353259c1d0861d0da61a0c4b48b4108ee25841fe82c117920c7209dc3ad171d0136018804c81b303640f681eb129903665d3895c800304ec06c80010522090c5e840d9827600042e980d90c862e0c074801306ea0ecc1468291181a0a4c117825081b300042e9864301d200440db864300022e0c318813b0cda14fc0d4897501b22e445db8bd30c32140c0de88d28c3318c447340d981b219b46248503189514fe09d800117060a341488c0d052608bc29f8251800203a405080e501d62e0c06c82510c9a048c498425191da0464480414f8776136206cc13b000203644b7861904a224b40a74251827603644b7861900020a44128822f051a0a4c4bf8bb1118a039407488cb126603ac05083b512f607bc0d440d9827619b400087a912fe0a341488293045e094406c88d90cca039407488c901d602845d88b8b12f6140c0d440d982761ea4000829104a2090c146897f0bb2235c06c80e511be053c15c8145189d237e06c800101d2028407280eb02760a44117828d05262ec44bd81ef171606a206cc0d9123e242c0f18b8b1219235e09d87a900020a44121828d0bb2231407280e90142232c15c814500fa0e6c03a813b00020a44117861d0da618bc060813b00020a4412180d911ed232e00080e90142004407280eb02760a441288bb1126601e41cd8baf00ea235c47648c582761ea400082910486036448747a9827616642c686190cca2e0c4648ca718ba0a7c12c46658112021c09d80d91922241230cc13b000216642c685d30c320a341488293045e19945c180e501d2303412c80eb0022028414f81b712fa25ea332c13b00020a3406c890903ca318c48646198c320e6c3218001131d1866321800101d2028407280eb170604ec1468291181a0a4c11780750c32187437186d30c7218bc0a080c111d9190e46586318276036400085990b1a0a34148829f18d2096209dc0d90002174c09d891101d2004c32180d9027631b4488800101d202840088631119219b4332894d12fe) (q (ReplayFast.packedGroup 6 0x185a41ac0a5016d203e22e83f48c2f06f430b47a987560ca23d2c0c3167600223c3c3ab07911bd62bd85750bc91bce03b828c83af075c2f246f1802a0c22377c15d02fd1bb65e586248dd70f9c05c46e98cf61522373c6cd019d1b961ca80688dc704ac0a346db8a361992369c2c706820c2a367c52b0bc91b3605682288d93024c1c880688c2f014c30b81aa8d8f02e421680c28d8b02740a446c3859a0b2c2d0425b813a0f22129c2530b26096a1b0c1f106c11b061cf8bee8d7f029465b46bd88c22d1a35cc09b0429129e2d284a687d7169c1f545c38b46170a2e3c5a30b8d0fa62d383e88953169425444a38b4a128a252c5a509491ade36d86b68ccb1bac33246918dd61a42328c6eb0ca118de37586368c531b4c31446b18dc62f8a33cc6e30d8119de33c86768d5f1ac4357469b8d621a6a352c6cd0d7d1a5636686948d131b34344469f8d9a1ae22c5c6f50b151a0e37a86bc8cd719ac364467b8d4a1b1a336c6c50d3d18fe362863e8bdf1b942f746698dca19ea2ebc6f30bad199e37885d68ccb1ba42eb464d8dce175a324c6ef0bad17de37685d68b171b3c2c540098bee00222f7c5ef0011190e0548bba8c77117c5b046318b6a2d9a317c09d163d142e2e9850a8a1f174c287450d8ba61432284c5d30a1100f61ae803c8c3f0004611461d859e2cd230dc02f163518460188b248bf3000445a45f5800222ca2f9c0011161150e00088ac8a030004453447780022292232c00111450d9e00088a086c7000444f43218002226a11cc001113104ee0008896823f000444e40dd800222aa060c499002d02fe09480ce80eb047411a8ca880871a94334403d97a20064012c29f19ae0a3200cc0250032000401e812701d2002c59388b11156049c07280eb17222e0c00088a7113630dc44b889903ce0484011804300a61844372861b00ea0e7c58888b4808700040dc81bd171a229201ec0190002030400c8001017e009401e897f0cce00640218b830002229c609889b113e048414b88990146037409988b5073e2e9206ec0011706226c07280eb028218f431f86d30d8a18bc30f80c300ea0ff41cd839f08ee22d201ec019000200f4060c043115500f600c8001007a02fe02188b0807b0064012803d008703742ee8043185201dc64f403d8cda0d9c2f98b830002228c4538c13113608d409080750c3a1b4c317889901460302012c02500322e0c2cc858d007a049c04d80e90022062c12b82a9193100f600c80bf004a25fc00c8b830b3216342ec85db007a0ad412b8ca10cda2de40c581df023e04ea01ec025003200f4336818b001a00440748077008604ee012897f027500f611c8097007a006211cc22f004a25fc00c8b83000222c444f889b114a045c0f68b8b116e0e84281809f04be328410a81b90ac2152436186c90da619ac317864f0356000c06040258032009409380e9002208e42e981b684730064012812701d2002c11c866c850f000445442398136010c09dc001116222942818b8b116d009600c8025017f000405f88aa81bb177464040258032009405fc097007b17740218b89001631fa012c66d0002228c458889f03e2045c5c588b70742140c4528b8d195e32f40dc88a1112e020c012836500ad006601e897f01ba245c4a080bf122a0e7409d8287121a24444878001113a02544bf890b03da03640218907001600640168031037608e445f891311d602141bc812100ad0a1e4bf8911120a045c48581ed121a022c14b8001113a314c486897f1216241c0dd84cb18a104ee06e803d12fe2e2c4a040dd81ba04ec2cc80d9045508e60948249019d04ee06e8b110275037601e897f0002176c2e980dd047222ac4c2896b12ba0d8c4af850301320a1c023802f005a2fec0ed8c0f11b61df2143c00106b222aa11cc03d12fe25b401e80dd047209ac143429582b205fa143c0990bb20adc4bf895912460a5c14a83470c860a1c491429592fe114c4b283ad013216342cb8295005a11b42398137165e108a14ac95912460a5c143c5dd021617d446340dd807a000414380dd11550a1e01e80dd047109a61908422847325fc31840dd812e25fc2ed80dd0472077c66c4239812e2e2205fc3b9047100f601e8909017e2434000889d013206545918906807b02fc01e8269129a25ac00088ab01b2065449e4269807a02fc4c289290226315c62f896b1252022c4a681e500ea186c372864912be0004455828704d22572143c1e5000222ac0ab8503035606ec0de893d119a00bc61442698132176c2e983591646011c006802d03c206d2128c02f008d047e0068c28807b00f4588811e8467023c0a6411f807a02fc000811f1162254c4b880d9032a24fa08fc0bf007a047c31d8251027500f605f85990b1a176415b8543007a254c4b8892f052e17e44cc813704ba199447f403d8a86176405f82b7007a174c3268465026e0a1c0d9863b039a08cc4908c2d124908ce2cc858d04ba115414a8297101e1a0c28084ff0f0e224c47887f904d208ca3c3c1950ff208d4477468392ae06544a142958b32163412e8455128e225463a87f9052a319457c80db0f12018c40042878b32163412e85d9056e32d41438297101e240c6618503128a199611a87f88c9b02fc326845312e5150e2ec80bf056e150c4b8892f052e17e458789988bf30004458892f0bba) (ReplayFast.packedGroup 6 0x1a9e35086a687a30f442e34c0b85ea12d2603c6710b8905ee180817b09693006093807c923f080c48f4bff8dae1702423c437087210ac4234bfd88661d22029c08b00a5190609086408d83048c360461783c6185a07ec27701f925961d2896492ab027c4aa4bf1813e3362478c02311e1058e0b18bf08c4704cc3114b8f80462e3a58dc5eb16352fee09480d092c302244b048df8156237a0eac09303a9233604788cc97f3039c00985d301ca01ec1ba813100312416294890497ef05bc291892c97e309040c74a5f82b2063a4a1c5671286171a18cc2bd063128561dd8c2a83d7055c0f5470b8e021bf421d870a92d328544b48a5e97df16f42dd832c909f213429e884e97db0d5c10248e9811a23a25f5c15b02fd2fa624b801697cf0b1c3d445cb899225fa0e7c4b3006e05fc27d81cf0b9617945f2c38d078d2f8e295849906da14225f0c20f0a6608525efc09711ad128e29084a2958316ac2428ac10b852f76230810e80a703dc0294bd989662f5610d822a979f11741fc4bc98202019a05dc0c30c5a2e4c05d4bc587ae0fa25ddc6d707ae2eea5e0c5cf09f517ee2fd85c68ccf199c2404bbf822a022c47e4bbd853e0a3a5ddc69707d1285607b80ed14292ebe29a8afa974f048c5de40538382014a5d1c3930de92e3e07b8b8e9723055c2f74b8f810601525c5c5bd04b902e6011808301712e262cd83f8970b11442278b7f88ba2dd61ed83f881bf079404280de96e72bf423083f896db1b742e34b69834e09b25b3c5ff0b8d2d6e2cf8593084d2d1e2d685c0968304fc2404b358a6617922f9c03d0be52cbe243851509492c9e2cd858f08452c9627d84f9091612d258fc4850945297622e8908943f0e3437a40b981ee02e2509ca1314ba03cc50f4a1381ee03b450949ab87b6117424849a987da111a4d2c45f07f1268e30989ab134203bc4d446138c26269407989be8c2703dc07689a28173015430980b89323148c4c84b1b84160ae258bc5370bc92c361ea83e891db0af44764ad7832a065c4e84ad395a612ec56b4a838332065c54149199232089a0b5c59b0b3e05aa585c2bd066a0c52102c02d04090d46018835095f3003c00a8af195d20fda4bfc3b9065519ae26886ca829b01ec03c814c8c9f07a40428bf48a8f05940c540c9823602a406441eb83d6061a102c08d008d07f6281815703fa06ac3278c030cd632e4102854683fb07fc0fe897f0a8d2b1633885c695831b5c35a84a2955f0f6c547c5bd0b4128ee2908a3a949b121c2514a3b85ba128a517c6490d2a0e02510c21f0455267e29c806303b9267617582fb002d266e01a806a9333272454b83371531265e5468a9b0a062a824cac5a3087a24024c8c16f095125ae2bf82b8888b11144b5498f8d360fa24c6c52f0bc9262e3578480931328ec51780ef13f5261e2d78af2930b1b5c2e149838bc60772134c5b904d125fe33d8c6e92fb28dc07789f292f7149448049798b3e08aa4bac5a3190d25ce14882b692e3069c1b28aaf149a08d4547496f898216824b6c59d0455196e330865a8c031804370496b8b6a174248bc91707d125a60798a2092cf05840c64169806a01a20b3c16702d216824b2c4bb0635258e1cf86b092c3021404589a492bf02440e4806892bb04c4070495b825601f24acc12d00f9255e1dc832e92ab15fc1d583ca92a7071c4a8c15b035d25362548af10b85251e01b8896928b15944a1c5fd0db925060cc89f48ccf1abc33346eb80561baa313c33b07ce189c020493f814602a44f746278c4e02e249ec037002d24de24a85bb0b4119060f68157046a19040c349238762248a49ac11517c2031a499c09100d124c6230892f80c6043a496c485094924a62f485e4924f16342f249258a4e1792491c2cf065524860938c1a861b179c2f24305860a003c186491f8c9217f42b3491d812601a248dc03507160b2418349198b3a12d248bc69b0ccd245634b86b50946161c1f4491382f208aa488c5bd084d243e2de8256921b0bdc485c3db07ed24261ed83f4920f0bf425a4905891a1422354c6a908f5240e2f585e489230bf41fc448f8922123c00b46718ce20a6a480cc850b8123fe13d813f01fd116e1eb845a91f30e8435848f7811e01f247ac03500cd1b0620286c1167a0322479cbcb0c1d23c607b805291df124c2844027810a0de4013805691db008419b8317173e0102475c8eb158a0cec56048eb866e0ce456148e9805a019a473c12f01560382472c539073102c605880e091c3025c0188b0a91bf04bc06748db82fe087411448d9858e106444948958a52225246bc3570095235609c84748183126c06048d3893a1682468c45f0bc9233e16982d10b4123361c9810500cd1606082858111970abc2f24581820a17942c0821491930eac19546e587b60fca0eac1d50dc90aae15585e488af0f5c22b48c78436089a462c097188122fe04f8c98916f0edc19848b5826a01f2459ccab00a922c609b80ce915f14ac28748ad96b60a62455c56f042515e62c085790bc922a629885e4914f11742f248a5841e085429981de9147074c287859d0451228609c8b2c913f11041ed8b68913b0af418a489b8a5a077a44cc135189d225e361830a912b123428746138c52184a449c3b706511bb60958c1a816f1bb405b46c78c1218a45eb86c70081185e04580f70046))) (q (q (ReplayFast.packedGroup 6 0x254c297848d0ade142a0d9c5eb0c5614bc57e86990bca174c087814508a2012c2fa813b06ce21d40df81b308ed25c616480168d3314bc3158afd09be11845b2814308a208ac116859f0b26167410e821f0436058c15084b5017e32f44208b95060e2a0c34c85a312e12e561648b0696cb18ac2f5896b0a5e2bf45b2825f0a5e118457e84df12031cd434c85a312012d96230852f091a0c1c25a82c9169a2d941b746998d322202183c52f091a34140068015060d2d9603d8ce496a3028c0614afd84160782315cb650bd618ac297845f0bca165c2cc83f9193e08ac17e8cec8c572d942f582050a5e3474019817916a205140a1810508a201a42f285f515fa174c2c68599191221041148cbd054202fc315801896a305d40bc80330bd614bc5a885e50ba606d423b84510bea2eec43a81a70e912d462f5846100d201dc03c809116a22e5415b4d1d96ca14bc115859d043a12d448d86c9130a346e2b6890499db05e448e4ac399da21c2448caa513ca066456146999122214c34c8870930b082c0db81da92e324044b887f292032b9c648898504ea24020d5c5030355346600a801101d22e7403d8d1791820062684c2d506dd2d966848b6508be0fe41fd83db089d32d65478ab79a0e32d2423c279108d275e4eb8ab703322a72641c0771905337e1db832a96cb1cd466f8461040a2d92409c2811025337e68b803319be247268bc52f1a1234564b684b49a27168c60a4a8f84362a3a5b2c6f508a217d2421c84316c9337e66f859d1225337e2978d0919bd316e13c852518b525c6409889112e221c2688cd030451343e2dd8cff0b41343629281c499d30b1c00b4a838a5e34140da49c599d227145418a7c9a17096405785a09a1333ec3644d078b7a30424c2c7f30fde1f6c3f587b30432168c4c24d05835e143a681c21d043e005a680c2f119ed33fe1108cfe8d9300d43644cf580f60caa43ac875177533a667a8ce899ff088c00b4cfd875a0f2267dc17919e107f60f981fc99f316141f4414f829e08ca67bca210456087400b46998a2e1a6267ac19b032a2722603c28104e6301a679c5bd07c6088c2d047358e6a2eea5c5ca1508e611b409b8b8a99e308b4115821b04cd33be0bc81e099db214c16d88809087206c41182db105520a64218819086e20a2421c43910852eee429843711012d9641d883310562eec5b24ceb88ce1d72674ca911506273a673c22304a9239623088e499cb03a40834ce3815a108a670c51d12e9337e0bc84b480b7016c10481dc90eb1c5c21d87128e931d3c21d87388e6b10e443a4435886a1cd421d87488e6b1cd421ac42f086a2112216c7550e7a10b43ae48b1884622c420e4cdd858e0cb266dcc910b8130be2d28c2e95532b24554819913d1335e1ca8bdc995f099c113499185ba26423abc4330ead30ce6578c3296a317ac5a882b897d316e42d08495892a2fa266ac2ed07f124261ed890907f21104669c0370612334600a817e96db2db42524ccf88822422377c0370ddd19be328866e96db1a7c5b64987890e261a666c2670451332e2308cc699930b7c42e47df8fbe144c28c85150fc1331e298830c997732ec2b34cc5891216c429e8cc3830a12f2616c3bd1859263e21b898e997f233c198469b85c22f1434d84a8997b108421183b708e532ee2fe8672996f01ec1e44ae383f62b8a65ac3e11601250e1018942996701ec1e64cb187c20c7c16b4c5598aa175a657c3b306e115960ff8564995b0f842d04cab83fe250a654cb930d0132861308b58993f05f41154c97992a216601a810c8fb31b7435284bc8d330f5c1b2843705b60fa41be86950d311f2e3e585250a2e1f623e5c8590a321f2a22cc3d708b13256084810d011e01a248bc585122d324e5a2841c90eb10f442241c383fe070a423c1fb0531210e21e88149083211c42088750862210a648c5af0b562032645c44f07e5321e219843d0e69320e03c846e98672d141b88c33084d08ce084823302191aa61b286a8987f30fc1cc464d8c9a1a845764ae795ce320628b85190fad2b9e3f7852510d91fb63f685190a261fc2354c4670d522b9a3e8c7d10a2e146428987d298ff051415b486987b6110c1f947ed911e147c3f747d18fa221a429287ec910b0b241b947d18a3a147c3e847df910a147c28d87de910b221429187ec98fb033c213479f8f3e148c3be4c798b76125c2d04c778b3616440c484dc98eb168c4804c6d85b20fe2634c5b90b41319e28a85190ef1319601b83f8949b148c332498f85be293435dc98f0d7530ee61d85c098c70ea41b84c61886e0b7c1f44c5f806e0c2a62dc3d7122d315e17089148d071a0c36a4af3890a16ac5794c558cee327248bc5a7122d31462d585c2989b00cc0354307896a13b41834c4b8066019a624c1f703b5311628b851510c530f60498066985304fc614498587ae26120afc15f094930ee36b86a315cd30e62dc84dc986f2ba41fa4737887a1cda61ac07b051d0bfe22e82ff07f130ce03d80ce984b01ec61246a98d461aa2617c51b182930b61e1807c985332cc2e04c27879e02740854985891216ac36889848d371a6c35d40578046015a612c1b7002a0dd2611c59b0b1e107260ec09d079d30661da855a982b199436b85c69827027c10a4841886610f44204c1187c61682488c3e3019a2442607c9150dad) (ReplayFast.packedGroup 6 0x1b2c50084cb141207d41d288bd13de04cc5038405126922f60548111117935c609c8d709ac7027c4fc4b999ac627da064c187173203220fec3a103f935de07580e09aeb07b45fa4d7383ca253c4fc4d71875e11d2582c2cf160935be0cb89fb049227d249ec6c3127935b61dd855a98b70e8c62d8a069ad72c644fd4d69812a31026b3c2a913f5011600580449acb09244fd4d6382c2358612189fa98a706540cc89f318a62682507c19b13e525be25d82bd074a0c72263c4c712dd0d061a085ca93131c6c29287408e2b148c2908714901b283c4c4441790660a04406440d90160a044184407881a101c2d041658826105c0b24d5f8e4a0a043984d5d890a12fa38fc08702811c5e38b871e9ab716f42104d5989ba13da5d0c11b16762e826abc00506293556049839319f9354e2ce8225043a087c16b8039002d35460c6825c9a9f0f9c19a87329a9b2014140882a97132024140882c94ab09cc40d404d812e013207ec13f01f928de1ed8c68946b17145aa826c92d325a451a4a2d8a722bea515c051070125f64be8a2a942f285c52a80f3146d28660798a189427284c516430d8a660c32483c45d05fa2e24483409183be02440334d4b84fa199246ec1c911b9352605181230185031605180c4929b146c4a6469d8cfe1a726a3c57f09f52e7e5cf8c149a8b0e1c04983a90795350e6048b8e9a83024c1c888f49a7f302402a4d3d82422d42338c5af0ce134ee2dd825c925311744944cc38b62330a69cc53d0ac53126139828104da0a640d18c4899c7338c4584d3788121872685c25504b204d46858aaf01a1245648a8bfe849b168426e816504991bc600686f0849b09340c54d358486151a699c45d05fa0fca511ca23002d2e360c28b8c9377046c08989ba910300b44404d3180662472697cd170592006252cc5af0b8514be249852e941f34bc52c8a0e8a9f153c4774d2f81ee283a506c0f701da2832696c40315dd2bd62d8818515e9296e1d5832e8c0709b41408602943b11741fd45a78b4e1992508ca1101e603b450e4a11942203dc52d4a2d945a280250dca1b13e929063d48a39801e011a51aca05146a03bc5204a33946203bc51e4a2d947e03bc5194a1b945a03bc51c4a0f943603b45074a5981e6296200fc01f008134ae05480c29a53059c0d740bd8c5202f2166c2cd06112f9e19f8be69a4f006c02047fb8b5e16b43fd4d238016348a137c21904dd349609b80d49a47004c18448d78132235a0b0c161031508ce1198129021106ce05581b29a43002c0234d1f87620b3c1984d1d8e6204fc3864d07874e11ea5d8c529176134161d3854c9a0304d406a45ff8bfe2d1a11ec23b047a04840614ced87660dba65fc59f0b26108238bc4390e2d24a62e9852b125115461d485510a1132de12f8b58995b09dc3324c9384be231a599cb331925221e01b897090d7221c290886a993f049c04e8bc682c7058c1988cbf002a092c0c74c89824610045a84c6387462c2a62dc0990272064a60ac39d05820c52608c33f11b1189e00e8626854f0a9c2f24bd381260ea41c380671777003c1b74bb1891a142a567ca9d046a2b32565cacf09762b2a5cac35d0a110f6606d83d8971b086411d4b659532101454f49d5939212ec4ea4af584320a0411d40538046014a297c5270a5d239603188e482f714e40bd49078a6a241a4aac34512a923c604188f091472d1400c41cf869a073a2c0c0930b01071e0e388a295df04545a84a4d8b4a2932561c21f04512ab604e8c4e955705b425446718ce2170a541c13f08f92a0603d855a94cb142c57a84dc945303342118cdf0841289e0668258944733fc683497b848e1682480c5910b2602d2440c08d00d1135e26b85a090eb0ea41e441738606340206cc17302f2036467848718a9e06da421c12701d1204e409883a8f972a540cb89d28e9316f4656462b82fa34420c0c21b126d04ee2808181027505ce06c81730c560434490810e8c370bc41ee83f88a5f153c28544918b723042183c13d021d07062fa86f4837f174c37a41bb83762aac51481bf150906ee18381bb0382289a183ca23037a2a020b9c45f0e6a0c1c06c846108be137c0b9430789be036422f8461060e168c30d430788c2117c297848d060e05d42484307891a14bc1838b9509691a6601880488c37210c5738273182912462b6841c82e7210c5618172883b06bc285436780ee32da0d9c12f01a1069e10f8ce482e71fcc4388c5b1101040e03c820e81b317ac315852f01b2117c2f285d30206082c57e81dd02e606da081c5eb0a5e117c2f285d30b2e043c0a28143009604ec0818501030200642488c6283032e345e981bd08ed040e5d88181003103662f5862b0a5e06cc08185e502f2174c087814308a2069c06c85f50a0204ec43a81bd036211da0d3c58d0ba6165c30d820d176200642fa8b4500fa21041d9841c820706cc315852f06ce05140a18103041605cc0ee81b70d3201f2081c3670286051423085eb0206069c1598b590521069e26f825f12021a641e4410386ce11440d9810308c2254c15482a50e9221d45dd8439034d1d265328aad04d62b3234cc551075224121b3c1b302f21cd434c41a784ea168c0b681f706ce1d243e581a715dd1a662f5862b0d320ad40838b5918b91a66230825f0e4a1c843b787470b5e09d42d1897a86cf)) (q (ReplayFast.packedGroup 6 0x21c47689ff069a2f920e5ccb716f1040e45d81cb0426040c2bb82348397001c00f82370aee2f840e589f713f62c6414f810f13fa09ac0f54237917617942be8215046b0aac4fd40cb82ca032a118c23113ea007c0c38a09097618645004231896e1b2c4b381910afe22fc10981df0a6e13d4279835504c507ce33c865483d703844f741ab8e3e35dc4f741a9891a12d20c3c1a9013226840c389f9075e15b44a084cb0ab906a61d7801f00f9058e04e856d075e058a0cac2c70681061e2b683af013e061c1e784cb13ea23144d08333069a27fc01089fb198227c40438165117a065c4f941878ada054e1d7855c8197359c4f840ab8a5a0782012c11912c5001e0658a01004a27bc00383a3073a281c3118a02800f02ac0038a06823b314c4fa400782a6001c4f6801f16220eb44f8811515ee001c08e89ec82a7007c03f81928157061c4fa80110156054c31081a88157061c05589f4830f001c4f68187046a06544fe4187819628040c38a090976001c4f68123080a07cc05081a91841065662989f9003e08bc1184187830e054e00389ed0246032c5008405023b07cc05088fc804b04744fe815313f200944fa80cb140206ac08e89fd003e06541178290832b00944fa800713da046c0a989f9063606544f980cb140207cc0508c2108060664502835b134104760a9811d13f1054e00f894f02a60ebc50441ab98b607aa08ec31b02a6282401289f5000e27b40658a01003e06ac1b083fd080a281c08e8c8300f906ae00f839b00fa02640f541538196280401289f50976001c4f6801f02a606ac18d81a913f208d44fe8231977a27ea0d5c02513ea06ac00389ed004a27d411889fb046a27f40a986148463032c50083a5000e27b408d81f301422f6a0a9c0cb14020e9401289f50976001c4f6811b03e6028400f822f035230842028c5302a6281a0d4c0cb1402001c4f680a1003e01fc03e83ad0752281c3608a02804b135c00880251ac2062a012c00701ae24040088025063627e40c588c5117e088c12b89a10552021c4f84153835227e2012c00713da12dc4fe84cb1412032c50083a5023607cc637867b04d627dc0128bc281970eac0058345019601244d040cb819627e400983450656066426889f48197007c30c40ab8022192a012c4fd0a99001e00389fd049e27d462989f9004a27ea003c0ab13de001c065811d87760ed40a940cb800e02bc05688bb098e001c08e80ab13de02b4057855f003e22ec11885a10a0a032a08ec007015627bc0098a07023a27bc1ba8507019508c620d847483d706644d04187803e01fc6274007815627bc00f800700fe01f41d683a902a7281c08ec4531405001e50480ab13de047412789f503e622e449d893f18de2fd43228bf302a60ff40f58a01097625bc4b2831d13fe0ccc00382c50586061c11b82310d3227ec2c589a10daa0ce42e08a050b9e1d920f5c0ab13de004c00f8419140e114c50188c9185a10920a9c0ab13de07cc08e824f13ea24fc637867b0c8a004c0a98a0703d612ec49a8a0083d7093c4fa81f30022007c68284fd036e27dc0f5822f01a9054e49f8013116e2804692824f13ea12ec05589ef03e604746378645045e07ac0c389f702a6314c4f9895313f124fe05680ab074e0e941d08a071402280c5a58d1e9277007c49d85b90b76035249dc0ab13de02bc05680111176168424981b70195093e6b2824e89b7135426d85a089af00440c6424f8022062a0f9c1f30022062c0f984d7141207d412744d783e60044265818c89a7134c26b41f393ea07cc504801f075e35ca49ac3450f51230e1108c7718f122f63038345069a28044ff82bd12a627dc5c880a112a627dc01289fd0afe182c31f801f117e2c6414989f104d6045c4f78d77028122966b589f08c2b007c5de41ab98a627e20b2c087008104460f781aa818f0264025404386b201ec03b88c2803f007c0b289a0803f007c4fa804313fa27ec01280c6808701ec03b804313da04dc0948a0713e218544fc857f0221185600f8940822311e41e783551409031e0cc89f880eb01ec03b83ce8087007c4fa8235022201ec03b804300ea031c4f781330332281c4fc8401080a15fc5028a0106860f3a021c01f13ea08d40f881110c66010c0cc89f90c2a22fa44dc573079d180e1398602899f059c0db431b811602244f88d691341093e6b089fc803f007c0b2c077188100fe1d28a08803f268400f86cb032227cc0cd8d6f13f227b40b288be803f268425b84cb09a2133c5048a01074a007c4f68135025e04a44fe89ef13e2021c47689ff007e0584065c26b13ed00fe45d81891ade093c065893d13e5007e2658a0909a228041d289a1063600fc5038139025a007a18dc9a100ee062c0b0815913e6066c4fc88a502cb26844fd819b13f20aa414f801f803e27c201fca01080a282425b8111045e031c31a868702ca0c7401f800517b607d40f78b9913f90596202831a82c70d541e7401f9342021c4fe811100f601dc0b1822f16f205840c889f313ee1344265819b140228244fc83a51aea182449d801e82c7268404389fd00f622ec45e89f3033627e44fd889b141207d449f8a0109a206340b183fd02ca281c1d38934913701ec03b856f099622ac2ac8967113524fe08881f5074a24d42028a07026624fc5ed48bd9342021c4fe81590cd6) (ReplayFast.packedGroup 6 0x1ff25a3c03715d117fe21985fe96330f6c5f44afd87f228241ef83dd02ee05c400b44c1899613046854aed88be0fd41ef8aab9556043235dc17115d108ce46f82328d5b167c66645ff88ce1ab22c2c2451a01128e17085ff0b06161435d84a285130a245ff4ad586ba153a3e3c5230a2a1f1a532c49314c92b4629c806303bd2b3e2d789748bef09d42fb499b80d6266c01981a8958f03042d04ab785c2205211ac1a304692aae421810e94a706c44828bea944709941164a178bd2283e2e885930451282e5688a9d09762b52504c9ff0455281e115859f13492816115859f07e9280e15185e4940314c448149ff8b3e0fe24fec53711a127ee29685e493f316ac289853d0d511c7e031853903c101b603680408bff148438f442f885e17fc4f8426f84e609ba4fbcacf14a527d607189a493e716cc2e847d9890a1f624f8c42f161927be0cd89ca93db09d413b878091b700dc46d49bf9a52143a4ddc3bf08e5180622f83fa83b30a045c6860118a1048609081d892fb25f450b80f701da282a492c5ad124926e657483f88e931d2451142e58806100456342d587ce00ac172418185aa060249fc59b127d0e5e1cb88f4935326ec4df81151371268609880b09093119c424497b99fe25ea4c9cb9d020d262e5ac828a930b027c1e7496592ca218c29287e292cb148c29087d492c7169428d8cac915b0a044568af48cb709bc32d8af48cbf0a0432f826e92b30b1c66f494f99fe005c24d8aae8d6f148435b494596ce31821dac3b506dd250606680b48da700dc25986d2927724ec3c9493f816a1252137c28104dd24ee1408788911f167426e41f1911e145444441ed83e207b4546423f847e0a2a267c5930b32167c26749258b5e202248ac45d11510a262908c56824b049414440f188be03c2486c5ab1ab9154629385508a130d0c2844653813e194a0e6c1cd16c5083e04f820e9203117466a413b976e04ea477c0811a4d231e1ff8c62918b110448648bd8a662bf22a7c5270a9d22ee10d8ab6839f056c0e748b98a662612363c0a30d8d22961dd8b8a91371494655469b8a421a6a110c22118f1220e16382d107f114261d5825a877314241dc807c811f023c47a4853867e1e1a3cec08f17911dce08d8d2a8a9706f42a54765806a0b241c58308851307d4144474d86861e1a326c5e90c991c7e170843912291ade2d185f718ea1adc2c18a3a8da3303c2e346c18a6623422d8c5b117191ab663d8b468ac714742b146a9928a170a353c48519851a8613e851f0bed0b0e2f582c28387147c0e1469381b61eaa329c3af1135071613e80510ca60712347cd090b4119ee2928d4a8cf313b406c455d8aba1422335c48b18d1199e5bd82128cab0984463464d84ca089c2c985d08c97086c65a41a98a5206a2322c2190da111162f482650889190e42984331091189e22f810e8367102c0d9462186aa0f1a30ac4cb0321162e13a82730ee50d861d983608afb233c19440718d02181c18a807100811536140881a8a7f0d143c3437f814a189a1b2c033021903d62478179048103c6078876f01ea110c3ae40f588ba03d43a340f9967e096a07ac76908521aa2078c7690b461c3422e842901e20d9407c85c70db203d4432851506fd03e621485c108ba0d942d186d70db203d44328515195903d622e80f90bee03d457340f18e1a1174078853f0a2a2b9c07a88648a7f1174214842b06ff10a42d788011a2609ec65b882281f3117413e87d701eb05e428240f18852145c2d180f106fe03d42c285c118ea1b7c07c898a81eb145c07a866701de193207ac0f901ea12043538aec81e3145c2d186930d1e1a5436c86a10d5a19242e0848101e216145764507898a1e72282c5e302e63452278cd031a2e168226bc015035d131621985ad187511d6008800b02fd00be0178048885709dc63a441b88ba331a1cdc5d312490dd60c584dc86c30b241ba435b88721d321a0c3b312b10c6e2338882862f0b143a9842b0eb50b1621c8bfc8587082c159429789261234278426b8a6614e41e5424f8a4e2414166850884970f6c69942418a6e12d211ac53b176106ae2c98591134a08ac16c8aaa830f117c6454159889e0fd208ec1770455032e2f0810e807f155c2ae83b50a1d007e29588ee800f001c08e89f903d2061c5044007823a27e462189a1033227d408e89f9000e310c4d08a0f02b2063433584cb007e2802003c007003e27d46b080cb188626845bc89f30336358a090c0ab1785047604f80ca803f032c62182351341001e0658d63000e310c4d0819b0332007c4f9815913e9007e62189a10332062c4fa400793fa08bc08e89ed0242032c03f86b117ea18e45eb811d13da04840658c431342001c00f809d013e27c44fc8643052e06aa11bc159127908d60cc8d62823b032c04f89f9023a001c00f8d65019d040e16383288197032c081811c8463328427b41eb844a24f2081c0cb0636310c4d0801f11762f1c501810314020e74160819b030e27cc4fd8a090d962f345bc82490482092c0f484b7098a27f44f685a102422fd45f98317063a0ccc19c833707fa28144ff85cf1351040e00f853e819727e42bf89930462280408181870afe282464c83cf069a27fc15e8c4313420d344ff802106660e9418b86870c1a032a081ca01020622fc66c820b04620e6c4528c431342))))) (q (q (q (ReplayFast.packedGroup 6 0x1c042fa82930f161c4c28184df14b61d3c44889c313a227944de89a7136a2584015811501ee028c5cb4503941225ac132844d108217d43c586f50ada089439c85eb056e2f344e78701036205fc62c81510f521d7c3a78891138627444d389cd0a06185c4da49cf8bea05c40bb89cb8a6606dc0ee878b974630f239cc57f14111c4e39c86fd0e261cec13e878a92d728242f5896a90eb0e1443a48eb99b224d2448c19911d51c0625987008ebf0e141b9474f954a272a3a1cab515660cdc4e7469b8e9e1d7c34d87428e03334418545178602145a37fc96911221bf438082db0dfd28265048bad0b7e210455b4641939a272c4de864113bd2a9e4758199154b2a9419b8aa6956f097c4928ceb0d5528261168a0919c632dc158cab70561338e5d685bf19a9034e5ac80d2930b0eac4c242138136084a66cc4cd119d335627d817917e1333644382c902ea0c2a663c01d0036001a281c9cd13d6140c4f34cc197160aca3adc2f1060612cc67b424b85da092a218c4310eb532d617e83c6990300bc34c822b0b3e0fda63ec38f114d213e4278850975b2eb4132876e975b1dbc2248a1696d3261460e82b896c732dc13285e914120ad455bc0750521282659f8c1c8ccf0ae433382b4891f123c67f8aae90ab24dc24a8d0e88f714742b1848108f6159c68381e902322eb232bc205139105ee0bc8539045605ec2ce865682f705e41158cf70b3a05ea3c5c5191a251d0616e8ab68e6f03642f64729850231c230dc61b14120c0c67b4719886621522d3c17119ed145e29a822b164a0bbc68145138a6a2c92125cc6f0451085e3b487250496145c10b87310b5e170c36b86610b7e2da438b424b8a2e085c21485130b4e1cdc3c587190496320456747198f161ca421987188e6f169c28b85af0e2231f428c89748b4f144c10b84290f8d144e28b85130b16169c394c519159d1c6e59787628b4f1c6c28a8ace8a27085c21485bf0a25145e2df8cfb0a2e2d8c398870d0b4e14543b145a78b5e170c36b85a70ea91c0e21c87288a2f16fc28b817901ea0bc41818d03195d145e5b185af042e1cc438185170e8209ec56785150e6d1d0621e86fc8a2f16bc44f85170e821c32381c7570a2a1c0c3a0c27b12e91c0e21987028a2f145428b874096c71cc42df82170852144c67d874b0a2a09cc567451388be2d8a10bc7690e4a085c2898730842f085c3b64c99864a11444584c078b261144631494382f208b23f4c9f505e218aa356c5bf19e1144e289894286a300bc11642178d5a085c2d785c10dbe1abc5a0421786a21ab42df821719f616bc2e086e10cee1bdc68e8c9c8d5b16fc10b835119f616bc63e87110a3231d2206c2f11a050d4610b85bf01b213b410bcc07042e16bc2e086df0d5e1c142404217980e326410b85bf04ce1fa41aa84508533066455842178b5e16fc2e086e10cee1b5432c826708be33344fa86ad07ea262c10b8351081a09cc4e9823b03320a6246dc22d11b627d264cc831180f16bc2df82670b821b5c35a8b2f02da08b2120c24104dd1cae13a87b4863f164c631831f1a0509060768c0681eb288407a82410b3a0472382c705027e1caa45dc597117531be2cf8c6e89ab163c26a465b84e6196a251c439094507662d581d88a9702042a54c8b82e624ca641c45f140924061ee89009743167c6a94ac381522e8245dc59b11751b1e00e86c6931f14544c7462b8c5608b23bbc27704ea1dda069cac301a51df613a877c8ee309dc3b8477d84ee1df263ec6fb04fa1c423dec27304ea1ef23c5c27904f61bda3bac7750f1609f43da477584f209ec3ba4c7b84e609dc3c5478f84e609dc3c74c6d8b7216746368d02983316742c9859f05ae306426e4c79940e0be41154c6d864a13725aac16d18da12a21b0c019168a0d84213427196aa09c263bc59f120231be17f8d0298d316bc3924bfd84ea1fc23bcc27504ee1de2540ca811ada31f2580c27704ea1dfa566c17518a5295e1798afc9267281c4d2817d160107460e88932943711044854a199abe2b32506c27317f91eee50d8a0d1432295a3dcc2730f7116b62d585ac8ef709d413b877a8f1b1eec3bd82790f191eee13d827d0f75200e21c880298b300540078c5898cf27d411482f985f20ba46814c638b3e338a630c4391009316e13a82730f85315e09c8135083d1ebe13982750f5d1e7e633879e98a708741154807827e32722d6c5ad0b5e201a580c17515d1212e18182f1002d1f1e22f861b140a0fd41ef8b008f8b1f1c3e285191095313e0498c4a988304ec15b47bf84e609d43df47e98516103456644af889e0fda1f6c4af07d91f9e3f387e89877207c29287be985b01e403247e78a26147c3f3475188721d42445c53719dd1fa644585190fd12ef65de8018984304e465e4c0f92d21c32514c5bd14512ffe09f870687db0fb42d047b984ea1ee25fec2750f751d2e21c874a97d71484332458b84ee162a5f4c015001e05fa5f2c2750fd52f861ed842697b7051408446bb823a1aea5e4c5a10bba0fd25e1c3f701e20fe25dec5f3027513562cd84d5084d1d76219875c97330eac2be475988661d624a7c5d3129d071629281c49723117c66745a784f6169a1f0c3e117d12e3602f8308971704ac14844a1894219125b3c27514992d8e35683f48feb17b457d454d969615343fa4b4b8502) (q (ReplayFast.packedGroup 6 0x112402d809b036313ac06c405b80b6093404d84610bd62d641148b790b2616742e884f70bd615b42bf843109ba0ae4191825a80b7099427b824d044a177439e88eb04be026c2bf826509ee093422f842d0bc617ac14b81b102e205dc02d82b7119a094a02dc4610bc606dc02d8c17079106c6230836701aa12dc22f842d052611d46988ce503620a845bc8371954e190214bc4f70a5e05842368700849b08b404d845f085a0736115859d0b26167c32684f70bba17ac2b6857f039a09340ad8c7f10e9073626881fc82b716742c9859f0bba2e841268105056d026e04d815b04ca07342278c80839b056c132809b052e07340e98370895f165c1ee8037092b245418441cd82ea12cc0e6437182b60a5c1b885eb04ca026c25784cb092a2cd422785f48a07221400c8bb716f6312a24ac09b02b609941b88297095e00dc27b85eb08ea2fa46698295092a24542c68430899700dc27b845d07e2348c66986f1041625c42a78d4106ce140c0708c0e895f056c13284f702b60a5c1b8826504be026c2278af907ee16442cd8b79086315b449a84dc852f314c14b809b1442212c0ad826509ee0dc414b825f0456164c2ce8be706eb15b41ba43718136056c2188370832f25f40cb87ba886309943ad84fa852f25e414b83f701350dc604d829706a328741e3429782b6099422741cd82fa2ba4257415b86a208b40e6809b02b6174c1b841cd8136073401b8296839b026c21881cc898f058430a8bb08863026c0ad8929078d0fce2b48d5882b7056c11643718bd60fca0e5ccc10549056e0e5809b0bd60dc422781d30bea24540ad8431006e334c1788d108863026c1b881cd889e07321f9c9150bd615fc1c4c3670d8a0ae21b8c1cb02b613ac23a84e50bd6026c2bf82a505662cfc5fd825b0d96303420d41cb96c613e40e5837109660e220e9c1d30c850dc60e581cd0135056e0ad822c83972d8c227415b839605e40ad84f4852f0f1c1768d1082b7056c04d81771a220b2414b820b08610a5e04d817102ee34441648ae906e20a5c2f18afc86e30fcc32e83710bc22cfc15c443182e205dc574861d196e08a45e7818b18320dca0adc15b03972c6c0e582c282b7056c2188539078d10c60b88179052e0e2627d85e913e50a5e22785e9054a0acc59f812b11ee094e0db81dc83a7321c21841cd81c60fda0adcc050136082c0e983c708ba092c1cc40d3878e01d43298bc7003d026e06380d30136056c64981cd098e094c132844d10820aa430a81fc84a717ac12941cd82b6314c649809b01a6062c0e68265089a210426381fc839b17ac2938b1b0572089c2b781af052d056e04d80d302b60734132856d055317ac1cd809d037621d448284f6839b056c04d85eb04a6026c2f580d30ade254c2248a0f0711056e04d856d01a6026c15482650bd6131c15b8bcd04be0e6c1c4815b039a05e40d741cd8712210422684f7039a153c1c2830518ba1bfa263c57f01350e262978bb109ed0aa62f58527057215bc1148953052f167428541bb90ea153a04dc0d3055213ec27c81bb013606a42948841089a131c48d829703c208ac2c98a65099607f214bc09b01a60aa427d81a9059208b427c81bb0a520a5c6298c930ba6062c15583890456164c26e855506dd131e04d80d3055213ec27c8841089a241426581fd0552034c27d8653120910764da89c301ee269a154c09b144500fe01f850a84c701e42ae41bb8c3a1324482409b81a6174c0dd826309f613e40ba81790962026c11282ad0bca06bc2e988951762155426383851a11026e0dd8263089a13ec258817902ea034c14b84f90136210420e84cb13ad098e0dd809b04ca17a4159812b0892098c148409b81a60aa404d8953055e163c27d84f50b6611242e8458f82f222ac5d841bb81a606ec152844d09f613e44208acd02f206bc5d884cb08da33ac55442a584ca17a415c41bb99aa09942f4844904c617442c885930b1e199c0bc8b1c81a7282406981bb040a22f46298351009609941158077041a02542268841016206d430b41bb8376034c6298c930892193442082a5055216160c581fc854b034c11641fd83fa2b5c4e38199150907f654989ef14fd06ee0fe80d318a628242f5857f056e25ac132844d108215d415281b51a2a35040dd822b134225a437b41fd92d628242f5857f056e099422688410bea0a940698c53036a161449a81fd001e26843c5861792d206ec37b458592d6099427b80d31926314c504818b0ada16142c9888e8b0b034c11542a59412034c62988b881a700bc06941fd8f520eac19784df18b1034e0fe85850542089412f844914120a9429988410bea034c37a809d0d8a2c54094836716f206c41c6861714b61c0439d88490ff61aaa380c74f19d622444f44617941214cc4208293096e137c3208c590e7a24d45534585941207f42f580d304a514ce2f58265141d0a9622480d303fa28240b881770a660a9442085f51206140e46681b713050a9650480d303fa17ac13282538566072e09586c481a707f450485eb05520a940e580d304a61124507884113ee1c920fec96b04ca21042268a090bd61ce415b8585179a273c0d88503001e00dc0be84f7096e1c4c2fa856d0dea1ea43af874f1122270c4e889bd139a27ac4f3811503f9140e504896b04ca113442087390bd60adc5e68585139e) (ReplayFast.packedGroup 6 0x524032805b180e08a20a4c06b08ba280402d89ab09f5025e109866680eb2c0463a406b878e32dc035820d06ce05241b385eb00ca0a4415a406b8bd60e24032c07500d60194132805b012e11440ad89ab1781056e2cb89a505da0bfc2ca858d04ca036412982a1077e13c204bcb5f0e6a17d203ac06b04be016c2cb85d30b1a025c00c8c1716f60f22035c06b00ca1184500826500b6056c5d782ad00ea144c112817d02ea070427c415b84ca01ac0328461140213ea035c06b0afe0f1a035c06500d60f1c13280d880d70194035824d1a460f1c1b385eb166a03a464b406b80ca01ac132805b08a202fe1ed89a480d70194132825f00b60f1c2f5806b18fe0adc3c38cfd1846107c05f80110016087c14b84f680d70a8403583c700ca099402d86f509ee15b40ad853f0986024c0cb82250922264a0cbc05b00ca2d7c1328735039a0f1a0adc3c7054217ac032825f00b6056c1158b7918722c9c61188df1aaa041a035c26504be016c1d48d0909ee16e41b78425002622c2032c26504be016c032829f00d6165c2e9858d0032025c06583831709032e5a288b100262cca04bcc3300260dca035c06504ca016c04b822500d605f40ba81c10afe13e2028c27d00a2343204bc06504ca097c02d806b0456038c0cb8451012e032a0cbc26500d6038c228806504be08ac2c9805b12aa318a07cc1971345025e2c98c63043e137c04b82c708e2337c03d80cf197d025e2bb8d1480d701941328d4680cb01ac04b826504be016c0dd817d02f212cc25881bd0b2e174c2c685dd00ca0a8400c8b4501f2004c68b8c2d187d03e65c288b080cb176415b80f916f601920dec05b012e08940dd806b135612cc0bc817502fa09940e08b85037a13e439a83c50ada2c4459482a9083e232446785a90ed21c34390876f0a3210aa0dec1bb00d6099402d8097044a05f40ba81c109f217ac4c6825f13561cd4259817909f217ac15b8a5f170a2e8c1c2856d14a606f416680131192315c0728969154e1e520ddc26504be016c27b84fb0b7217ac0dd85970ba62fe408f82d7054200641d48b451182004c05f8b11084d0b5e28085970b720adc1b18b7b022617c426488a1183e109a0ddc26509ee13ec16b806b04be025c2f585310bca245439a845100b616e41e28b11165206ec21083d30e7a05b4392876905de1d844c7875285df16bc2e086d70d6a1c6a16bc26509f617ac03589150e6a114429885e509ee025c5d183c503760b34008800b139611d2166c0e7181d0aae246852907710a8e2e98493052d092e19d89a28383122c14b40f98bb23102035c0f9012e0894132805b038205f40ba84ad00d6114439a85f5052e13e42f58463131906f64e889a7083a27340de878280d7025c0e0817d096605d4035805b137203c6078890a838301ac04b826504be13ec2f582b70382114439a89cf060a2de423a8c4d12ba1bfa0e0c05b04ca13dc2dc806b012e089412f81c11a46334c37885031279070602d809704ca01ac11283db07f213dc2dc80f1038103be50989a3066e2844003824b01de28c20e0c3f7179200dc166406b80d6174c04b822504ca016c0e0817d02ea1234294829709f2118c481429789220f8400b41c18ba613dc27d85b90a9e124c2a8868e81bf0d9c587406b8ba6016c1ed8097044a070424685a102f205f4035825f031609941fe84f90966154448584070822037a05dc0a30175037e52f825b09f217ac15b856d18ba1cf438687bb1426037c0cc83371422291206fc9a90c2626bc00389ad136e26c44d983a512de1a1c06f424b947a0cdc51f41c1812e016c112818b04ca13da0c5c5d3092628da065c51305de0c0467b409784ca025c1158c7708a21cd412f821d0b09026e009830a812f03e4132809b08a2038c04b80ca81c7141430d40cb8456097c10e818b04ca026c22884290b3a164c2cc873d01960b641f885e509f60fcc187833d0d121b74575876e8197099404d84510456097c15b821d031616742c9805b09ee032c01c83c706ea024c29f40cb8456087c5c38cf70b2631b41928a1517c1026e132822b01361cd4065809701f20ada065c5930b32167c69a81fc8137097c02d822b0b26087c2cf83f50bc2026c15b80bf197e04b465e409b8b26167c5c38c21197d025e2f583c680b7016c04d8049009608140058145012e032c4c982b680b7026c02d80e3052e0994224824b13e9038e227805b80b603561328a1680eb2f7449886c880bb093418286f119062d1c1fa405b80ba016c27d82970966145a02eccb7038201d402e873c80eb026c02d83c70a6a118419189190c5612b418680e305ad017602d807501aa026c30088410bea0f1c23081c10a6a1794191829305560a8c1568b2509f205e40ba84b70196351402e83cf075e062c00f81b506e10c8e1e3861d07560e6402e83ce861b01d41e380131a8a0dac0748c26852f016c1e341c189f6016e0e0844f09d6016c04d81c1089e11241268265045a092c1148cd30b320c32129c45f021217ac48a82ed126234640bf8cf6838314cc0e0424d88be118418241c180b617ac04d81c101b2093464184af07e9093604d80d900b617ac42083050bea22a20e0c05b0136117c23080d90609016e02d809b089e09944fa844880b7093402d809b13ea10b40e0424d80b6026c13286011082070202dc09b08be))) (q (ReplayFast.packedGroup 6 0x168c33242a588760b6c1524227844e1f5a162c51f0a3a1ed2161c56306fa14ec5ca42a58b46199436b89170b810a461ed82f114520c0c178848e8483117c0058aaa844f149428e87f08417061443d408f8bd6082c45e88f5011e01dc4b9421f971215341898416843b16f42d08423048a0062104c82b10f60764402407580ea03d410f86ac82bf1d1c386876d04ee338203acbd500ea08240d4821709c6016a03ac0750b7e19e42df8227035201d4645821d19260a443e8815f04810a464b6838484831f442e386dd0bfa344c3de8a0d1a721efa10ec227035201d464585bf12da0e1410e822703521f44689823d97fa09d45f287ef04770c343d9422797aa08220afcc5b02be0d6a104c209043f016c17d82eb19ed0876630875106b60c343b442098b7e32bc10b82670b32089a0afc5ab12e901d65ea85bf00d601d402d84e309da0bd464881a90b861b5c2d1821f01a71fb433240a788762f1203ac5bf00d6241c10b81a905ea01d43fc87890f6620143fe843b0b8e1b8433b880680eb16fc0358907042e06a417a82d901a60524161848d0ba613f42d785c30dae1b7436a86e10d2e1a9432c867700ea029c21d87c910362d2c42340a7920e01d41fe83e907d60f4c2c38589014e16842dc83850ac2057c11d81851066211c3f5415f882e15340c28cc3097e08f40fa83110dd218ca03acd4d00e9034e49285c30dae1b8433086970cee16fc152843500ea034c3c188470f2501d63ed8847105501ae035821f057201d44ba85830b5e057c0b787b280eb0ae43bc820880d701ac03a805b043e138c648821d12e9087e13a82770f050876629851115ce1234276803e80eb085c26381a913360a2c133821d169a1a6403a89c512762eac5a980e1101908760d484ed06a608444e2406b80d60874462805a843b085c148822a80d701ac3b740d387d627c44168241101101d63e58a8680d701d4678821d01a6016c10f82c5124a139c035421f80b6139c0a240d385721d8c49285a3058a25d406987770ef61a7c1448bf70fad0876115807519e2016c2cf82f9124a0fdc21482b912ea0dac3bc85c106461b5a03ac22b043e08741f9805b09c6267427681a900ea167410f821d00b6267425a85e313fd0fce10f821d0516085c13381a9052226742268841143101ae4ba85c10dae09d403543f18ba62b1a1b9c07719650b2e22f822b06e608b623a82cb155600cc11643ed8d860dd21e2c1fb0bf50e1629a8384831b134c0c64389924625fc2864385981613e2166c51f05990dd60ae88d285970d9464a40e98b4e005a034c45f05960dd4555806900ee03a45ed406980d205a41c241d1806607421c2c033140d0dd623a8a208597016c645845f0f8e1104165437399161fa43e38933044a0fb215ac2b51a250dc6622886a856b0ad44ba436b84ea1dc21b1c59d127d0cf60b7815e864716bc2158b670ded0c3652c868319890b5e58f82d70d650c060d18a3485ff047468842ef827e197a148c29103510bb63d0813f105d0b5e32c85b0859b07fc35440758fa20c5c2d685c10dba1a9463a80750ef61df429e8489097a06144fc81ff0e1d0b2e0ba817d13722ba417b8158858714d42ce8d03060212d2003ca111466001a113c48d0a5218ac11382c90596164c4df42b98e2a262215bc58302bd0ad62d585af1005078613b879283b707843e081e103b5086610c87f885671d1c25187548563178c50242a98eb225343ab42a59a9a2e242178812854311840e54279909209e214fc4290dca074a13cca4914ea299c35f89e0837b0a7c13c81bc853f2b644ed833915b50a46181840c84f30cec19a89dc84cb146c291877e84a70a2c0dd422d845a2aaa0e3c9c1038e29b2116c06900ee03a2109c2730e5d052624c84d702910836139872a83b709ec3c040918122076a104cacf1015078613e82790f21073609486e68397174c36741c7866e29ba0d7cd0309ae06ba0afc5a502bd06ee6af81ba83832ffc39641bd93be0cdc56e41bb88da33ac56f41af8b3a05246814197887221e201fc1af007d05261b688ae828b051428f851d0a361f320a2c1450fc2149443041458a42148c3e940d38dba192466d89ec80d71e0c3f889630fc90196017822a80b7031c65b806517a201ac032805b028a2c6c06982c2828b019402d81b1028a065c0a441b1845a05dc688419780d6050c02d8015078e267c5568be3036d052603282b0828b016c03581450bc20abc49783c6828b28b41e3405b80d605140d8814500d6016c2f48baf078d016e0358065028a18ac02d8b030fd213e400985b9193105165f88065029217ac159806b0572051460b819719960f220cbc06500d62fc40a485eb0572050c373805b0452167c2c988db08a232f20a4cbf100d6019427d85e9054a0acc069c1430521025e1c785e480d701941438cb7029201ac0328097140215fc15283c50d79025e03281490bd2034c4a1809681a713d4032822900d6052403281970a7208740dd817700c2326c0f0820901a506ee02d85b50b3e151c0cb821f0b3e16d46818c6d064a2a0411685e906da071c0e541978bd2025e04b8cc10ccd052665b81490bd601940cb82b317160ae20cbc57f029305240358065032e248c1d58b1316d20f3c2ef85e101260e620cbc1970292019402d8327183a0ac20cbc9850291056e25984f68293) (q (ReplayFast.packedGroup 6 0x16c13384eb016103d60a6825a816302c40bd83c6816302c407a805b0d920f1c5ee814d183902c602d82670b9e03d434c805b04ce06a42468529098e05cc0bc85cd162e038c48981df01561ae410a80f900ee02c20efc3971236098a0b9c1a90a5212340b98175007d05ce02d82110352131c07a869902e610b40fe41a981ea06a40bc853718a6350464d41a981ea12cc07a805b0d3232d4108842d032207f207ac05b04ce173c02d826709d606a4017805b01ea068e52d828b03ed03d60d4817501ea068c2468529007d068e2ab805b035205f40ba8af1109e0a2c0d141a981ea016c13381a909d60a2c1088c4314b6077c0fbcd5f0379077e2ab828b109e153455f8a8b0336278a0d1c54d085a2b8207cc05b1116077c07c81f703461be430186fa83af1c8c39382ef0df9072e54c83a3153d06fe0038969066a284a0d5ccff002e1d245fc80ca833f049c64741818b7a06020cec2c51875032e11180ca832f16945f541818446289a0b3c45f10b226920b0c0cd129d050e407830907ed03fe17c8cc88123059c04840fd88721c62065c3e31281023e2e989fa80bf017c120406b8ba606042a7406980d2009c02b821708c206fa034c057042e14ac2e980270b7e1fd202bc0570bd6016c01385bf019610a4035845f18f2023c1fa8aed00d2165c0eb40cb80ae17ac02d802700d6117c63c839b199e24942e086d70d6a0672047c5eb0a620bcc5b9406b80ae081c159405780ae01ac047817702e205b402d802701fa117c57489b9199e0b64492894d0b861b5c35a80cb16a903f602b82b281971484437408f893e009c02b806b02da023c21481f308be2424300892505b20aa2047c08f0ba6015c24f814500d6009c02d85c70dae1ad40658c670356089416540cb80ae127c0a285c70dae1a5c17d80cb051232ac43740cb90ba226c43f408f8b7e015c035816d004e032c034849f028a023c4c38c608197009c2df8057093e0514035816d16da121c034808e80af016c01385bf032e080402b819f062e058202bc5bf004e065c02b86d70d6a016c10080ff08521d4418b851b1262032c2ec82ad055e1c7c0b6817701fa344418f835281ff016c0b089310286032c15682af039a1c7c0bb8d1105ce23941de835501fd032e031853908c228b457f892718d600641aa80ca82c3016c1008160833f016c10484610396067c0d8420986da0b9c24c8cb08403118452b41f388721d520b0c53908c2016c22583590bea179449888cb055a267c0b089d6833f0ab4498419d82da2cbc3b4419780ae1b5c5b3872081ff11cc5a2841e81fb24b4597819680af171c2e185af00ad029e36f86af0dba17f423d408f85c221b202bcc61087a10cc3fe889f1011009e04781e1004e169402b80a70b5e170c36b86610db61a4c13740a7811e078402b80270b4a204428d891e80af009c04787f90b5e20e428d8974804f0674047821706ee067c0dc80270a5e068c1e0873d03c2029c21e85c7146a015a053c1e10f2608641388aea804f023c0f08c910b861b5c047819d033e029c07e80270dc219dc04780ff0daa196457a40278dc219dc36b86a30d2e18dc0dc8789027e0a6c14e85ff03ce202444f8d4d18c2036c142845908b62f1447f8469004d03f60ce808f0b4a20cc3c984850ff21a8c64883d90c8a20b41eb889f0411029e047819d033e32442e186e10cee1b7435286d70d2e06e41bb873d014e015c07e80ff882e2d5c3d340fd811e1b5432c843d0b621b7c3578b411275015e37086770dbe1abc36b86370f1210f409f80fd01b62a0c562829d01fe11a423582830402015a053c2170b7e20cc3fc86a7014e14ec1048be318de099c17f419f833a0f04047821703e614bc0cf858b03460a042e186d70cc209b452687b2833f023c2c5808f0f860a040cf41f39922170c36b86b505d61b8433b86d50cb207cc57a833d0fd507ce64885c30dae1ad40f982eb9922023c3e182eb17ee1e3219ec8070f4d0bae2918bf7132a205a0f9c7b31922170c37086770dae1ad45fb8c9d027e1e12047cc6903e617542d2808e83e707cc4ba851b0ed90a062c185af0f660dac13dc523067909de17586d6840f0f0402d41f380b60f040ce416f82de0ada0cfc52312e9067613b819d10021e6c411813f04f60a04338419d833a09dc1ad419d864605b415b851b0a2a016c149838503720c8c0b682771002057c2d784e70b86219c36e8185090a191c35284bd033a067c48681e901120e942a481f3040d0e16191816d04ee0e143ba83e8870b09dc1c283d306b60c8c0b6849f028a0ada1c2c277064605b41c283e98e2a0ada1c2c32302da1754579838483c309cc0f043e1906609ec3d342778a420c8c0b682b704ee1c321e9c4e700b5029e16f80a6870b1f3c13e879686b709dc3cd435380260f82191c5bf00d633c2189c43d0d6d09c606d8270862300342d340f582f203d2186c5bb09810c0e21c8944838b07fc0e242e1894621f20afc5210a3621ba035c05b00d631e4186408f8b860c0c36b406b80d6324c0af406b80d60c34649805b011e25e4170430d856601d43b14303995a1c320afc7250b5e057a170c35507ed0ade15b897485130b8467c828880d7324c2df806b056601d415c85a30fca1d2c2e386d90bed0bee3eb84a30fb50be617082dd10890bd617084a880d7016c63c806a85d7) (ReplayFast.packedGroup 6 0x4de05d8a2503a200b400d8137070e019a09bc137153e2a7454c8a4303ee298405280bb144a03ac1378169152d074609b8a9f0176289454e835d0036252c4e4829b0112021c5488a6907520e1c17d81d115320ce410f81050af20f3210fc3ff148635041918a9707ce087c4634137817628941c383b3177607dc05d8a250036019c075813714d2041413c4137953a07dc09b8a6084f3006c1a0810883ef02ec51281f7153e2a745e9810108f229a20fbc3870266311c67640bb817629a418f8a9f056602ec534831f153e290c07b8a9d026f09e409b8282817702ec4e48a9d05022a6419c88ef0c1619b430386690c0a19fc1ae8315153e290c5848b2b152e0ff41f382bd16160c6421f82d5074a07da140c35d01760c5454f89c9153a0a04159c62314c10a060408a4301e60dfc1598a96817702ec025c347009502ee1408a99153a0d6407d8a4b066a02ea07dca9d1486006c0948047001600c40688a971216353a05dca99057a290c1f3813d004625240518403067a03ec5858073017503ee1f380230d0219a45c982e30dd60dec07d847e867b322459e88c6863f11e454e43159392020414d42fb80360d141c383b107910a1614283c885f3006c3a68387144a020404289c917be2a42177c343068e0a6e54d8a9d1486272400e801b07520a6c1e483330082181433f834d00362a7454b88c70a7e2a6214dca43003a0ddc1c38383144a2a5c19d8041047e181407580f317962984644829a85d70cec1f3873285cf2e7c02042e5906a2982170ca4307fa103c6a48a4a82d3006c1c582c9036205a2165c38305110b16521801b02462d443168c0118122e3c53442b38706006c42942b19486298407989c901022a5c1bf8a9d07520abe1aa825a8553290454c429d80361e1c67e8b64816f290c05180f7004602dc577429b91ce292a144c3a900360d541e4428594860ddc1c38b8f14490a0e00d8bc684f3290c13c89c9010e0dfc140cb09152d09e65258a43014a2dc454b86eb0c4a2f2c696877315320ff4582427181162602137c8c719521baa136c2051449098e1d5834516710086010816484a73504512424d96e22722120caa103d22a4211fc8ef010222ca061c3ad15ed001633f8bcb062a0014061422d80360ddc1bc8367178e2a6a111c3fd08020ca41db8a9e843f1a7421f42158afe2712100c3390806078e5cf88ee839f1bd41e341b386aa2a720cac40b08d902763a8876a81332a741ab804b8036012a03fc699152d014e53081b31495006e03f894b013e024c04e80991522289453489c90036087c55080530336010453e8333044608944eb856d032a2a644cc8215039e3024546820103c62a6c1ce8cb8832b087c550809f013227240498a2500a615b400d807f008208944eb809d14d2088c1998079045a065405884c90b962a7c54b83fd081e248c2ac82bb14962a6c27e8379073e0da4521868d17ae2d42116c225153a0ccc20480b0844b0cec19c8a97032a2a62111c119022a088c54f8a4b153a0cec19c8a9718222a62029c607181202644e4809d14d2024c512809f1522290c07b805311e2152c53e81b912a22a32111c119022e045454f8a951496102c6b8421f843e2d0c54f421f813e2a440f48093144a0274534807f074e046465c86b1181218e452180f711e207ec0a042198816292a10ac4b3006e08545f481b911e2290a10ac30906ee2e3c521421189d619e2104ccbb18e105861ed81611ab5081e222805a84030e0c1e341fd89660c1205ac59b0b3a02d20fbc5ab0fb231420f5c05b0515077e28f856482f305e403a41d784c201720dfccc7008106f602d826683770e745fa41a9806e00d464d41a78ad62d3a0d1c057042d067e249854f0aa20dba0bdc9511129053624684ed09c614d41de855c81f30bdc49940e79a461bc40f540b18992255a04bcbcb0cfe10141d18d57174d01de04b8ac880cb019403b8710812f0b9452883ff149d01de10181fb0e3901960ff892a80bb016c02e828b0b3208ac0178d5f01b9017602d826700ca138402d82670162017422f85cd0b9e17946418b5d0c020f7401b80f880bb016c13380650b660174112894700b6099c2e7806500ba08942d9802f0e7a016c1458d5f01cd0176058805b04ce17342e78077049a025c02e407780b6099c2e6806509ca02c403b83ab078e307466b8afa80ef016c13385cf016208ac03b873d047e07da058c05b04ce173c058822500b6099c03285cd029a13842d9817b006e1b0c63e830882f713941a8414d885a016c0a5846d19d6347453d40f9871e0c22073cb99037902c602d822b04ce173403284e5047e02c415888a7078d02c602d842d0375019602d80b10b320194145801906ba037410f861e8163016c13380b101f2179c0bd80e719960534360845f04590536224805b029905ce53b8a79066e270a073c05b04ce173c0bd822500b6099c07c80b101ce053420d8d230de2172449e414d885a094a073c17b005e016c13380f902e6106c1fb8af907be0cb40a580e7029a313c0df828b127606f20a6c54d051605320b9c17b005e016c21681a30296153452a828b14e6277c0b98a4682f7031c02d80f90afe11b41458d5f19d62a244f0819b157905ce35f81d6829b052c2368278812b043c0cf810c80ef060c025822b00ee02540d3409b8016026a07cc4f50163)))) (q (q (ReplayFast.packedGroup 6 0xe7c08c801b00420f1c1e78377075604545fa8cb90cfa30241718b8f13322fb4512402180862a5c0398a9b148600ec0978a4b01460084512807f1486028c00f80731536000c1cf8119174900ee05b801f1486010c54b802b00e62a6c001839f023200ec033807d144a01fc04589c917ea18245eb804113320eac17080bb065d022e03e826c80ff021c32b407d803e010c54b80731536000c1cf8119026e290a033ca9700e62a6c521801b016603845e7800b0142019c03f403b816e04f403e803b17da189a03ec0eb003e290c0218a97005601cc54d8003073e04644e48087017a2fd201dc043152e01cc54d803b077e081451283790e7d00ee021807300360f242988461040a0e6200fc003003601f41fe801f139200ec154806f80060ffc04c403b868e0d5c54c83ff1539007e03e8003003e0d1454c83ff0365007e01d807d07fa010c039801b129601bc4cc83ab065e01342648c73099a2a8400f857d03de133c546406f808602dc03e83fd152e000c00d806f15320eac3d483c912021122037ca43005601bc020860500e62a6c1cf88ed012e12dc525808b152202942b98152814b2a842a0804d10a101f60378a4300862a5c0158073153601f452580a5139202c405b80b91532266417340b980360eac207832f116a2a5426481f5154102de18f80028163290c0218a97005601cc54d8003073e0ccc02086050cfe227454c8343063d029600180a506ae0c7a052c07d1496290c05880a5022102c603e8a4b01162a440588a8d03de194c55040b180fa292c0458a9100862a5c0018a430ca62a840fa8a95026a186454c80b104de2f7c54e40b1948603ac07b88dd1449022e00d81e703d22a5444c8aa080fb010c54b8a4300062bbc03e89c9016e28941028a43014601cc54d839f06660d1c0b48a9880fb2cec305806f1486010c54b802b003600ec020899906660eac1e7804d8afe15b412040438006046452180430162292c0458aef17ae18f4026806f0171013600180b11496022c52180a300fa0ccc0398a9b073e046447e8bbf010e2a4402689c881170ff4202808a816302c4088cb8314c103b62078be68173050414981f9117e2a42045cbe7153101f60588a61011604bc12680731536000c521801b003a021c02086050cfe01f41d58a9908ce3052045c0031486292c5b889c9003a021c02086051796025c04540b1800601cc2298a9a81172bbc54c805387fa2f9a021ca4301d603dc129400380e62a6c5218a9f00a62a74001839d07422a6455080430116272400e81650c0a2f2c0588a97067e23641638a4b04462bba058c05300e62a6c001839d15320e845508043153a290c04589c9003a0594303866907ce0afc1af82e281172a7c02980731536000c1ce8a9907422a841a38b71152e022c20c80b08117290c54e83e700e62a6c52580a3040a01fe0108a2480872a7400d8333044a272451c85ca8007000c5508053153a01fc1128043139101fe0018aa101162a5408b8053153a2a7c521801b0086272400e808702ca04e4303860b03ce07b4604863f15222cb403f8133144a29840e480ed06fe1b2454b404380062a840458a95153e006c08980b903ce2a440218b2c8173022c54a8117197230243588639022201fe08b8a4301ee23c4138814103722a44149820e8007022c54a8117148607d40018a9701722894011808300fe04e4126407f948602e451280f70106000c54b808b152a07d408b8053153a2a7c199807f13920ce45fa8a990d8e2364525407f8666000c03f40b980062a5c0298a9d0172086400d833915320e4442940b981162a540fa8117148602e44e4801d010e04e65c081648173000c54b8a9f00360eb41c8834f079100861bc80b8800701cc54d8053153a022c54a811703ea00844e48a43000607dc512813781060de46a18cb88007014c54e808b152a045c0fa80211392000c089c0830223060c512400380e62a6c08b81f50042272415f8a4307ce00ac5fa8cb911f218a433e8c030c720b8c1bb8379144a00b4474888101d606e413886eb1522000c4af81111519008619d808717020082045ca9f0272006c0c9405382262a7c1aa80731536238c54c839d1486006c1d683c9079e0ddc09b899900a615fc2b68a911542022c0f481bf197104de54f83ad06aa006c1e483cf071a252c37a411382262a7a08ac083010e195c5124113826e11b2029c113022a014a0dfcc09171e09b209bc8e3153201cc54d8a4307fa102c60a81cb149502ee272844680e702ec039834303a234dc54f4073837e28940398a69148603dc09b8a97005602ec144837711ae27244cc823e83a301cc53483a90176006c1a181d105c218b46048284843327240fbc333040906fe1c381be83972cf457741bf851202ea039c0bb00e628941d48387055d01ce05d88d703ee013c521801b1392020410f80f314c201cc1d88c0080e727241fe8137152e02ec5218a99133206fc302867f1796227403981cb16a2086210fc9c90102290c09b8a97005602ec10f8999047e0d54116421f83ee290c09b8a97005602ec284840906ee2a7c02a88f305c107de09b80bb11ae07dc199861d133107de05d81371486327c53080f311ae272454b802b047e0ddc15841d181760d7430e82f905dd05a65d384050c6a1a1c44e4137859602ee09b82cf076202ec512838706dd) (q (ReplayFast.packedGroup 6 0x28e2de8d17118230ac4888be1005e022a050c5dd07b60c941fc83db17aa17746328089061202045a2859502e21a645de8063035502665c689a4812f125c464409181160b24599408b850e2e1c00c40898436244a043c28716ee011a02cc21b01020f6c221808701120bf417882f700b217642ca863109c2221400c821d048a2dba02cc089010e110c10d83db0cd60162044cb61010e110c10d80810b7a0f6c2f185dd08ba117c55786c30112088427481a90285022624e8375001a0242043c44310d217842db40858ae20f1a041c50b076a143a040c52d0ba616f41ed821b023a2a3c0c5849b093232dc04083f1019a032c00286230106174c4b3818d0a1902062e983db151e126410d818b023a14b42de8cb701020334488816108820cac1c4807b12ce020e146825c8103174c1ed8a8f04360474060407f890a09ea039c89309d222da038c07100fe348c378807280e30f6c4588423015a01c2039c07319d101c61f18013001601c4485407f87b6242c2118959084101f6259894680e7002c0078cf5019d001e003824b12d101c65e484ab028501be37d86f90e121c1c10188ac80db169436d40679772228a02cc2f70521015628e856680a71494515404d853e1cd2025c0371999011628e85fd0d2a1a7c51d82dd09060b0a021c3770645010665b80568077099c6334035965e05b45ea402d80b633c2014c29913a500963cf80ef0f89008e41d813f0f59008624a8c5e803f27544ec401d81a202bc1fb401b84162012002c133016a005a001c003068a0012001c01f139200140398a9b1486006c00e8a9700060ff40108a9f073e1cf419d8a9d081e0eac52583cf0146048c026857f11fa022454840218006007454b801f13920014521840908262a741fb82ea80071cf4002802106520b44197801d152e007c4e4800314d2006c19d8a9d0a120f3c5e780ba80430eac002401d800a014c002801b0f0e006c0028be70756000c5348377003a292c07680210da60f3c00f8214803b006c0028023144a0eac00e802d153d007600f89c90102290c00e8123058a2d44530862d01e634fa011c3910f0d008652e825a803f012c002c00314d22a64002801f11ae0d6407d401f804203ac0018a69000a04a454c8a431296272400e801f06660ce44cc8a9d1836058c1498aa100460094512802906ee0e341c78055032a0434153860f153e237c54a8663045e0492014c94b0042272400f899915320ce454e83330c4215d42bf857b11a207f44e24025820a0e4437a8620804702240408a91144a15fc1c883c6803f290c00e802101d6007c0398a9b15320b040018a6903c601c45128b9302020b92010c0050042000c0e68a688043000c534801b000a04a465b8146803f0ff40018a69000a1b345fd40059532292c00f800508060262002c01f000a290c52580a300e62a6c54c82c1073a000c5348025182a0084316868b18120da427e8029153e114c530803501d60404512802300b217bc0dc8151034a06d45464035800629a40938333008a0382014ca9900e62a6c160839d14960014012831d004218b4345836909fa12dc01483bb0abd00a654c807315360b041ce8a4b000a009418e80210c5a1a2c1b48489182a0ccc00f8a430146006c55084b909fe094453e80290bde055401a8a6108aa000c534801b00760eb44ad403b929224e454a4035800629a4199801b1a42210a010ca4b0042290a012ca430d0a2cec010c0c50ee634f41178a6118ba2a5200fca4b153201cc54d8a431392007400f802500423052012c01f004a290c4e4801d000a292c051807315362a64160839d000629a41998339153a058c550802d153e048c5d387a50c5a18d40a8868b0d0e0da418e84fd132e151447e808901022a4451281c9036900b60018a690036252c67e8a1f0c5d007e5258a9907fa101400f8a9e804b290c4e48a4b014601cc54d8a99073a000c5348025152d007e0018b2b14d100165218a4b014601cc54d8a99073a000c5348377003e2a5c1bc8a25000a2724012c99902d22a7c09680c300562274010c6850d0e2cec306806d16a1001652180a300e62a6c1ce800314d200b4474879d166203ac5308a9d02360cd420186eb000a189200fca4b06ee2a6400d801f144a00844e4834f19fa2a7c0918025010a23845484025800629a401089c90c222a74201834f1486028c0398a9b073a006c5a888fd17ae23840268a910796193c1d78aa0804301cc54d802104022a72010c0811486028c0398a9b073a006c1a583c719fa0a7454f8123009a23f200fca4b06ee01cc54d8a99073a000c5348a4312963504080810514c2046c00f8a9116e2272400e808900422a741a581ce80430ce42018041000a181200fcd41006a07542c04003800604640398a9b1486010c54b802b003e02dc010833306ae0d0c4e48a99010e010430481ba8043007c0218a97000601cc54d8a43004228940418379171e00943074021816e010c0108a9900ce2fb44cc402180420f9405b801f00e62a6c001839f0232006c4a5803b05c22cec03f834880cf007c5218043152e00ac001811900e62a6c08a81bb17e618240208c1500de272201dc7a9001e0eac0338787072600ea033c39504d6247201dc5e5079e179c2234021800601cc54d802108a62982010c0b7003e01cc54d8043152e0afc521802b0006) (ReplayFast.packedGroup 6 0x2fbc10d805b00660cac194818907fa096412e803d005625ea019c011001a0b1c5f7821b00b60ec45b5801904ba095c11b818904c20cb43b78aaf00ea0c2a015c011001a0b1c5f7821b06560ca40c48b1904b20c2c130802a801f004400682c717de086c1f8800f06560ca40c5830b09c200ae45d80750edd003e03c807b07620aac1dc852b0de1002649e865519e1001e10d8007002a004c00782cf05a20b4c00480190055002600382d305a2003c00980150436016c0248009010e00ae3a4885514b5002616882cf0576003c00980150436091c1218245119e0fc42a1832108ca2e742f986f3036e047c2808477023602a40ab85f10472228401585f915860022003c04f00b60eac3d488c9018e0ff401e800704362cdc26884151a7500b6130802c800f001c098805b0519001e02780810066016c3d4800701961bb44c940078072013c04080330756016c12288c9018e1ea41fe803d04361b8c0658363002e101c188858b000d02361fc8450800f09fc130805b1216001c385876f0dee0f1437d403980b6013c040821b075600cc3d488c9011a023c37183cf051a086c04780c70072137c063805b02ee25442c5852f06ce09845bf84510e6a001c3b7879f1a25023e1158365020e118412d408d80162e72019c7a900660eac02d88c9018e0ff401e821b173a0f8c131408b852e122c0bf403384c2016c3d4808b0196005c0198cf08117016c006878707261bb4042c311173500f625b830f045e174c30f80671a2e00f423282450a020c840f28ca7023e046c06485f102a2055c2ad887108ed020606383ab0126027c040813b1a2d020604088c90f52086c02d86f31a761054131408189a22322027cbef11921ea40638287009e016c4c5404f8436243c027825480ff30d446a405f827e2df202cc11d15d1015e0b88189035a05aa00fc01f12462412028c1ff194a2962027c41509b5011617b80e302fa05d41aa8af08077004c17f8474806314d42e986790fe9009e24f85bf00ae009c0d180690076011422f80590a42017c0188051030e0b6439e843d009e171a02fc059008e015c022803b00be1ec43d7831280bf16bc01387c90a42117c16e843d0b86013e36b86df0d221abc1c08481009e0c1a02cc04700d21f5c01381a300d2011402b805108be127c2df803100760562028c3df07ba020402f8016808b0144251803b00d220fc02882df0606161c21c85c70dae1ad4253816d008a1b8433b86d10cc2144403480470fae31244004051808a00ec0348051107a1ffc0ec843d00d21ffc2e286e10cee068c42b805900fe216a02cc3010a5d0146028803b0e79014602282730625011601d80690346015c02385bf1052014440e87b70fee205429087410a5a16bc56085c1104a1b5c36e8691008a0df456a882680a301a402b84a3104500ee02c80510076009a02cc02700b200ee02b85bf007501fe139872880b3016413980690b4624942e186d70d2e022c07e8d131002217442f8b0d07aa128202cc05900fe021404684a31009023613985af011714844ba40859722009a03fc0271722014602c805700a1016602b8069104601a402c880103b2219a02cc4e700d2057c1398069159e2002023c275008d0146251882a808f148c0b74043808e1484021816d0b160ada023c7e5008605b441887a3027e0142011c965008e008c41787a105da1f8c028c1fb193a19bc02840238fe6076c2d286490d3e264403f888d004620643c881c509ce20da011c1db0b4a175c33b80231939011e4b281db008e218c41087d50b4a3152023c799027e2082018c005011200c4045826702960d9c1478d5f14d500c6044863b000a06f422f83db011200c40868063010a2d740b389a5008e0a1c02c408587b62694018845f021a018c0448b5d02ce011c31d800504ce08cc0a78287014202644418b5b0451016602c83c6808f1844023808d021d00c6044805b000a0224042808f000a085c22f8b6104ce0a2c4098977014200c429c8063012a2ed44cf40a188be2d84044873713f900c6002845f16c2099c1ed89a501120c2404c8c650062025409089c4811f117c5b0821707b6269416c890105e20dc404780f5021d023e02787450ec216941098a2e810b117c5b083db134a022404785ed0cf20284051800f0592021412740a387b62694044805f0611028649089308117008c013870481130d3450d4081802a14b424d81ad010500161ed85bd0436001422080810b2a2f22040cbd50102086c0448005143616f41ed815d08820fb413480cd006e0ba400b40598bd61b02002c089000a016427b400597aa05dc10d808b155e16f405080a3000a033412e853908ba06045018ca706c5028e045821b163102861ed821b011624dc044830907f20204045821b07b624dc044830901e10016045821b155e001422e82290492037c26a400587b60fe404585bd17aa0f6c0ae808918ca016c10d8aaf126e0c245908bd507b6319402c821b045217b412484d5000a26ea045cbd50112016404083db0bba028404580b107f1022e5ea83db0bba00bc143808b048634bc1fc408b97aa0f6c2ee80a10102086c02c80890146004c01780150b2a176c2de84dd09b206dc0ee83f90eca22940458be081470f6c05280a3016316542de807904a20a1c056824304920d82056c4dd0aa613ea052c5dd16e9))) (q (q (ReplayFast.packedGroup 6 0xbc03a816d02f20004016801f004e1ecc006827d0dae1b7432885fd005613b44084027805e01d40b6801f02f200b42d187210ece061400680510dae1db433d83c10e8d007e013802e802f051400b4019802600da000c001005e007c00c807505ee00840ba8ae91785007e017801f004f138c016401f8002011c00f8041004e1f9c026401f808e000401781791922009c02787ef003e1fc2027cc9104ea1fb44ba4047800200bc02384ed003101365f282b4808f168c00686d7008e19940bc823c808f05e43e8401f808e08ea000ccb7005e01d4258802f02f200b410b80090dae168c000801f0782162c069401f800200bc0bc858b02f2085c57380168003000401781790422085c00486d70b461f4462d86648003085c017804300ea05b401685bf07862c8c1e087f50002007c1aa85f4808f14f4166404182f200ba01ac025003100be0098762804f0f0400c402182fa01d2009c02f00260084013859f0d760c8a013c027004200d429080090dae1ad40168041196e004c191816d094a120c496821b16aa17742d082b70b760f82020c45f16aa31e201ac0130e8d0086013802100121b5c35a816d002600d40298746806b32dc415827300121b5c009819710b900861918013805a0f04010802f00d2002436b86b5043600d40208047002611840318aaa808332345974035808201a400486d70d6a00d2020c5bf004200bc016806900820f0400480478dae127c65b878f002e01b40f840418362097c10d811d00c60104568871f1692011c0278bbd184a323a023c53907821fd2020c06308c202545d9899e804300b41e0849f0b7e13cc0178069004205dc65b8061182602aa010c02f00d2086c2dd84930ba6168402b82a3196e174c01785390b7e1fd40168025062e078468e8c2f06360082017c041008e00bc62d849f0b7e168c016802700121b5c36f86e1032e1abc33b87c30fae1994026851104ca1f7c2e987f4809b16fc02680250e2e2d02017c05d00b2316c24f85a3005d01761e0802c80b31b5c004802680a7148417a404f8bba176c2e98c9b1a32042a025c11d01d101261018208808703e4016c00700310096179845d06aa0fea00fc0090dba191c2df8703013a080c0d04019809201d40be802d00b616fc39e8019098e12cc499802509be010c2b6857f1862099c0a580030e86071c0e08199003d010e4918d1a80330064012c025078d0066021804909be16fc06c8018804b0124012804e808700940248075005a05e40258042809f05e40168075009705f40d782288087016c021873d009205e4415843b0b821b742fe86d70d2219442df804f01b2012a027c07502da00b40bc805b0e7a067402787b5103e0834015404f8a5212340bc82db054a0b0c3df40258b7e06f200cc73d004a016c02481790b1601d40b680191922170c36f86af16821e0a026c8070fad012e411882b0f861e4c16d80528093009c3b1404581fe1cf2021c5af0ff100f6246852912a2020a01dc00700b900e616f873c806f010c4324033808a001a017c2b90cc900b602d8007042d00ae0ef82350385009621d87548047115c572887280430f4423e4019992207ec0108c5100321b8402f8788804321343d3843d185100665718ca318a1002e11385250015005e13b80098b8e00243ae400b8a3e21ba004c009000a002c008c721008e1d8a005c00b001b170c2d587668017138c003400983e6171a003c73d16b2098400480070b2e1774046800916b2098400385dd009a031c2fa400796b20984004800b000e074c4858734800f002c02d800d02963474003400d801600245ac800d02da0984300873500220f1c06c84f70ede171c36b86b50e361a6c035819e8023016c23086f509f612c43fa400d805a2d62003c009000e031c0b9400b96b2098400480070436113c2288005155e08ac2278451085200bc5c2805b017e052c1b380bf189a05b402d84ad09ee008c072818b0b46010c2e3802518f63212004cbd90436001c004800b045616ec00b8261048a09240068595015a34ba006c01704c213ec01b85bb04361b0c03e80e7001a11742b588c302fe004461b4017806e16ec34c821b050e1b0c03e830d0076230c00b4011800a113a007c6ef0455003601b802080172f64118400997aa2d6413080090b76056a004cb5904c2056c01b8699043612cc004809b060a225c0258391177900262598b59000e1a6400581710012221c1c18d22801700dc130821b00b60a540bf8be919a6097424b845d09f613742b781a7175204ec68c86f3010900265ac84b30d32086c02d81710012348c49e85dd00322ef45ce86f316d6312c4ad81088013086c02c8261000a113c4074007800e0034007800b058e1a64008800880170b1c3d482c717de086c02d800b16d60c9c6a8400b858e1a640088cf30016086c195848b013600140458a2080232fbc10d805b0ba60a1c033825d16d60cac19483fd0079003e00382c717de086c02d800f0022033405781030c3a16845b5801880231a641638bef00561054547840f0ba60242007c5950b36001c1638bef0436016c007810319ba00ac5b584db0916002c673809b02860984227400f800e00340668595058e00265f7821b00b60022006c007058e025c0088699058e2fbc10d800f001a00ac20a840f01221682015c10300f60342006c00d058e) (ReplayFast.packedGroup 5 0x1c002834d07f5000e00980028047003c0f540198046000a004c0090031000627580008053002403740278012357a012c0091a99008e2e68000803f0024398401d89c2000200dc4e90001005e27280008027173c0004005800a00ec0014009802e0002001c0011942000c00d8766800700042748001003a139402d8c1303d6031c009802900122de4001401d8322000c0f580130039006e00984b70322000c00d81eb003b031c02d88bf0051006e000801b040e262c25b801f0322000c009801c803712dc00f801a804313bc000401f800213bc0a9401b80360d5400084b70322000c00980d500fe00761a28aca80370d1425b81910006004c5698acb06aa000400180d5141611e4147812b14de12ec53840198e62080c3b640138002004c00bc05b06aa0352009c00f1abd002e005801313ba005c56e40138026006c4ef400b95b6276c00c8ad88013274c543819b1561001e00085e1141e000406a845f000a001c57c85e1004213a4005833100f613bc22e83f70166167c47d8073084a0f7c2db804b051e01946af80088017001c1fb83df0b3e2be4025800101aa117c002800708ba00842778373003a007c1fb80b315f22c1c60985e100ca16dc005400787de001a010c001000a075c00085e1141d003e6508000800f0fdc002834d00750016000844314ba022400284e5078d00162218a5d1216001c2da800500e1001e221875b1215001601985bd000a0f6c10d8007199e286c2ee800e803f0eb4237401b866e1cf200cc3390e79005e19d873c80270cd439e4011886e1cf2006c2731159002e14580091712119c03b40099576298c2298abc80031dbc02080110026002400f80010b7e005c33c807502da05ec1ae800b08c200d40a482a1001a1b5c351862b055a042406b845b00361f6c43f80511009002e0048043001609d42df80090cf21fc400480170b7e007c006829301d61f5c38b80a6801716fc0048679003e004c648800b12e9005e00080090b7e00c400980090422007c648800b18b625d2009c009002608440174013996e006401080130f72005a010c5bf001200042e9852b196e1fd200cc0010032052400485d30b7e00846888baf04be17b200cc001003e01d4294848d007a005401f4009803e000400c802f0a521234004832302ea05e401f401980820024011801909da00b2011c02704be2d64013400980ba004c00481790ec50026000802d004a009c00486d70d461b642e985a30056123403a814d0c960d7428380370d420c6c0114037898a1f72015c0130b4622243f286a10f45009e017807502da007c0bc802d004e1e9c3c18789030a014427687aa804f)) (q (ReplayFast.packedGroup 3 0x6c3b34001801e009c00f8001040609cc63886730bfa01543a380010ac2000c27a82730046031c06e800f003200a4003800104e631c433a86af00222d02001c001003a000c28d8762800709cc0248001803e000400b876c800300043b3876d001e009c2988023018e003c06e80330e1a1c9406d865a80031d9c00180130002003c012802b005a00bc002852105ad000e3b6800f004e00040188023018e003c3b1803913b6000c005857f11922ae400a8199031e2a8a002c0050089006600c8bae804b0014012403380322bea018c005060900be002885c805b0014402402b800a21da009c00510fd001e3aa80058006) (ReplayFast.packedGroup 0 0x300021584007801f0e4a00240064001800200843b640038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24666 : (runProg 6 (evenMask 217) (s24666,get4 s24666 0) p24666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h74 h76 h84 h87 h90 h93 h94 h104 h109 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u29 := (R (R (R (R (R Z4825 u12 12) u63 63) u76 76) u93 93) u127 127)
  have u45 := (R (R (R (R (R Z4882 u12 12) u63 63) u76 76) u109 109) u127 127)
  have u48 := (R (R (R (R (R Z4888 u12 12) u63 63) u76 76) u112 112) u127 127)
  have u46 := (R u62 (R u48 (R u45 Z2351 45) 48) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s24666 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5463 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1199 20),(R Z6894 u74 74),(R u20 Z1199 20),(R u20 Z1199 20)⟩,Z2196,Z3339⟩,⟨⟨(R u7 Z335 7),(R (R Z5788 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1554 29),Z7508,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),Z3644⟩,⟨⟨Z680,Z6224,Z680,Z680⟩,Z1757,Z2731,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u20 Z919 20),Z6572,(R u20 Z919 20),(R u20 Z919 20)⟩,(R (R Z1950 u40 40) u46 46),(R u104 Z2924 104),Z4935⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5606,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1276 121),Z6942,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2238,Z3388⟩,⟨⟨Z387,Z5976,Z387,Z387⟩,⟨Z1638,(R Z7596 u28 28),Z1638,Z1638⟩,Z2566,Z3733⟩,⟨⟨(R u7 Z722 7),Z6300,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1799,(R u62 Z2789 62),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z6713 u74 74),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,(R u7 Z1993 7),(R (R u121 Z2964 121) u122 122),Z5045⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5663,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1369,(R Z7078 u74 74),Z1369,Z1369⟩,Z2270,Z3501⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6044,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u1 Z1672 1),Z7705,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2640 116),Z3818⟩,⟨⟨(R Z779 u12 12),Z6392,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u116 Z1847 116),Z2832,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z1088,(R Z6783 u28 28),Z1088,Z1088⟩,(R u104 Z2068 104),(R (R Z3092 u52 52) u64 64),Z5245⟩⟩,⟨⟨⟨Z292,Z5740,Z292,Z292⟩,⟨(R u90 Z1424 90),(R Z7322 u28 28),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u126 Z2394 126),Z3591⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6124 u74 74),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1729,Z7793,Z1729,Z1729⟩,(R u116 Z2694 116),Z3864⟩,⟨⟨(R u65 Z849 65),Z6468,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u45 Z1876 45),Z2878,(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R Z1128 u94 94),Z6853,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u121 Z2123 121),(R u126 Z3202 126),Z5300⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5480 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1222,(R Z6900 u74 74),Z1222,Z1222⟩,Z2220,Z3353⟩,⟨⟨(R u7 Z340 7),(R (R Z5861 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1578 u63 63),Z7536,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u57 Z2518 57),Z3656⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z6244,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,Z1761,Z2766,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z958,Z6592,Z958,Z958⟩,Z1955,(R u57 Z2947 57),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z6988,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,Z2242,Z3415⟩,⟨⟨(R u1 Z398 1),(R Z5992 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1649,Z7627,Z1649,Z1649⟩,(R Z2586 u52 52),Z3759⟩,⟨⟨(R u71 Z736 71),Z6316,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1813 u67 67),(R u126 Z2803 126),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u29 Z1038 29),(R Z6732 u74 74),(R u29 Z1038 29),(R u29 Z1038 29)⟩,(R u104 (R u71 Z2007 71) 104),Z3018,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5679 u63 63) u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1375,(R Z7142 u74 74),Z1375,Z1375⟩,(R (R Z2290 u76 76) u112 112),Z3519⟩,⟨⟨(R Z519 u3 3),Z6060,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u65 Z1692 65),Z7727,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2645 116),Z3825⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z6409 u28 28),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,(R u116 Z1854 116),(R Z2849 u63 63),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z6808 u28 28),Z1105,Z1105⟩,(R (R u104 Z2078 104) u112 112),(R u116 Z3106 116),(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5747,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u29 Z1450 29),(R Z7413 u28 28),(R u29 Z1450 29),(R u29 Z1450 29)⟩,(R u48 (R u45 Z2403 45) 48),Z3611⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z6168 u74 74),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,Z1740,(R u116 Z2700 116),Z3874⟩,⟨⟨(R u65 Z856 65),(R Z6496 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1894 u5 5),(R u116 Z2905 116),(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1139 7),Z6878,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2157 u46 46),(R u126 Z3303 126),Z5304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5507 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1230 u84 84) u87 87),Z6924,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,Z2225,Z3373⟩,⟨⟨(R u71 Z363 71),(R (R Z5871 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z7578 u28 28),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,(R u121 Z2542 121),Z3672⟩,⟨⟨Z705,Z6260,Z705,Z705⟩,Z1771,Z2772,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z6632,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u104 Z1963 104),(R u121 Z2956 121),Z4989⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5642 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1352,(R Z7060 u74 74),Z1352,Z1352⟩,(R u48 Z2247 48),Z3427⟩,⟨⟨(R u65 Z430 65),Z6008,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1653 u94 94),(R Z7688 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u116 Z2599 116),Z3763⟩,⟨⟨(R u71 Z745 71),Z6340,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1817 u67 67),(R u126 Z2812 126),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z6740 u74 74),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u71 Z2016 71),(R u57 Z3033 57),Z5210⟩⟩,⟨⟨⟨Z267,(R (R Z5706 u63 63) u127 127),Z267,Z267⟩,⟨Z1384,Z7245,Z1384,Z1384⟩,(R (R Z2294 u76 76) u112 112),Z3528⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z6076,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u65 Z1700 65),(R Z7750 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2649 116),Z3835⟩,⟨⟨Z811,Z6424,Z811,Z811⟩,Z1859,Z2854,(R (R Z4865 u12 12) u76 76)⟩,⟨⟨Z1114,Z6835,Z1114,Z1114⟩,(R (R u104 Z2082 104) u112 112),(R Z3120 u122 122),Z5264⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5752 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z7452 u28 28),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,(R (R (R Z2450 u109 109) u112 112) u127 127),Z3616⟩,⟨⟨Z655,Z6184,Z655,Z655⟩,Z1746,(R u116 Z2713 116),Z3878⟩,⟨⟨(R u90 Z895 90),Z6512,(R u90 Z895 90),(R u90 Z895 90)⟩,(R (R Z1921 u69 69) u109 109),(R u104 Z2912 104),Z4922⟩,⟨⟨(R u7 Z1146 7),(R Z6886 u74 74),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2173,Z3320,(R (R Z5311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5596,Z35,Z35⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6933,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2233,Z3382⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5960 u74 74),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7590 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u121 Z2550 121),Z3712⟩,⟨⟨(R u7 Z714 7),Z6280,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1789 u3 3),(R u62 Z2781 62),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u20 Z976 20),Z6664,(R u20 Z976 20),(R u20 Z976 20)⟩,Z1975,(R u121 Z2960 121),Z5010⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z5651 u63 63) u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1360,(R Z7069 u74 74),Z1360,Z1360⟩,(R u48 Z2254 48),Z3469⟩,⟨⟨(R Z462 u12 12),(R Z6029 u74 74),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1658 u94 94),Z7697,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2630,Z3780⟩,⟨⟨(R u71 Z751 71),Z6360,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1827,(R u126 Z2818 126),(R (R Z4845 u12 12) u76 76)⟩,⟨⟨Z1076,Z6748,Z1076,Z1076⟩,(R u71 Z2022 71),(R u121 Z3058 121),Z5241⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5713,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1391,(R Z7297 u28 28),Z1391,Z1391⟩,(R (R (R u45 Z2318 45) u46 46) u61 61),Z3572⟩,⟨⟨(R u45 Z606 45),(R Z6104 u74 74),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1712,Z7769,Z1712,Z1712⟩,Z2658,Z3860⟩,⟨⟨(R u65 Z840 65),Z6452,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u116 (R u104 Z1863 104) 116),(R Z2874 u87 87),(R (R Z4873 u12 12) u76 76)⟩,⟨⟨(R Z1123 u94 94),(R Z6847 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u57 (R u45 Z2095 45) 57),(R u126 Z3195 126),Z5273⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5779,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1515 62),Z7470,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u48 Z2461 48),Z3620⟩,⟨⟨Z666,Z6200,Z666,Z666⟩,Z1753,(R u116 (R Z2717 u84 84) 116),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u90 Z908 90),(R Z6544 u28 28),(R u90 Z908 90),(R u90 Z908 90)⟩,Z1931,(R u104 Z2920 104),Z4931⟩,⟨⟨(R u20 Z1187 20),(R Z6890 u74 74),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R (R Z2187 u74 74) u122 122),Z3326,(R (R Z5442 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5468,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z1200 20),(R Z6895 u74 74),(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2198,Z3341⟩,⟨⟨(R u7 Z336 7),(R (R Z5815 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u29 Z1555 29),(R Z7512 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2507,Z3645⟩,⟨⟨Z682,Z6232,Z682,Z682⟩,Z1758,Z2735,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R u20 Z922 20),Z6576,(R u20 Z922 20),(R u20 Z922 20)⟩,(R u104 Z1951 104),(R u57 Z2939 57),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5607 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1277 121),Z6955,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2239,Z3390⟩,⟨⟨(R u1 Z389 1),Z5980,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1639,Z7597,Z1639,Z1639⟩,(R Z2581 u52 52),Z3735⟩,⟨⟨(R u7 Z723 7),Z6304,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1803,(R u62 Z2790 62),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨Z1023,Z6715,Z1023,Z1023⟩,(R u7 Z1995 7),(R u62 (R u57 Z2966 57) 62),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5670,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1372,(R (R Z7097 u28 28) u74 74),Z1372,Z1372⟩,Z2271,Z3503⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z6048,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u1 Z1674 1),Z7708,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u116 Z2642 116),Z3821⟩,⟨⟨Z787,Z6400,Z787,Z787⟩,(R u104 Z1849 104),Z2837,(R (R Z4855 u12 12) u76 76)⟩,⟨⟨Z1098,Z6789,Z1098,Z1098⟩,(R u104 Z2069 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z5741,Z293,Z293⟩,⟨Z1427,Z7344,Z1427,Z1427⟩,(R (R Z2396 u109 109) u112 112),Z3606⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z6136 u74 74),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,Z1734,(R u116 Z2695 116),Z3866⟩,⟨⟨(R u65 Z851 65),Z6472,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1877,(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1132 7),Z6855,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2125 121),(R u126 Z3207 126),Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5498 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1223,Z6918,Z1223,Z1223⟩,Z2222,Z3355⟩,⟨⟨(R u7 Z342 7),Z5863,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z7538,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R u121 Z2535 121),Z3663⟩,⟨⟨(R Z702 u94 94),Z6248,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1762,Z2767,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z6600,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,Z1957,(R (R u57 Z2948 57) u61 61),Z4980⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5616 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z7054 u74 74),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,(R u48 Z2243 48),Z3422⟩,⟨⟨(R u65 Z424 65),Z5996,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1650,Z7639,Z1650,Z1650⟩,(R u116 Z2589 116),Z3760⟩,⟨⟨(R u71 Z739 71),Z6320,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1814 u67 67),(R u126 Z2806 126),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R Z1046 u5 5),(R Z6733 u74 74),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u104 (R u71 Z2010 71) 104),(R u57 Z3020 57),(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5694,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1376,(R Z7217 u28 28),Z1376,Z1376⟩,(R (R Z2291 u76 76) u112 112),Z3522⟩,⟨⟨Z531,(R Z6064 u28 28),Z531,Z531⟩,⟨(R u65 Z1694 65),(R Z7734 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2646 116),Z3829⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z6412 u28 28),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,(R u104 Z1855 104),(R Z2850 u63 63),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z1106,Z6814,Z1106,Z1106⟩,(R u104 Z2079 104),(R u116 Z3114 116),Z5258⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5748,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u29 Z1461 29),(R Z7444 u28 28),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u48 (R u45 Z2405 45) 48),Z3613⟩,⟨⟨Z652,Z6172,Z652,Z652⟩,Z1741,(R u116 Z2703 116),Z3875⟩,⟨⟨Z859,Z6500,Z859,Z859⟩,Z1898,(R u116 Z2909 116),(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R u7 Z1141 7),Z6880,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2162 u46 46),(R u126 Z3305 126),(R (R Z5306 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5508 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z6925,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,Z2226,Z3375⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5902,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1606,Z7584,Z1606,Z1606⟩,(R u121 Z2544 121),Z3674⟩,⟨⟨(R u7 Z707 7),Z6264,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1773,(R u62 Z2774 62),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6644,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u104 Z1965 104),(R u121 Z2957 121),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5646 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1353,(R Z7061 u74 74),Z1353,Z1353⟩,(R u48 Z2248 48),Z3428⟩,⟨⟨(R u65 Z431 65),Z6016,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1654 u94 94),(R Z7689 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u116 Z2602 116),Z3775⟩,⟨⟨(R u71 Z746 71),Z6348,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1818,(R u126 Z2813 126),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z6741 u74 74),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,(R u71 Z2018 71),(R u121 Z3046 121),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5707 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1388,(R Z7253 u28 28),Z1388,Z1388⟩,(R u45 Z2310 45),Z3531⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z6080,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u65 Z1701 65),(R Z7751 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2652,Z3854⟩,⟨⟨(R u1 Z814 1),Z6428,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u116 Z1860 116),Z2857,(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z1115,(R Z6839 u28 28),Z1115,Z1115⟩,Z2083,(R u126 (R u121 Z3155 121) 126),Z5265⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5758,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z7457,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R (R (R Z2451 u109 109) u112 112) u127 127),Z3617⟩,⟨⟨Z657,Z6188,Z657,Z657⟩,Z1749,(R u116 (R Z2714 u84 84) 116),Z3879⟩,⟨⟨Z897,Z6524,Z897,Z897⟩,(R (R Z1922 u69 69) u109 109),(R u104 Z2914 104),Z4924⟩,⟨⟨(R u7 Z1148 7),(R Z6887 u74 74),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2183 u122 122),Z3321,(R (R Z5312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5597 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6936 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2234,Z3384⟩,⟨⟨(R u71 Z368 71),Z5964,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z7591 u28 28),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u121 Z2551 121),Z3713⟩,⟨⟨(R u7 Z716 7),Z6284,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1790 u3 3),(R u62 Z2783 62),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u20 Z982 20),Z6672,(R u20 Z982 20),(R u20 Z982 20)⟩,Z1977,(R u121 Z2961 121),(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5652 u63 63) u127 127),Z141,Z141⟩,⟨(R Z1363 u28 28),(R (R Z7072 u28 28) u74 74),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2256,Z3470⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z6032 u74 74),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1659,Z7699,Z1659,Z1659⟩,Z2632,Z3782⟩,⟨⟨Z754,(R Z6364 u28 28),Z754,Z754⟩,Z1833,Z2825,(R (R Z4847 u12 12) u76 76)⟩,⟨⟨Z1077,Z6749,Z1077,Z1077⟩,(R u71 Z2023 71),(R u121 Z3059 121),Z5242⟩⟩,⟨⟨⟨Z287,Z5714,Z287,Z287⟩,⟨Z1392,Z7299,Z1392,Z1392⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3574⟩,⟨⟨(R u45 (R u29 Z609 29) 45),(R Z6108 u74 74),(R u45 (R u29 Z609 29) 45),(R u45 (R u29 Z609 29) 45)⟩,⟨Z1723,Z7772,Z1723,Z1723⟩,Z2659,Z3861⟩,⟨⟨(R u65 Z843 65),(R Z6456 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u116 Z1864 116),(R (R Z2875 u87 87) u127 127),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨(R Z1124 u94 94),Z6848,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 Z2112 121),(R u126 Z3197 126),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5782 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1516 62),Z7483,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),Z3633⟩,⟨⟨Z669,Z6204,Z669,Z669⟩,Z1754,(R u116 (R Z2718 u84 84) 116),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z909,(R Z6548 u28 28),Z909,Z909⟩,Z1943,(R u116 (R u104 Z2921 104) 116),Z4932⟩,⟨⟨(R u20 Z1193 20),(R (R Z6891 u28 28) u74 74),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R (R Z2188 u74 74) u122 122),Z3333,Z5445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5472 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z1201 20),(R Z6897 u74 74),(R u20 Z1201 20),(R u20 Z1201 20)⟩,Z2207,Z3351⟩,⟨⟨(R u7 Z337 7),Z5857,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u29 Z1556 29),Z7518,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u57 Z2509 57),Z3647⟩,⟨⟨Z693,Z6236,Z693,Z693⟩,Z1759,Z2758,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u20 Z926 20),Z6580,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u104 Z1952 104),(R u57 Z2940 57),Z4961⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5612,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1316 90),(R Z6961 u28 28),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2240,Z3412⟩,⟨⟨(R u1 Z392 1),Z5984,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1640,Z7608,Z1640,Z1640⟩,(R Z2582 u52 52),Z3756⟩,⟨⟨(R u7 Z725 7),Z6308,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1805,(R u62 Z2792 62),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1030,Z6716,Z1030,Z1030⟩,(R u7 Z1996 7),(R u62 (R u57 Z2970 57) 62),Z5047⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5671 u63 63) u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1373,(R Z7120 u74 74),Z1373,Z1373⟩,Z2276,Z3505⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z6052,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u1 Z1675 1),Z7714,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u116 Z2643 116),Z3823⟩,⟨⟨Z798,Z6404,Z798,Z798⟩,(R u116 (R u104 Z1850 104) 116),Z2838,(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z1102,(R Z6796 u28 28),Z1102,Z1102⟩,(R u104 Z2072 104),(R (R Z3094 u28 28) u64 64),Z5252⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5742 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u90 Z1433 90),(R Z7358 u28 28),(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2401,Z3609⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z6148 u74 74),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,Z1736,(R u116 Z2697 116),Z3868⟩,⟨⟨(R u65 Z853 65),Z6484,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u45 Z1879 45),(R (R Z2900 u52 52) u64 64),(R (R Z4896 u12 12) u76 76)⟩,⟨⟨(R u7 Z1135 7),Z6859,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2136,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5302 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5502 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1228,Z6919,Z1228,Z1228⟩,Z2223,Z3359⟩,⟨⟨(R u71 Z361 71),(R (R Z5868 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z7568 u28 28),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,(R u121 Z2538 121),Z3665⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z6252,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z1764,Z2769,(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6620,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u104 Z1961 104),(R u121 Z2954 121),Z4986⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5624 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z7055 u74 74),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,Z2244,Z3424⟩,⟨⟨(R u65 Z427 65),Z6000,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1651,(R Z7648 u28 28),Z1651,Z1651⟩,(R u116 Z2590 116),Z3761⟩,⟨⟨(R u71 Z740 71),Z6324,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1815 u67 67),(R u126 Z2807 126),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z1056,(R Z6735 u74 74),Z1056,Z1056⟩,(R u104 (R u71 Z2012 71) 104),(R u57 Z3021 57),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5701 u63 63) u127 127),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1378,Z7232,Z1378,Z1378⟩,(R Z2292 u76 76),Z3524⟩,⟨⟨Z535,Z6068,Z535,Z535⟩,⟨(R u65 Z1695 65),(R Z7737 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2647 116),Z3830⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z6416,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R u116 (R u104 Z1856 104) 116),(R Z2851 u63 63),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z1108,Z6825,Z1108,Z1108⟩,(R (R u104 Z2080 104) u112 112),(R u116 Z3115 116),Z5262⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5749 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z7445 u28 28),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,(R (R (R Z2448 u109 109) u112 112) u127 127),Z3614⟩,⟨⟨Z653,Z6176,Z653,Z653⟩,Z1743,(R u116 Z2704 116),Z3876⟩,⟨⟨Z864,Z6504,Z864,Z864⟩,Z1903,(R u116 (R u104 Z2910 104) 116),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z6884 u74 74),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2164,(R (R Z3315 u112 112) u127 127),Z5307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5588,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1233 u84 84) u87 87),Z6928,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,Z2230,Z3376⟩,⟨⟨(R u71 Z365 71),Z5910,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1609,(R Z7588 u28 28),Z1609,Z1609⟩,(R u121 Z2547 121),Z3675⟩,⟨⟨(R u7 Z710 7),Z6268,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1787 u3 3),(R u62 Z2777 62),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R u20 Z971 20),Z6652,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u104 Z1966 104),(R u121 Z2958 121),(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5649 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,(R Z7064 u74 74),Z1358,Z1358⟩,Z2250,Z3430⟩,⟨⟨(R Z436 u74 74),Z6020,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1655 u94 94),(R Z7690 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R Z2611 u122 122),Z3776⟩,⟨⟨(R u71 Z748 71),Z6352,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1820,(R u126 Z2815 126),(R (R Z4840 u12 12) u76 76)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z6744 u74 74),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,(R u71 Z2019 71),(R u121 Z3047 121),Z5236⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5708,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1389,Z7293,Z1389,Z1389⟩,(R u45 Z2313 45),Z3545⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z6092,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u65 Z1703 65),(R Z7765 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655,Z3858⟩,⟨⟨(R u1 Z819 1),Z6440,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u116 (R u104 Z1861 104) 116),Z2863,(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1118,(R Z6841 u28 28),Z1118,Z1118⟩,(R u57 Z2086 57),(R u62 Z3192 62),Z5266⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5759,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z7458,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R (R Z2452 u112 112) u127 127),Z3618⟩,⟨⟨Z660,Z6192,Z660,Z660⟩,Z1750,(R u116 (R Z2715 u84 84) 116),Z3881⟩,⟨⟨(R u90 Z899 90),Z6532,(R u90 Z899 90),(R u90 Z899 90)⟩,(R (R Z1923 u69 69) u109 109),(R u116 (R u104 Z2916 104) 116),Z4926⟩,⟨⟨(R u7 Z1149 7),(R Z6888 u74 74),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2185 u74 74) u122 122),Z3322,Z5431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5598,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6938,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2236,Z3385⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5968,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z7593 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2556,Z3725⟩,⟨⟨(R u7 Z719 7),Z6292,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1791 u3 3),(R u62 Z2786 62),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6700,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,(R u7 Z1990 7),(R u121 Z2962 121),(R (R Z5028 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5653,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z1365 u28 28),(R Z7074 u74 74),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u48 Z2259 48),Z3471⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z6036,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u1 Z1663 1),Z7702,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2635 u52 52),Z3784⟩,⟨⟨Z758,Z6368,Z758,Z758⟩,(R (R Z1839 u40 40) u52 52),Z2826,(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1079,Z6760,Z1079,Z1079⟩,(R u104 Z2057 104),(R u121 Z3060 121),Z5243⟩⟩,⟨⟨⟨Z288,(R (R Z5716 u63 63) u127 127),Z288,Z288⟩,⟨Z1393,Z7300,Z1393,Z1393⟩,(R u126 Z2391 126),Z3579⟩,⟨⟨(R u45 (R u29 Z615 29) 45),(R Z6112 u74 74),(R u45 (R u29 Z615 29) 45),(R u45 (R u29 Z615 29) 45)⟩,⟨Z1724,Z7778,Z1724,Z1724⟩,Z2665,Z3862⟩,⟨⟨(R u65 Z845 65),Z6460,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1871,(R (R Z2876 u87 87) u127 127),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1126 u94 94),Z6849,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 Z2117 121),(R u126 Z3198 126),(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z5785 u63 63) u127 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u62 Z1520 62),(R Z7491 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R u48 (R Z2477 u46 46) 48) u64 64),Z3635⟩,⟨⟨(R Z675 u46 46),Z6208,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1755,Z2719,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u90 Z910 90),(R Z6560 u28 28),(R u90 Z910 90),(R u90 Z910 90)⟩,(R (R Z1945 u40 40) u46 46),(R u116 Z2922 116),Z4933⟩,⟨⟨(R u20 Z1194 20),(R Z6892 u74 74),(R u20 Z1194 20),(R u20 Z1194 20)⟩,Z2189,Z3335,(R (R Z5453 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5476,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1206,(R Z6898 u74 74),Z1206,Z1206⟩,Z2217,Z3352⟩,⟨⟨(R u7 Z339 7),Z5858,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1558,(R Z7522 u28 28),Z1558,Z1558⟩,(R u57 Z2512 57),Z3651⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z6240,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,Z1760,Z2761,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z943 u3 3),Z6588,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u104 Z1954 104),(R u57 Z2945 57),Z4962⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6978,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2241,Z3413⟩,⟨⟨(R u1 Z396 1),Z5988,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1642,Z7614,Z1642,Z1642⟩,(R Z2584 u52 52),Z3758⟩,⟨⟨(R u71 Z733 71),(R Z6312 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1808,(R u126 Z2800 126),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u29 Z1032 29),Z6727,(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R u7 Z1997 7),(R u62 (R u57 Z2971 57) 62),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5678,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1374,(R Z7141 u74 74),Z1374,Z1374⟩,(R Z2289 u112 112),Z3512⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z6056,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u65 Z1689 65),Z7715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2644 116),Z3824⟩,⟨⟨(R Z805 u76 76),Z6408,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u104 Z1851 104),Z2848,(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1103,Z6802,Z1103,Z1103⟩,(R (R u104 Z2077 104) u112 112),(R (R (R Z3097 u28 28) u52 52) u64 64),Z5254⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5746 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7367,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u48 (R u45 Z2402 45) 48),Z3610⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z6160 u74 74),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,Z1739,(R u116 Z2698 116),Z3873⟩,⟨⟨(R u65 Z854 65),Z6492,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u45 Z1885 45),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1137 7),Z6870,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2151,(R u126 Z3301 126),Z5303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5505 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z6922 u28 28),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2224,Z3372⟩,⟨⟨(R u71 Z362 71),(R (R Z5870 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1604 u87 87) u127 127),Z7572,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u121 Z2541 121),Z3671⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z6256 u28 28),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,Z1765,Z2770,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6628,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u104 Z1962 104),(R u121 Z2955 121),Z4987⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1341,(R (R Z7058 u28 28) u74 74),Z1341,Z1341⟩,Z2245,Z3425⟩,⟨⟨(R u65 Z428 65),Z6004,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1652,Z7654,Z1652,Z1652⟩,Z2596,Z3762⟩,⟨⟨(R u71 Z742 71),Z6328,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1816 u67 67),(R u126 Z2809 126),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z6737 u74 74),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,(R u104 (R u71 Z2013 71) 104),(R u57 Z3022 57),Z5209⟩⟩,⟨⟨⟨Z247,(R (R Z5704 u63 63) u127 127),Z247,Z247⟩,⟨Z1381,Z7241,Z1381,Z1381⟩,(R (R Z2293 u76 76) u112 112),Z3525⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6072,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1698 65),(R Z7740 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2648 116),Z3833⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6420,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u104 Z1857 104),Z2852,(R (R Z4864 u12 12) u76 76)⟩,⟨⟨Z1109,(R Z6829 u28 28),Z1109,Z1109⟩,(R (R u104 Z2081 104) u112 112),(R u116 Z3117 116),Z5263⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5751 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z7446 u28 28),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,(R (R Z2449 u109 109) u112 112),Z3615⟩,⟨⟨Z654,Z6180,Z654,Z654⟩,Z1744,(R u116 Z2709 116),Z3877⟩,⟨⟨(R u20 Z877 20),Z6508,(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R Z1919 u69 69) u109 109),(R u116 Z2911 116),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1145 7),(R Z6885 u74 74),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2167,Z3319,(R (R Z5309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5593,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1235,Z6932,Z1235,Z1235⟩,Z2232,Z3378⟩,⟨⟨(R u71 Z366 71),Z5956,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1614,(R Z7589 u28 28),Z1614,Z1614⟩,(R u121 Z2548 121),Z3708⟩,⟨⟨(R u7 Z713 7),Z6272,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1788 u3 3),(R u62 Z2780 62),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u20 Z973 20),Z6660,(R u20 Z973 20),(R u20 Z973 20)⟩,Z1968,(R u121 Z2959 121),Z5007⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5650,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1359,(R Z7068 u74 74),Z1359,Z1359⟩,(R u48 Z2253 48),Z3452⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6028,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1656 u94 94),(R Z7693 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2613,Z3778⟩,⟨⟨(R u71 Z749 71),Z6356,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1822,(R u126 Z2816 126),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z6747 u74 74),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,(R u71 Z2021 71),(R u121 Z3048 121),Z5237⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5712,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1390,Z7294,Z1390,Z1390⟩,(R (R (R u45 Z2316 45) u46 46) u61 61),Z3550⟩,⟨⟨Z599,Z6100,Z599,Z599⟩,⟨Z1706,(R Z7767 u28 28),Z1706,Z1706⟩,Z2657,Z3859⟩,⟨⟨(R u1 Z823 1),Z6448,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u104 Z1862 104),(R (R Z2873 u87 87) u127 127),(R (R Z4870 u12 12) u76 76)⟩,⟨⟨Z1121,(R Z6844 u28 28),Z1121,Z1121⟩,(R u57 (R u45 Z2089 45) 57),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5778 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7464,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R (R Z2453 u109 109) u127 127),Z3619⟩,⟨⟨Z663,(R Z6196 u28 28),Z663,Z663⟩,Z1752,(R u116 (R Z2716 u84 84) 116),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u90 Z907 90),(R Z6536 u28 28),(R u90 Z907 90),(R u90 Z907 90)⟩,Z1924,(R u116 Z2917 116),Z4927⟩,⟨⟨Z1182,(R Z6889 u74 74),Z1182,Z1182⟩,(R (R Z2186 u74 74) u122 122),Z3323,Z5433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5605,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6939,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2237,Z3386⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5972,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1637,(R Z7594 u28 28),Z1637,Z1637⟩,Z2560,Z3729⟩,⟨⟨(R u7 Z720 7),Z6296,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1793,(R u62 Z2787 62),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z6708,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,(R u7 Z1992 7),(R u121 Z2963 121),Z5043⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5662 u63 63) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1368,(R Z7075 u74 74),Z1368,Z1368⟩,(R Z2266 u12 12),Z3472⟩,⟨⟨Z493,Z6040,Z493,Z493⟩,⟨(R u1 Z1666 1),Z7704,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2637 u52 52),Z3789⟩,⟨⟨(R u48 Z774 48),Z6380,(R u48 Z774 48),(R u48 Z774 48)⟩,(R u104 Z1845 104),Z2828,(R (R Z4849 u12 12) u76 76)⟩,⟨⟨Z1082,Z6764,Z1082,Z1082⟩,(R u104 Z2059 104),Z3071,Z5244⟩⟩,⟨⟨⟨Z290,(R (R Z5724 u63 63) u127 127),Z290,Z290⟩,⟨(R u90 Z1421 90),Z7303,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u126 Z2393 126),Z3589⟩,⟨⟨(R u45 (R u29 Z618 29) 45),(R Z6120 u74 74),(R u45 (R u29 Z618 29) 45),(R u45 (R u29 Z618 29) 45)⟩,⟨Z1726,Z7791,Z1726,Z1726⟩,(R u116 Z2693 116),Z3863⟩,⟨⟨(R u65 Z847 65),Z6464,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u45 Z1873 45),(R (R Z2877 u87 87) u127 127),(R (R Z4890 u12 12) u76 76)⟩,⟨⟨(R Z1127 u94 94),Z6852,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 Z2119 121),(R u126 Z3201 126),Z5299⟩⟩,⟨⟨⟨Z334,(R (R Z5787 u63 63) u127 127),Z334,Z334⟩,⟨Z1553,Z7497,Z1553,Z1553⟩,(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),Z3642⟩,⟨⟨(R Z676 u46 46),Z6212,(R Z676 u46 46),(R Z676 u46 46)⟩,Z1756,Z2722,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z6568 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z1948 u40 40) u46 46),(R u116 (R u104 Z2923 104) 116),Z4934⟩,⟨⟨(R u20 Z1195 20),(R Z6893 u74 74),(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2194,Z3337,Z5454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24666 ok24666)
