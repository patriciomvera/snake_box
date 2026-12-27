import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37583 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 8191237156723686408214) (lf 90117)) (node (lf 26940786647049) (lf 475176) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979607107) (lf 9150666030031676768320) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1130522265537675312) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 1105978) (lf 1071957877524906022) (lf 1138699)) (node (lf 62126769446957) (lf 900814490588217388) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 8855401042256591503444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 8781316786604770230280) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 16107233392) (lf 1071984267414585406) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 8855355989767643299894) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9150593986187843240136) (lf 1130484879457419272) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326221) (lf 7969885227341442498568) (lf 3326221) (lf 3326221))) (node (node (lf 86321998758028) (lf 109961632497736) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840344261) (lf 123151745499194) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757741859012) (lf 1130496975293464602) (lf 129757741859012) (lf 129757741859012)) (node (lf 3227973) (lf 999880487445200916) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204357) (lf 116558702633044) (lf 91262015537184) (lf 1204357)) (node (lf 26941055131685) (lf 1008922871206674472) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738507) (lf 116561655005256) (lf 14832738507) (lf 14832738507)) (node (lf 1974385) (lf 1130522266477199422) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 918844284206678088) (lf 7969876238833885413418) (lf 112711552966797)) (node (lf 1080969475564880044) (lf 8265105209906579554348) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232775720983) (lf 14227947604) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007723) (lf 747672307484590088) (lf 1007723) (lf 1007723))) (node (node (lf 1745045) (lf 864785696924631084) (lf 1044957173836922968) (lf 1745045)) (node (lf 105565935485086) (lf 8486511180285328752694) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321749) (lf 1130534357481406472) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 6272586616372495335436) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 1008922875233304660) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 16643981370) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394310) (lf 138001460477984) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391821) (lf 972878684514615316) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 125353386082344) (lf 127556100014112) (lf 2483101701)) (node (lf 129754184655018) (lf 7084369473998944649260) (lf 129754184655018) (lf 129754184655018)) (node (lf 7449731143) (lf 136352864600136) (lf 7449731143) (lf 7449731143)) (node (lf 16175145137) (lf 1130525565817438282) (lf 16175145137) (lf 16175145137))) (node (node (lf 81605370723245044590002182) (lf 1026937272333533268) (lf 1044953872617635888) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 9150666019036560490540) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076770979996205891734) (lf 126450951569498) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249018097) (lf 127552475922440) (lf 17249018097) (lf 17249018097))) (node (node (lf 10134659209) (lf 963870386285101110) (lf 10134659209) (lf 10134659209)) (node (lf 140750441922744) (lf 105560230330426) (lf 140750441922744) (lf 140750441922744)) (node (lf 12913148743045081579550) (lf 909804098797781004) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260711) (lf 7453232280287582666764) (lf 3260711) (lf 3260711))) (node (node (lf 6644080675) (lf 1278042) (lf 6644080675) (lf 6644080675)) (node (lf 1035945575395639430) (lf 8855355995265201438784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579048063176) (lf 138003608223780) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3318163) (lf 1044953870738587668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 100064886734902) (lf 15570763812) (lf 188423)) (node (lf 11879702695) (lf 1116987273641410604) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1008918473831350348) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 828739306377019400) (lf 2056371) (lf 2056371))) (node (node (lf 3288473609) (lf 136348502523994) (lf 999907981276201030) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 8265006136212335362102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 136354743648356) (lf 123709622509781) (lf 123709622509781)) (node (lf 3318163) (lf 1044931879700398088) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 131951865233466) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1035940071326974010) (lf 15235375299) (lf 15235375299)) (node (lf 15101305049) (lf 137998775877654) (lf 15101305049) (lf 15101305049)) (node (lf 3359031) (lf 1044942875085275148) (lf 3359031) (lf 3359031))) (node (node (lf 56628540153895) (lf 954857684640038952) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502125705) (lf 1008911876090445888) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 1130500274902138922) (lf 1941613) (lf 1941613)) (node (lf 3457393) (lf 1044926383081701398) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155655) (lf 3506557) (lf 8191246163922941165590) (lf 155655)) (node (lf 58827831877675) (lf 1008911876090232872) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 7896125307828606435400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929839) (lf 138001461477438) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 614411) (lf 900825483422728203) (lf 1044942876830105638) (lf 614411)) (node (lf 62125695639569) (lf 8265060173910305767468) (lf 62125695639569) (lf 62125695639569)) (node (lf 117112149942421) (lf 14227816532) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583256) (lf 6124994647185017716744) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220629) (lf 16644137080) (lf 8781541999571487998020) (lf 1220629)) (node (lf 1564735) (lf 8265096208204882935862) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 137997836386312) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 1044946173351772168) (lf 3260687) (lf 3260687))) (node (node (lf 120956816359564) (lf 1117002669220626504) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289221) (lf 737338) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780391) (lf 1130511268944838682) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227975) (lf 7305658332095684329492) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204359) (lf 126454307283046) (lf 882796790993436704) (lf 1204359)) (node (lf 24741897609229) (lf 1008923970718318632) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738501) (lf 9150548940839411433544) (lf 14832738501) (lf 14832738501)) (node (lf 202317723713584) (lf 1130512371275055172) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7527046286980976582794) (lf 963880280480464968) (lf 972878686393663536) (lf 7527046286980976582794)) (node (lf 1080969475564863632) (lf 11543461932) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232641372183) (lf 14362034262) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007709) (lf 891787497707929608) (lf 1007709) (lf 1007709))) (node (node (lf 1237015) (lf 963864888726962220) (lf 1237015) (lf 1237015)) (node (lf 35738356260913) (lf 125356540198966) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305037) (lf 137998104821772) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 76968230125580) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 14228357204) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 138003205521440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 7305793440084505690132) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630618117) (lf 1105960) (lf 127556502716448) (lf 4630618117)) (node (lf 1433647) (lf 8855256905078282829868) (lf 1433647) (lf 1433647)) (node (lf 13758963857) (lf 8486457149184428113996) (lf 13758963857) (lf 13758963857)) (node (lf 974931) (lf 138004280311896) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 14227767307) (lf 972881985465417790) (lf 1433745)) (node (lf 65425170161703) (lf 918834384642457654) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348821) (lf 16107044954) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248952513) (lf 7305658325498614562824) (lf 17248952513) (lf 17248952513))) (node (node (lf 14563860617) (lf 1035927980323160118) (lf 14563860617) (lf 14563860617)) (node (lf 4765294659) (lf 918844280247222330) (lf 4765294659) (lf 4765294659)) (node (lf 15034212510) (lf 1130534357749841932) (lf 15034212510) (lf 15034212510)) (node (lf 3195179) (lf 8191120057635816423436) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 1080987066341130336) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 8265096213702441074752) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664621449416) (lf 1130500274633703462) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490145) (lf 7231817313704694988822) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1237127) (lf 12214919222) (lf 828755801064947750) (lf 1237127)) (node (lf 12819226795) (lf 7822284272944942678060) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 1026932872340865100) (lf 5839151123) (lf 5839151123)) (node (lf 1126035161941164210) (lf 7969624018563054534664) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1187981) (lf 1117015861950873696) (lf 127556906319946) (lf 1187981)) (node (lf 16711622839) (lf 7822320307239519846454) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 16643981418) (lf 136904298930391) (lf 136904298930391)) (node (lf 3547567) (lf 972878683709308936) (lf 3547567) (lf 3547567))) (node (node (lf 10404368998033136959498) (lf 954868684588482624) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530505150531) (lf 963886874261880890) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181492323) (lf 1130500273559961622) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 7969903243938975268876) (lf 3522875) (lf 3522875))) (node (node (lf 88859811084653856798556166) (lf 11543085096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 8412724209487914467392) (lf 13490495625) (lf 13490495625)) (node (lf 7315742765) (lf 1130512369530224682) (lf 7315742765) (lf 7315742765)) (node (lf 3473779) (lf 7969786155846221561878) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286731) (lf 10470088715) (lf 1071984264730230806) (lf 286731)) (node (lf 90068884478223274941366282) (lf 954873077803057192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 918844282260521032) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 138002266783818) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1663115) (lf 954868679756480523) (lf 1044943976341749798) (lf 1663115)) (node (lf 91882494649641645491159056) (lf 8855355984270085161004) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510330671253) (lf 8855446078252865290324) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956054201) (lf 7453160220494521352200) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1220755) (lf 105563585773608) (lf 1044957172494745668) (lf 1220755)) (node (lf 34638576148527) (lf 9150539923744552026166) (lf 34638576148527) (lf 34638576148527)) (node (lf 50033349713947) (lf 138001058430984) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195157) (lf 1071984263790706696) (lf 3195157) (lf 3195157))) (node (node (lf 4228128799) (lf 112160655753292) (lf 4228128799) (lf 4228128799)) (node (lf 7822338331541218279556) (lf 15033172026) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608643271) (lf 1130525562596212762) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457353) (lf 7231889370199221420052) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597579) (lf 1278091) (lf 891809487940616224) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 15033172008) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906480269) (lf 13422510152) (lf 15906480269) (lf 15906480269)) (node (lf 17248952559) (lf 138004280148036) (lf 17248952559) (lf 17248952559))) (node (node (lf 385041) (lf 13422878792) (lf 7453367408067613327408) (lf 385041)) (node (lf 1499315) (lf 123156845821996) (lf 1499315) (lf 1499315)) (node (lf 122610110881991) (lf 8855446079352376918102) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020074998952721350716) (lf 127552475889672) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10256777044238822162438) (lf 94568469839916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702576) (lf 136351656640566) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 765688910721662988) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 909804095509102604) (lf 3244321) (lf 3244321))) (node (node (lf 1297071879269629968) (lf 1035945572509204566) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 118210990497987) (lf 109964048269376) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608659657) (lf 137999849668644) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359063) (lf 8781532965983954173972) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 900814488306286603) (lf 101166210138148) (lf 10000343173)) (node (lf 7449485359) (lf 918828887084318764) (lf 7449485359) (lf 7449485359)) (node (lf 16175079625) (lf 8265105227498765598796) (lf 16175079625) (lf 16175079625)) (node (lf 679987) (lf 138004683096174) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 1035945568885194763) (lf 891820490707484740) (lf 1433735)) (node (lf 11437512784544503578646) (lf 1026920777309962294) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 1080987063388291168) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 6494019600652427411464) (lf 3187075) (lf 3187075))) (node (node (lf 14564139157) (lf 109961632350266) (lf 14564139157) (lf 14564139157)) (node (lf 5570617411) (lf 1026930672914726970) (lf 5570617411) (lf 5570617411)) (node (lf 53332690051105) (lf 1130494775867523092) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326251) (lf 8191147079233580695564) (lf 3326251) (lf 3326251))) (node (node (lf 15235113123) (lf 15302099044) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061188648968) (lf 8855392024062220468288) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 59930564976683) (lf 1130507971215212582) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424613) (lf 972859988789952534) (lf 3424613) (lf 3424613)))) (node (node (node (lf 40134925950981) (lf 9328869434) (lf 1044931881713664038) (lf 40134925950981)) (node (lf 16040583343) (lf 8412580083304722071596) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1080976068272013388) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 666607513789169672) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1080989263955099748) (lf 127558248497246) (lf 1204243)) (node (lf 16711688377) (lf 8412616117599299239990) (lf 16711688377) (lf 16711688377)) (node (lf 16711885015) (lf 137999045009434) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 7305766411889671651336) (lf 3260681) (lf 3260681))) (node (node (lf 711654513434574986) (lf 1026926278626541632) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042086981) (lf 116555346772026) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 1130512368188047382) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 1044957168736649228) (lf 3350935) (lf 3350935))) (node (node (lf 819750800901554310) (lf 12214255656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638012041) (lf 9150593972437638709312) (lf 15638012041) (lf 15638012041)) (node (lf 7315693645) (lf 138004279935018) (lf 7315693645) (lf 7315693645)) (node (lf 3424633) (lf 972878684648833046) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 136348502523915) (lf 882806692369694746) (lf 548899)) (node (lf 95669055742090) (lf 1008918473160097832) (lf 95669055742090) (lf 95669055742090)) (node (lf 12249124504285601153092) (lf 954873078205808712) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16108085478) (lf 138004682702958) (lf 16108085478) (lf 16108085478))) (node (node (lf 81000834017446539126980612) (lf 105560230330375) (lf 127555698245674) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 8412670155297269645356) (lf 132504104607917) (lf 132504104607917)) (node (lf 990909030104334484) (lf 8855464092651374805076) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315055288) (lf 693629111553441800) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1286293) (lf 123155772080168) (lf 8191327255104513048646) (lf 1286293)) (node (lf 11732412989545260630046) (lf 117659958689846) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810525) (lf 1130514566271811592) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 1044916486805815308) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 1117004868243882060) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 15435874362) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608413863) (lf 137999849668640) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260747) (lf 7305703368091958116372) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7158066364012550996100) (lf 112159246352424) (lf 122058139484192) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 1117024657037197352) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 125357748158536) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856689) (lf 1130525565549002822) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 385031) (lf 1080976069815566412) (lf 7969885249331675054128) (lf 385031)) (node (lf 12349489300) (lf 1035922479409578028) (lf 12349489300) (lf 12349489300)) (node (lf 122609976533143) (lf 14362165334) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105581) (lf 882780298319003656) (lf 2105581) (lf 2105581))) (node (node (lf 14429708439) (lf 864791194482769974) (lf 14429708439) (lf 14429708439)) (node (lf 141300197744817) (lf 963875879145439290) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690001951) (lf 1130511268005314572) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195173) (lf 6272640659568023879692) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 123155772080218) (lf 1335331) (lf 1335331)) (node (lf 963880284776317062) (lf 8265060184905422045248) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803301) (lf 138001460477988) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391835) (lf 8781541973183208931348) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 1080958477629521964) (lf 972874282441244708) (lf 13221666949)) (node (lf 4228243495) (lf 1008900880973905964) (lf 4228243495) (lf 4228243495)) (node (lf 131955087179920) (lf 112157300310092) (lf 131955087179920) (lf 131955087179920)) (node (lf 2023635) (lf 630578717038575624) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 14362001419) (lf 127556503666756) (lf 1140957193)) (node (lf 101717107859607) (lf 7379562420672666271798) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 1117018059967381604) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 7305703361494888349704) (lf 3252619) (lf 3252619))) (node (node (lf 118759605059732) (lf 10469720122) (lf 118759605059732) (lf 118759605059732)) (node (lf 13624729795) (lf 963882476215304250) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401323098144) (lf 1130514567077117972) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211569) (lf 7453340366678639755276) (lf 3211569) (lf 3211569))) (node (node (lf 10773096719422698307588) (lf 16107405424) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270279) (lf 8265105220901695832128) (lf 14564270279) (lf 14564270279)) (node (lf 58830516477995) (lf 1130522264866586662) (lf 58830516477995) (lf 58830516477995)) (node (lf 3441003) (lf 828753600967917590) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760605864921497911300) (lf 9060565050) (lf 909828290939273254) (lf 79791760605864921497911300)) (node (lf 35737416622121) (lf 9150449846254446313516) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 136353133035596) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 7305577260705321746440) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422740499) (lf 15436144742) (lf 8191237178713918963774) (lf 3422740499)) (node (lf 34638576115739) (lf 918834385582129206) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885013) (lf 138001460928574) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 7969876220142187741192) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 12886179904) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 1026938369496236090) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132933) (lf 1130534358420930582) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522881) (lf 1044917586854330388) (lf 3522881) (lf 3522881))) (node (node (lf 8486322024707295297670) (lf 6040272936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 1035933474525855808) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177933) (lf 1130507971886301232) (lf 16175177933) (lf 16175177933)) (node (lf 3539321) (lf 1044939577221431318) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 1044942875756363798) (lf 155653)) (node (lf 1400875) (lf 918839882200645672) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 131954281152576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1130525564072607792) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 475147) (lf 7305793449980110340134) (lf 106507)) (node (lf 62125695672337) (lf 109962706092076) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974708232082422267924) (lf 9150548947436481200212) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781975) (lf 5682272789415183171592) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 16107044875) (lf 7453376426261984362564) (lf 10403111059)) (node (lf 4362575931) (lf 112162400469046) (lf 4362575931) (lf 4362575931)) (node (lf 52233044189259) (lf 1130485978969063432) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162383) (lf 8191246156226359771144) (lf 3162383) (lf 3162383))) (node (node (lf 120956816408724) (lf 1008916278163537992) (lf 120956816408724) (lf 120956816408724)) (node (lf 125908377215173) (lf 125351037190202) (lf 125908377215173) (lf 125908377215173)) (node (lf 129757943210180) (lf 1130500273828397082) (lf 129757943210180) (lf 129757943210180)) (node (lf 3260741) (lf 127553281196052) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335429) (lf 117658214260822) (lf 96760244764704) (lf 1335429)) (node (lf 33538393350187) (lf 1026937269984591912) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906480331) (lf 963880277460566088) (lf 15906480331) (lf 15906480331)) (node (lf 62129856946225) (lf 1130525565012131902) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6346382602072256233604) (lf 918844280247222283) (lf 855785096081817648) (lf 6346382602072256233604)) (node (lf 1080961229026328720) (lf 963864885371519020) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 9150666041026793046100) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 792708304429383688) (lf 1007707) (lf 1007707))) (node (node (lf 10537312389) (lf 900814493943660588) (lf 1071984269159415896) (lf 10537312389)) (node (lf 864796144030826654) (lf 8855446061760190873654) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321741) (lf 1130485979237498892) (lf 6510321741) (lf 6510321741)) (node (lf 3162395) (lf 828747003226963980) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 1026937273742819412) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 7527172407557188288576) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394278) (lf 138001863180320) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 127555698065428) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630585349) (lf 126450682626059) (lf 891820483057057824) (lf 4630585349)) (node (lf 1062946280693907596) (lf 7527091331768779194412) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 954875277229064268) (lf 7449862223) (lf 7449862223)) (node (lf 17248952497) (lf 138004280197194) (lf 17248952497) (lf 17248952497))) (node (node (lf 1187979) (lf 1035944471588290644) (lf 882809992917844030) (lf 1187979)) (node (lf 34638307680279) (lf 131952938975276) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002144061472918) (lf 15435874394) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018081) (lf 6272640657369000624136) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416376981) (lf 100066027847734) (lf 12416376981) (lf 12416376981)) (node (lf 140750441922736) (lf 1080969471201902650) (lf 140750441922736) (lf 140750441922736)) (node (lf 123710025162911) (lf 1130514566540247052) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309863) (lf 8191102043237306908684) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 1026943870812586080) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 9150503900445091135552) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 16846225444) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342687) (lf 8781623037976501747732) (lf 3342687) (lf 3342687)))) (node (node (node (lf 319495) (lf 864791188308672523) (lf 972885277557686308) (lf 319495)) (node (lf 12819243183) (lf 11543199788) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 8855446073854818779212) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 7231754255613330292744) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 1106010) (lf 127556637884486) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 8412580088802280210486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 15435907174) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326211) (lf 855785093397463048) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 1278010) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 112157300195386) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248821465) (lf 137998775910422) (lf 17248821465) (lf 17248821465)) (node (lf 3522871) (lf 7453376395475658784780) (lf 3522871) (lf 3522871))) (node (node (lf 30239724199971) (lf 1035922479140667432) (lf 30239724199971) (lf 30239724199971)) (node (lf 128106595147913) (lf 1026926274868363328) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194667) (lf 138001058709546) (lf 7584194667) (lf 7584194667)) (node (lf 3482023) (lf 828759098526138390) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286727) (lf 3539325) (lf 1044943975268007958) (lf 286727)) (node (lf 32438747488291) (lf 1116998268757737512) (lf 32438747488291) (lf 32438747488291)) (node (lf 112163810721930) (lf 918844281186779208) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856897103) (lf 107764488511556) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1155211) (lf 918839882200645639) (lf 8781532975879558823974) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 8412634126500250615852) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237829) (lf 8412724220483030745172) (lf 121510599237829) (lf 121510599237829)) (node (lf 206716307161204) (lf 828744803935240200) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 151734014066692) (lf 94568469332008) (lf 7969903274725300846660) (lf 151734014066692)) (node (lf 35738356244535) (lf 8412670160794827784246) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909905995) (lf 1130494775062216712) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 8191327221019652587528) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 13423050824) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 1026943867054456890) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 1130512368456482842) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 8191102047635353419796) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335431) (lf 136349911933048) (lf 891803990382395424) (lf 1335431)) (node (lf 26941055082509) (lf 14362001448) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480325) (lf 117661166649416) (lf 15906480325) (lf 15906480325)) (node (lf 202317723697200) (lf 1130514570298343492) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 139275) (lf 1008916276754251848) (lf 999900284157935664) (lf 139275)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 8412724221582542372950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 893021) (lf 909801896485847048) (lf 893021) (lf 893021))) (node (node (lf 10256632915856606773254) (lf 94568469708844) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356260897) (lf 126456051843126) (lf 35738356260897) (lf 35738356260897)) (node (lf 15101304989) (lf 747674511809495052) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 747674506507845644) (lf 3293467) (lf 3293467))) (node (node (lf 14966841503) (lf 117658213892182) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 8412616123096857378880) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 138003608223776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 7453367392674450538516) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 327691) (lf 972886377069330464) (lf 4630683653)) (node (lf 3288719403) (lf 100067101294636) (lf 3288719403) (lf 3288719403)) (node (lf 16175079629) (lf 954875278302806092) (lf 16175079629) (lf 16175079629)) (node (lf 1007715) (lf 1130534362850115672) (lf 1007715) (lf 1007715))) (node (node (lf 1302667) (lf 117656804606038) (lf 999903583229689918) (lf 1302667)) (node (lf 65425170161687) (lf 954863182198292534) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106603593) (lf 16643981402) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248821441) (lf 7453232278088559411208) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139159) (lf 100066027978806) (lf 14564139159) (lf 14564139159)) (node (lf 5033730115) (lf 954873077803057210) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340830) (lf 1130485979774369812) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244331) (lf 7231916387398939181068) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 15033663584) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 8412670166292385923136) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084363) (lf 101166210785318) (lf 61030211084363) (lf 61030211084363)) (node (lf 3514795) (lf 7305604289999667413014) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 12214255627) (lf 828759099599880230) (lf 1368199)) (node (lf 16040452267) (lf 7896071249239915102252) (lf 16040452267) (lf 16040452267)) (node (lf 102157552558725185994768402) (lf 8855464088253328293964) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 991349) (lf 8190984947447971807240) (lf 991349) (lf 991349))) (node (node (lf 11879456905) (lf 15033491552) (lf 999917876880851032) (lf 11879456905)) (node (lf 12953526455) (lf 7896107283534492270646) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 136355548954736) (lf 15101272279) (lf 15101272279)) (node (lf 3178761) (lf 999900281473581064) (lf 3178761) (lf 3178761))) (node (node (lf 10404369013426501148682) (lf 963875883843240000) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 46734412161093) (lf 1008922871206674490) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 138001058545686) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 8191264172823892541452) (lf 3244351) (lf 3244351))) (node (node (lf 88859811120682653817520134) (lf 864791188308672552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 8486511185782886891584) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194661) (lf 1130514568553513002) (lf 7584194661) (lf 7584194661)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 9060024331) (lf 828753601236353050) (lf 548875)) (node (lf 90068884532267570048622602) (lf 1026930672914726952) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 8855355999663247949896) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 138003206307928) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155085) (lf 954868683447631936) (lf 8191327237512327004198) (lf 1155085)) (node (lf 106114751783085) (lf 112161729380396) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217476) (lf 9150593983432754987092) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136904835801273) (lf 7969669054559328321544) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295408787) (lf 112160655638568) (lf 1071984267817238596) (lf 14295408787)) (node (lf 96111964126363120197550110) (lf 116560447045686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584825608357357961290) (lf 1130507969201946632) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227925) (lf 7231790286609372577804) (lf 3227925) (lf 3227925))) (node (node (lf 6375612447) (lf 1008918477186793548) (lf 6375612447) (lf 6375612447)) (node (lf 8412634141899923931268) (lf 125351439925306) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777095) (lf 138004279803930) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490121) (lf 7969759133148945661972) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335443) (lf 94567060045864) (lf 104465953177632) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 15435874344) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 9150593976835685220424) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419363505) (lf 1130534361507938372) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 253963) (lf 954875280248963148) (lf 7969876242132420296752) (lf 253963)) (node (lf 1466531) (lf 1026915280154820652) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 9150593984532266614870) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105595) (lf 1071931485487104008) (lf 2105595) (lf 2105595))) (node (node (lf 10256777044239291965446) (lf 1080958479038808108) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1441187619047702560) (lf 900825483422728250) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826911) (lf 1130496974353940492) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 747674506507878412) (lf 3277089) (lf 3277089))) (node (node (lf 1297089471455674384) (lf 1080981568782991446) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 127007083520195) (lf 7822338327135587500096) (lf 127007083520195) (lf 127007083520195)) (node (lf 136905372803303) (lf 138000118136868) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178841) (lf 7453376399873705295892) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221568645) (lf 963864887317676076) (lf 972868784883023908) (lf 13221568645)) (node (lf 3154468903) (lf 954857684640153644) (lf 3154468903) (lf 3154468903)) (node (lf 16175079569) (lf 8412679180088710447180) (lf 16175079569) (lf 16175079569)) (node (lf 111830139851395718072385586) (lf 5460866824533992112136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433759) (lf 1080981567373705302) (lf 909834889216999492) (lf 1433759)) (node (lf 11437512780695877238806) (lf 1035927976698921014) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 15033253984) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195139) (lf 7305676339897124077576) (lf 3195139) (lf 3195139))) (node (node (lf 14564139145) (lf 112160655638586) (lf 14564139145) (lf 14564139145)) (node (lf 6644359235) (lf 1080973869248479290) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018337) (lf 1130496974890811412) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 855785093665898508) (lf 3391789) (lf 3391789))) (node (node (lf 1017911383730471075) (lf 126454307045478) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 13490512069) (lf 9150539929242110165056) (lf 13490512069) (lf 13490512069)) (node (lf 61030076801099) (lf 1130511269750145062) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506533) (lf 127553415413782) (lf 3506533) (lf 3506533)))) (node (node (node (lf 40134926016521) (lf 125353386082362) (lf 855785095410728998) (lf 40134926016521)) (node (lf 8781505959783715651750) (lf 8486367059599694495788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1117004865827848268) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 6124985639985762959368) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1117018060974129252) (lf 1071978769453793374) (lf 1543675923)) (node (lf 2039993) (lf 9150485880549023481910) (lf 2039993) (lf 2039993)) (node (lf 123709622493385) (lf 137999850315814) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 1044939576281907208) (lf 3293449) (lf 3293449))) (node (node (lf 86871888846986) (lf 1035933477881299008) (lf 86871888846986) (lf 86871888846986)) (node (lf 97926090784102505085681668) (lf 1080980466318344250) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1130514567211335702) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 7231799298206673846292) (lf 3408193) (lf 3408193))) (node (node (lf 1035923583015338118) (lf 105557411708968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906121) (lf 123158187999296) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693613) (lf 1130534359763107882) (lf 7315693613) (lf 7315693613)) (node (lf 3449251) (lf 999900282413105174) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470088744) (lf 7305793443383040573466) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 1026932871938015272) (lf 94569476931722) (lf 94569476931722)) (node (lf 12249124504285601153036) (lf 8265096218100487585864) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16108085422) (lf 1130511271360757822) (lf 16108085422) (lf 16108085422))) (node (node (lf 9887797121270329483274) (lf 1116998269764829248) (lf 8191210146121038413866) (lf 9887797121270329483274)) (node (lf 132503030833297) (lf 954857686116761644) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573102740) (lf 9150611997831264501844) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1121531562716496056) (lf 828747002958528520) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14295474325) (lf 126454307012648) (lf 1044953874094030918) (lf 14295474325)) (node (lf 864796144030826654) (lf 1008906378532306998) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321755) (lf 1130522262853320712) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 7231799293808627335180) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 13691486284) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 131948912394298) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 138000118136864) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 1044931880505704468) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 116557292929064) (lf 15570763808) (lf 1089541)) (node (lf 130303739125901) (lf 16107044904) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 126457259802696) (lf 6375989323) (lf 6375989323)) (node (lf 16175177905) (lf 138004280164422) (lf 16175177905) (lf 16175177905))) (node (node (lf 385055) (lf 1117004866834595916) (lf 8191246178216592326704) (lf 385055)) (node (lf 1458324) (lf 1080958476085968940) (lf 1458324) (lf 1458324)) (node (lf 9076798002144061571270) (lf 136353804124246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105565) (lf 891787497707962376) (lf 2105565) (lf 2105565))) (node (node (lf 14429905047) (lf 900819991501799478) (lf 14429905047) (lf 14429905047)) (node (lf 141300197695665) (lf 105559156588602) (lf 141300197695665) (lf 141300197695665)) (node (lf 105784551419033653416149022) (lf 891789700288266252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 828753600296828940) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 125354795368538) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 8412634137495366893632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388489) (lf 138001863180324) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473755) (lf 8191264177221939052564) (lf 3473755) (lf 3473755)))) (node (node (node (lf 882786900221427845) (lf 1116987274916986924) (lf 127555160375332) (lf 882786900221427845)) (node (lf 7449468967) (lf 1035922479140782124) (lf 7449468967) (lf 7449468967)) (node (lf 131956429389968) (lf 13690945612) (lf 131956429389968) (lf 131956429389968)) (node (lf 2023603) (lf 6124949611188743929864) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 126453166162010) (lf 1071964475802632260) (lf 2214731789)) (node (lf 105015642742935) (lf 7527136373262611120182) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 15301689444) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 7453277314084833198088) (lf 3260675) (lf 3260675))) (node (node (lf 972878684649324680) (lf 123155772080186) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161600707) (lf 112156226453562) (lf 14161600707) (lf 14161600707)) (node (lf 15101321437) (lf 1130525562193559572) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 8191210129628363997196) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 16644276344) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 8412679173491640680512) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133265261609034) (lf 1130525563401519142) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3285391) (lf 7231871356900223533078) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152083120300038) (lf 9329000506) (lf 972878685722574886) (lf 9740205152083120300038)) (node (lf 35737416605737) (lf 105564659515436) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133264076869) (lf 8265105231896812109908) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986667575) (lf 7453151213295266594824) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 15435874315) (lf 7969885257028256448574) (lf 5570224147)) (node (lf 34638576050203) (lf 8265060179407863906358) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 138002266234954) (lf 15101272265) (lf 15101272265)) (node (lf 3244301) (lf 8191237149027105013768) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 918844285615964232) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840311491) (lf 117654858416186) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040516) (lf 137999044313114) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3547567) (lf 7231817312605183361044) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663461) (lf 126450682773544) (lf 26940786663461) (lf 26940786663461)) (node (lf 50032947060803) (lf 126456722931776) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177901) (lf 1130511270421233712) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 7305793441184017317910) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 7453376400973216923670) (lf 286725)) (node (lf 32438747504683) (lf 954868679756480552) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 136352327729216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 138004279984176) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 221195) (lf 1138746) (lf 7969876236634862157862) (lf 221195)) (node (lf 35737416572945) (lf 7822338316140471222316) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726246480931749908) (lf 117661971955796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 675614713043927048) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 16644104312) (lf 8191246189211708604484) (lf 12013756563)) (node (lf 4094124077) (lf 7896161326730020814902) (lf 4094124077) (lf 4094124077)) (node (lf 52233044189211) (lf 1130488177992351752) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211535) (lf 1044943974328483848) (lf 3211535) (lf 3211535))) (node (node (lf 120956816408716) (lf 1026930676673052744) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907571875973) (lf 7114276922) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 138001058578458) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 828753600833699860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597573) (lf 10470088794) (lf 792724797103849504) (lf 1597573)) (node (lf 26941055131661) (lf 116555346772008) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 8265105225299742343240) (lf 13758980237) (lf 13758980237)) (node (lf 202317723713644) (lf 138004280098878) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 7526974222789667537028) (lf 954873077803057159) (lf 882806693846089776) (lf 7526974222789667537028)) (node (lf 8855301943827497320592) (lf 94565114265644) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470535) (lf 136353669906516) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 101164196823048) (lf 1007675) (lf 1007675))) (node (node (lf 14295474325) (lf 918828892453175340) (lf 14295474325) (lf 14295474325)) (node (lf 105015575691422) (lf 9150593966940080570422) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820749) (lf 1130488178260787212) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 7010456379322219577356) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 1035944472997576788) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 7822320312737077985344) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 138001997414432) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 7305766418486741418004) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 131950455947304) (lf 972885277557686304) (lf 1409392645)) (node (lf 129753983303820) (lf 7822239236948668891180) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101173961) (lf 8265096220299510841420) (lf 15101173961) (lf 15101173961)) (node (lf 9445818464107210014896) (lf 1130534361910591562) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1187975) (lf 1117009264881107028) (lf 891817192172601406) (lf 1187975)) (node (lf 30239992635415) (lf 136350985551916) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 131948912394330) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018049) (lf 828753600028393480) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563860629) (lf 1008906382558887990) (lf 14563860629) (lf 14563860629)) (node (lf 140750441873584) (lf 1116998268757737530) (lf 140750441873584) (lf 140750441873584)) (node (lf 15034212566) (lf 1130525561656688652) (lf 15034212566) (lf 15034212566)) (node (lf 3326247) (lf 1044926382410612748) (lf 3326247) (lf 3326247))) (node (node (lf 3422871587) (lf 1035951070067343456) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964805) (lf 112163071557696) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020816129425608) (lf 138004682096676) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408225) (lf 1044957169273520148) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 963870384875814966) (lf 972886377069330468) (lf 581639)) (node (lf 16040468655) (lf 7379562415175108132908) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 9150593979034708475980) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 7305541231908302716936) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 737291) (lf 1071965575314260038) (lf 9731940489)) (node (lf 12953526455) (lf 105565330604086) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043093) (lf 1117024657037197418) (lf 136903762043093) (lf 136903762043093)) (node (lf 3482023) (lf 882806691161735176) (lf 3482023) (lf 3482023))) (node (node (lf 50031738707987) (lf 900825489059938368) (lf 50031738707987) (lf 50031738707987)) (node (lf 1613893) (lf 1080976068271767610) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 1130494776001740822) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 7969885229540465754124) (lf 3359035) (lf 3359035))) (node (node (lf 56628540137507) (lf 94565113888808) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564270277) (lf 105560230543424) (lf 14564270277) (lf 14564270277)) (node (lf 7315742821) (lf 1130507971483648042) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 7231916392896497319958) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 8191327228716233981974) (lf 548871)) (node (lf 58827831861283) (lf 12885426216) (lf 58827831861283) (lf 58827831861283)) (node (lf 13691871370) (lf 8265060189303468556360) (lf 13691871370) (lf 13691871370)) (node (lf 62129856897071) (lf 107764488560708) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269899) (lf 918839882200645643) (lf 7969885243834116915238) (lf 1269899)) (node (lf 91882494582086001678942224) (lf 8486421102795223040044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237781) (lf 8486511196778003169364) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693419988264583256) (lf 7231799291609604079624) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1243039678052057092) (lf 100066027552808) (lf 8191327254005001420868) (lf 1243039678052057092)) (node (lf 35738356244527) (lf 8486457137089800208438) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909905947) (lf 1130496974085505032) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 1044953869933281288) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 954875281658249292) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 123152416636986) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 1130514567479771162) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293511) (lf 1044926382947483668) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597575) (lf 1278087) (lf 127554489204768) (lf 1597575)) (node (lf 59926672416805) (lf 7114276904) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758931085) (lf 1026930672914874440) (lf 13758931085) (lf 13758931085)) (node (lf 16175194345) (lf 1130522266879852612) (lf 16175194345) (lf 16175194345))) (node (node (lf 139271) (lf 1026930675263766600) (lf 127555698294832) (lf 139271)) (node (lf 3959873587) (lf 1008900881645305900) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 8486511197877514797142) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 892989) (lf 972852292208558088) (lf 892989) (lf 892989))) (node (node (lf 10256777031044682629126) (lf 1008900885000749100) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356162593) (lf 12214681654) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832804045) (lf 747674512212148236) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 792710503452639244) (lf 3178785) (lf 3178785))) (node (node (lf 999903581552459926) (lf 1008923974744932438) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768226848774) (lf 8855337980866691924032) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404901) (lf 16846225440) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473749) (lf 8191237155624174780436) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630814725) (lf 864785690750451719) (lf 127556636950560) (lf 4630814725)) (node (lf 3288719399) (lf 864785690750566444) (lf 3288719399) (lf 3288719399)) (node (lf 15101173905) (lf 8855392030659290234956) (lf 15101173905) (lf 15101173905)) (node (lf 1007699) (lf 138004280361054) (lf 1007699) (lf 1007699))) (node (node (lf 1433739) (lf 1008923973335646294) (lf 127556101013566) (lf 1433739)) (node (lf 65424633159703) (lf 100061598400566) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 1026943867457142880) (lf 66526426882133) (lf 66526426882133)) (node (lf 1157561459784024256) (lf 7969741112153366380552) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12416360585) (lf 12215091254) (lf 12416360585) (lf 12416360585)) (node (lf 5570601027) (lf 109957203165242) (lf 5570601027) (lf 5570601027)) (node (lf 14967029918) (lf 1130488178797658132) (lf 14967029918) (lf 14967029918)) (node (lf 3260715) (lf 7305703363693911605260) (lf 3260715) (lf 3260715))) (node (node (lf 15235080355) (lf 125354795417700) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061188665412) (lf 8486457142587358347328) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 61030211084331) (lf 101166210834470) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375461) (lf 882787994900365334) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1630343) (lf 105557411708935) (lf 7231916401692590342182) (lf 1630343)) (node (lf 12819226791) (lf 864785692495446060) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 125358016593996) (lf 14430150867) (lf 14430150867)) (node (lf 958565) (lf 1044912088490803208) (lf 958565) (lf 958565))) (node (node (lf 1187977) (lf 15033171979) (lf 127557845844056) (lf 1187977)) (node (lf 16711622839) (lf 900819987072614454) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043081) (lf 137998105485324) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211529) (lf 127555697967112) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 105563585986624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 1026937269984591930) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 1130507970141470742) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 8781559983183671934988) (lf 3277119) (lf 3277119))) (node (node (lf 88859811120685952419553286) (lf 954863182198259752) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638143177) (lf 1008911876761583680) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 1130522265135022122) (lf 7584194637) (lf 7584194637)) (node (lf 3375481) (lf 882806692101259286) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 94567060045835) (lf 7453250302382673575962) (lf 286739)) (node (lf 90068884532267569981440010) (lf 13422362664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458688525) (lf 112163608428616) (lf 51132458688525) (lf 51132458688525)) (node (lf 13503521126143666798638) (lf 138003608961118) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9887652990688889487364) (lf 963875882433953856) (lf 1044953871946547238) (lf 9887652990688889487364)) (node (lf 132503030849709) (lf 7896161321232462676012) (lf 132503030849709) (lf 132503030849709)) (node (lf 990910679573217428) (lf 123159530176596) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153058410315186392) (lf 8191029983444245594120) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10537312403) (lf 116558702215208) (lf 7969903275824812474438) (lf 10537312403)) (node (lf 11732417495893935505438) (lf 8265105215404137693238) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584825608357357961242) (lf 1130511267736879112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277077) (lf 7305577262904345001996) (lf 3277077) (lf 3277077))) (node (node (lf 2080595991) (lf 1026932875696308300) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 15301640250) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777063) (lf 1130534358689366042) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 1044928581970771988) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 9060171816) (lf 107764488110112) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 131948912394280) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 123158724870216) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194289) (lf 1130514570432561222) (lf 16175194289) (lf 16175194289))) (node (node (lf 385035) (lf 963882479503720524) (lf 8191237171017337569328) (lf 385035)) (node (lf 1466515) (lf 8855464070661142249516) (lf 1466515) (lf 1466515)) (node (lf 135804250415303) (lf 123159664394326) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056429) (lf 765686706262540296) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546408279781031942) (lf 11544002604) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187618913386528) (lf 918839882200645690) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690034775) (lf 1130500272888872972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293473) (lf 792710503452672012) (lf 3293473) (lf 3293473))) (node (node (lf 10625756967207516225552) (lf 1117010365802020950) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127008023060679) (lf 7896125303430559924288) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 138000520839204) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277145) (lf 8191246162823429537812) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 94564040146951) (lf 127554489204772) (lf 10000375941)) (node (lf 4228243499) (lf 963864884029112364) (lf 4228243499) (lf 4228243499)) (node (lf 131956429390024) (lf 8855401037858544992332) (lf 131956429390024) (lf 131956429390024)) (node (lf 2056439) (lf 5534653800828964536328) (lf 2056439) (lf 2056439))) (node (node (lf 783713206245867654) (lf 1117010364392734806) (lf 972885284000301124) (lf 783713206245867654)) (node (lf 105015777091751) (lf 100062672142390) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 136354475212896) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 828759097586614280) (lf 3219847) (lf 3219847))) (node (node (lf 101165137297544) (lf 116558702215226) (lf 101165137297544) (lf 101165137297544)) (node (lf 13356277955) (lf 13422362682) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 1130500273425743892) (lf 53332555800609) (lf 53332555800609)) (node (lf 3457325) (lf 891813890684928012) (lf 3457325) (lf 3457325))) (node (node (lf 55528357437477) (lf 15436316774) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125765) (lf 116561118134336) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076801067) (lf 1130512369261789222) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457383) (lf 891795194289356822) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740061023700435124228) (lf 126452897726522) (lf 882806693175001126) (lf 9740061023700435124228)) (node (lf 1450033) (lf 864785693569187884) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 13691076684) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 6493920521460625080328) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 15301640203) (lf 130857454469230) (lf 1812111379)) (node (lf 16711688377) (lf 109963377180726) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 138000118751274) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 7305793433487435923464) (lf 3326217) (lf 3326217))) (node (node (lf 85772310036618) (lf 105563586117696) (lf 85772310036618) (lf 85772310036618)) (node (lf 97926681079912863791333380) (lf 14227767354) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426180) (lf 1130525562327777302) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440961) (lf 7305586274501646270484) (lf 3440961) (lf 3440961))) (node (node (lf 1035927981061849222) (lf 112155286781992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1026926275271098432) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 138001058758704) (lf 7315497005) (lf 7315497005)) (node (lf 3473785) (lf 127555698081814) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 105563585773575) (lf 1044942876024799258) (lf 1106053)) (node (lf 95668988559498) (lf 1117004865827602472) (lf 95668988559498) (lf 95668988559498)) (node (lf 12249124504285601103884) (lf 8412670170690432434248) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131957436235950) (lf 1130512370872401982) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 95118293082253) (lf 12886007872) (lf 1044939578563608618) (lf 95118293082253)) (node (lf 132504104607889) (lf 8855392013067104190508) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 125358553464916) (lf 1761367) (lf 1761367)) (node (lf 1153058409375531192) (lf 1044919785072312328) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1220741) (lf 819749700650844204) (lf 1044957172628963398) (lf 1220741)) (node (lf 105565935550638) (lf 12214550582) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241869909) (lf 1130525561388253192) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 7453160222693544607756) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 963886878959517780) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 868410) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941383) (lf 138000520839200) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342667) (lf 882806691967041556) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 117656804573224) (lf 130854232637472) (lf 872488965)) (node (lf 130304007577741) (lf 16643981352) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 13422641224) (lf 7449731147) (lf 7449731147)) (node (lf 17248952553) (lf 1130534361642156102) (lf 17248952553) (lf 17248952553))) (node (node (lf 647199) (lf 13690830859) (lf 1044943977012838448) (lf 647199)) (node (lf 1507476) (lf 1116987273641803820) (lf 1507476) (lf 1507476)) (node (lf 8191327264458147414166) (lf 123152416637018) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1941725) (lf 909801896485879816) (lf 1941725) (lf 1941725))) (node (node (lf 118209782210711) (lf 918834390011314230) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115624272048) (lf 1008911876090232890) (lf 106115624272048) (lf 106115624272048)) (node (lf 12913153249393756454942) (lf 1130512367516958732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 7231871351402665394188) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 126454307012698) (lf 2885984291) (lf 2885984291)) (node (lf 8486466154191170060422) (lf 8486421113790339317824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 138001997414436) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211615) (lf 1044946174157078548) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1105927) (lf 11543085067) (lf 104465953177636) (lf 1105927)) (node (lf 7449600047) (lf 94565114003500) (lf 7449600047) (lf 7449600047)) (node (lf 131956429357200) (lf 8412724216084984234060) (lf 131956429357200) (lf 131956429357200)) (node (lf 2056419) (lf 6272523563778688778248) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 7114276871) (lf 909835988728627270) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 7822284278442500816950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 9150666049822886068324) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3285391) (lf 7969786148149640167432) (lf 3285391) (lf 3285391))) (node (node (lf 118759605059720) (lf 125354795368506) (lf 118759605059720) (lf 118759605059720)) (node (lf 15235342531) (lf 1008918473160097850) (lf 15235342531) (lf 15235342531)) (node (lf 15101321433) (lf 1130534358286712852) (lf 15101321433) (lf 15101321433)) (node (lf 3260721) (lf 7305793435686459179020) (lf 3260721) (lf 3260721))) (node (node (lf 30239321546787) (lf 94561892663336) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512009) (lf 8855401031261475225664) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176133265261609002) (lf 138004279902246) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3309935) (lf 7305658333195195957270) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13490004101) (lf 131950455947322) (lf 999900283486847014) (lf 13490004101)) (node (lf 26941055115281) (lf 7527172396562072010796) (lf 26941055115281) (lf 26941055115281)) (node (lf 48933972254741) (lf 8412679184486756958292) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 8191020976244990836744) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 136348770959466) (lf 1044946176975650878) (lf 5570256915)) (node (lf 94905178124558541550665770) (lf 8412634131997808754742) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711950553) (lf 138003608412254) (lf 16711950553) (lf 16711950553)) (node (lf 3260685) (lf 1044942874816839688) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 954873082634993736) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182403) (lf 1080981565829988410) (lf 125908377182403) (lf 125908377182403)) (node (lf 129757943210210) (lf 137999044345882) (lf 129757943210210) (lf 129757943210210)) (node (lf 3178821) (lf 8191048004439824875540) (lf 3178821) (lf 3178821))) (node (node (lf 22542605918217) (lf 7114014760) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 1080969471202246720) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 1130512369932877872) (lf 15906676941) (lf 15906676941)) (node (lf 3219847) (lf 7453367393773962166294) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 7969885235038023893014) (lf 548869)) (node (lf 58827026571307) (lf 105559156588584) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918090) (lf 7822338331533634011208) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929871) (lf 1130534360165761072) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 352267) (lf 900825483422728199) (lf 8191237165519779430438) (lf 352267)) (node (lf 62126769446953) (lf 7896125292435443646508) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400518164) (lf 1008922871206723668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 675614713312362504) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 16643981323) (lf 1044943978355015748) (lf 14161240211)) (node (lf 4362575917) (lf 954863182601158710) (lf 4362575917) (lf 4362575917)) (node (lf 51133398278171) (lf 137997836353544) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244303) (lf 7969903241739952013320) (lf 3244303) (lf 3244303))) (node (node (lf 990878240020267148) (lf 1080973872201597000) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 131948912263226) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808365607) (lf 1130507970409906202) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211591) (lf 7231871355800711905300) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138823) (lf 125354795655268) (lf 101166210138144) (lf 1138823)) (node (lf 59926672416811) (lf 1117009263874179112) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713566560397) (lf 8412679177889687191624) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662171696) (lf 1130534361105285182) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7527046280383705464964) (lf 954873077803057163) (lf 891813893100847152) (lf 7527046280383705464964)) (node (lf 1080969475564880016) (lf 1080958476085837868) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 65427317907527) (lf 117654858448982) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007725) (lf 882780298318970888) (lf 1007725) (lf 1007725))) (node (node (lf 14295408773) (lf 954857689472204844) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 137998104789004) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 7453178237092054122508) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 1080980469271363668) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 7896107289032050409536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 138002265882656) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342675) (lf 1044939577087213588) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483134469) (lf 136348502523944) (lf 999906875724562464) (lf 2483134469)) (node (lf 129754184654988) (lf 8264961094718503436332) (lf 129754184654988) (lf 129754184654988)) (node (lf 16174915785) (lf 8412670172889455689804) (lf 16174915785) (lf 16174915785)) (node (lf 974947) (lf 1130525566756962392) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 14228185172) (lf 909831590682116158) (lf 1302673)) (node (lf 34638307581975) (lf 864791188308705334) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 868442) (lf 1777753) (lf 1777753)) (node (lf 17248952545) (lf 7231871349203642138632) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416376969) (lf 1026920781068402742) (lf 12416376969) (lf 12416376969)) (node (lf 1597507) (lf 12885426234) (lf 1597507) (lf 1597507)) (node (lf 123160269340830) (lf 138004279689228) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162411) (lf 7453250294686092181516) (lf 3162411) (lf 3162411))) (node (node (lf 6644097059) (lf 123155772162144) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 7896161332227578953792) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465800) (lf 1130496976098770982) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440993) (lf 1071984264596013076) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 1116992772206690358) (lf 999917870841004068) (lf 1122439)) (node (lf 11745452199) (lf 7527136367765052981292) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 123158993305676) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1138778) (lf 999910180299456586) (lf 11879456909)) (node (lf 1515703) (lf 7527172402059630149686) (lf 1515703) (lf 1515703)) (node (lf 14564384981) (lf 16107044970) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 891813890416492552) (lf 3514795) (lf 3514795))) (node (node (lf 10404224882845061103626) (lf 918839887569453120) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 46734143692867) (lf 13690830906) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181475939) (lf 1130496975025029142) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 1044943974596919308) (lf 3391803) (lf 3391803))) (node (node (lf 88858040197222780681601030) (lf 1116987273641295912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012101) (lf 12885639232) (lf 15638012101) (lf 15638012101)) (node (lf 7315742797) (lf 1130511270018580522) (lf 7315742797) (lf 7315742797)) (node (lf 3391859) (lf 7305703369191469744150) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 10470121479) (lf 1044953870872805398) (lf 155659)) (node (lf 90067113590792198824411146) (lf 918844280247222312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13624688778) (lf 8412634141893413404744) (lf 13624688778) (lf 13624688778)) (node (lf 61030076833871) (lf 138001998348358) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1400971) (lf 954868679756480519) (lf 8191246172719034187814) (lf 1400971)) (node (lf 91882494649641645491191824) (lf 918828889097732140) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307415701) (lf 1008922871877861460) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307144792) (lf 7305586267904576503816) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 151738241949700) (lf 10469457960) (lf 1044953873959813188) (lf 151738241949700)) (node (lf 35738356211759) (lf 8855392018564662329398) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 1130500272620437512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 1044957168468213768) (lf 3178773) (lf 3178773))) (node (node (lf 2214846487) (lf 963882480913006668) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167502018) (lf 1080987063388209210) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400238163494748198) (lf 1130522264061280282) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342663) (lf 8781397857995132813332) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 1277963) (lf 882802288551657504) (lf 1335435)) (node (lf 33538393350157) (lf 737320) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738445) (lf 109958277054536) (lf 14832738445) (lf 14832738445)) (node (lf 132507192074417) (lf 1130525565414785092) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 253969) (lf 1035937874518523976) (lf 7305793455477668479024) (lf 253969)) (node (lf 3691405331) (lf 8855446056262632734764) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 1008923971389489238) (lf 119311441748167) (lf 119311441748167)) (node (lf 761917) (lf 999873890375434248) (lf 761917) (lf 761917))) (node (node (lf 10256777044239291965458) (lf 1026915283510263852) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 35738221944865) (lf 131953610063926) (lf 35738221944865) (lf 35738221944865)) (node (lf 14832803997) (lf 1130494775330652172) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 891789696731185164) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293649) (lf 1026938373254447190) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821735768159698950) (lf 9150485886046581620800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 138004682096672) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490133) (lf 1044942875622146068) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9463472261) (lf 864785690750451723) (lf 999917870841004064) (lf 9463472261)) (node (lf 4228259887) (lf 900814488306401324) (lf 4228259887) (lf 4228259887)) (node (lf 16174915729) (lf 116561923440716) (lf 16174915729) (lf 16174915729)) (node (lf 811091) (lf 1130534363252768862) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 1035945571099918422) (lf 1071961177267748926) (lf 1302663)) (node (lf 11437512784544503578662) (lf 1008906378532044854) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 126458870415456) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 1044926382142177288) (lf 3162371) (lf 3162371))) (node (node (lf 14563844233) (lf 105563585773626) (lf 14563844233) (lf 14563844233)) (node (lf 5033746499) (lf 1008916274136809530) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 137998641659924) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 7453277316283856453644) (lf 3309867) (lf 3309867))) (node (node (lf 12013887651) (lf 1080989265364385892) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061188665352) (lf 954868681233039424) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 59930565173291) (lf 138001058676774) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391845) (lf 891795194289324054) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 116557561364538) (lf 7969786164642314584102) (lf 1122313)) (node (lf 16040452263) (lf 8265006130714777223212) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1035940071595622476) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 5534689829625983565832) (lf 958549) (lf 958549))) (node (node (lf 1450129) (lf 1035953267681312868) (lf 1071975470918910040) (lf 1450129)) (node (lf 1581241) (lf 8265042165009354391606) (lf 1581241) (lf 1581241)) (node (lf 14564384969) (lf 137998776573974) (lf 14564384969) (lf 14564384969)) (node (lf 3227913) (lf 1071957875511640072) (lf 3227913) (lf 3227913))) (node (node (lf 711654513434574986) (lf 1008911880117026880) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 1035944469373550650) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 1130511268676403222) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 8191327223218675843084) (lf 3309887) (lf 3309887))) (node (node (lf 88859811120685952352403462) (lf 1008906378532012072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270217) (lf 8855446067257749012544) (lf 14564270217) (lf 14564270217)) (node (lf 7584194605) (lf 1130525563669954602) (lf 7584194605) (lf 7584194605)) (node (lf 3408249) (lf 891813891356016662) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 117656804573195) (lf 855785094605422618) (lf 548883)) (node (lf 783720904639398026) (lf 954875276826345512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928551710733) (lf 7896161336625625464904) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503521126143398363182) (lf 16846225592) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9887797105876965343236) (lf 963875879145439243) (lf 891813892698193962) (lf 9887797105876965343236)) (node (lf 132504104607919) (lf 8265096202707324796972) (lf 132504104607919) (lf 132504104607919)) (node (lf 972894631594852500) (lf 1026937270387376212) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153058410315186360) (lf 1044917586049024008) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14295408787) (lf 117658213859368) (lf 1044946177512521798) (lf 14295408787)) (node (lf 11732417495893667069982) (lf 8412679167994082541622) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 104576584816600607743361050) (lf 1130512367248523272) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162391) (lf 8191020978444014092300) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 112160655884364) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 126450951569466) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288199) (lf 16844619808) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 7231916391796985692180) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 105562176487464) (lf 108863999754272) (lf 1597603)) (node (lf 97318390292621) (lf 868392) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 8855464086054305038408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177961) (lf 1130522267014070342) (lf 16175177961) (lf 16175177961))) (node (node (lf 647179) (lf 1026932874287022156) (lf 1044942877501194288) (lf 647179)) (node (lf 1507506) (lf 125355869110316) (lf 1507506) (lf 1507506)) (node (lf 119311441649815) (lf 126458199326806) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056413) (lf 101164196855816) (lf 2056413) (lf 2056413))) (node (node (lf 12282224791) (lf 100066027585590) (lf 12282224791) (lf 12282224791)) (node (lf 106115691389105) (lf 954868679756480570) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690001999) (lf 1130507969470382092) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178789) (lf 909804095509135372) (lf 3178789) (lf 3178789))) (node (node (lf 10625756967207516225552) (lf 14362574934) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127008023044291) (lf 918839883140268096) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835915977) (lf 16845832228) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359067) (lf 1044943975133790228) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 1035922481355735084) (lf 101166881308708) (lf 13221601413)) (node (lf 7449468971) (lf 94564040261676) (lf 7449468971) (lf 7449468971)) (node (lf 123158994157712) (lf 1008918473160212556) (lf 123158994157712) (lf 123158994157712)) (node (lf 2023651) (lf 630578716770140168) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 14362402902) (lf 999906881764573252) (lf 1187857)) (node (lf 105015777091735) (lf 12214288438) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 1080989262411546724) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 7231916385199915925512) (lf 3227907) (lf 3227907))) (node (node (lf 118757323341960) (lf 117658213859386) (lf 118757323341960) (lf 118757323341960)) (node (lf 13624713411) (lf 954875276826345530) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348696) (lf 1130507970007253012) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178801) (lf 127555697999884) (lf 3178801) (lf 3178801))) (node (node (lf 55528088969221) (lf 1278058) (lf 55528088969221) (lf 55528088969221)) (node (lf 128106595147973) (lf 963875879414054976) (lf 128106595147973) (lf 128106595147973)) (node (lf 61030076604459) (lf 1130514568285077542) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 972859988789985302) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205138888510980100) (lf 7114014727) (lf 891813892429758502) (lf 9740205138888510980100)) (node (lf 26941189365801) (lf 8855301941074556616748) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995625029) (lf 9150666036628746534988) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 828743704423596040) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 1117019160485757030) (lf 7305793463174249873470) (lf 1812127763)) (node (lf 34638710399003) (lf 7822338321638029361206) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564368585) (lf 138000521404464) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 7453367386077380771848) (lf 3178765) (lf 3178765))) (node (node (lf 86871821664394) (lf 1080969474155085888) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907571876035) (lf 1008923970718318650) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604257418382426148) (lf 138004279771158) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473729) (lf 8191029990041315360788) (lf 3473729) (lf 3473729))) (node (node (lf 1035927981531652230) (lf 116553870164008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033081294923) (lf 125357211287616) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177957) (lf 855780694075883568) (lf 16175177957) (lf 16175177957)) (node (lf 3506553) (lf 1071957876451164182) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 116558702215175) (lf 7969885237237047148570) (lf 1138821)) (node (lf 1417261) (lf 963886874261880872) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 9150539933640156676168) (lf 13758980293) (lf 13758980293)) (node (lf 16040902830) (lf 1130514569895690302) (lf 16040902830) (lf 16040902830))) (node (node (lf 95118293049477) (lf 12885426187) (lf 7305793452179133595690) (lf 95118293049477)) (node (lf 864788446912544912) (lf 116559775957036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 1080980466318524500) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056315) (lf 74769206870024) (lf 2056315) (lf 2056315))) (node (node (lf 14295408773) (lf 94568469446700) (lf 1071984267951456326) (lf 14295408773)) (node (lf 105565935550622) (lf 8412724203990356328502) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869901) (lf 138004279656456) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 7969669056758351577100) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 116558702264404) (lf 6375858207) (lf 6375858207)) (node (lf 56629748359235) (lf 16107044922) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143297191) (lf 16845832224) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 891813891221798932) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409359877) (lf 123154362794024) (lf 891817184522125344) (lf 1409359877)) (node (lf 96768634470540) (lf 819749694074175532) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 131954818023496) (lf 6375989319) (lf 6375989319)) (node (lf 141303419314353) (lf 1130522267282505802) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 647215) (lf 963886877550231636) (lf 8191327243009885143088) (lf 647215)) (node (lf 1499191) (lf 11543593004) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 15033172058) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754267504860) (lf 972852292208590856) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 7896026205551422750854) (lf 954863187030343734) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1153027620231119024) (lf 1035933474257109050) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12913153249393488019486) (lf 909804098395127820) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227943) (lf 7305658327697637818380) (lf 3227943) (lf 3227943))) (node (node (lf 3422855203) (lf 10469851226) (lf 3422855203) (lf 3422855203)) (node (lf 1035945575462789254) (lf 918839884214009920) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803273) (lf 138002265882660) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277151) (lf 8191327227616722354196) (lf 3277151) (lf 3277151)))) (node (node (node (lf 73735) (lf 100059450884103) (lf 122058139484196) (lf 73735)) (node (lf 11879702699) (lf 1080958476085575724) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 8486511192379956658252) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 6493884492663606050824) (lf 2056403) (lf 2056403))) (node (node (lf 2214731785) (lf 9329000538) (lf 972886383511928902) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 7896071254737473241142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987498056) (lf 131956697071716) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293443) (lf 8191147077034557440008) (lf 3293443) (lf 3293443))) (node (node (lf 118759605043336) (lf 10469851194) (lf 118759605043336) (lf 118759605043336)) (node (lf 14161633475) (lf 1026932871938015290) (lf 14161633475) (lf 14161633475)) (node (lf 17248821471) (lf 1130488178931875862) (lf 17248821471) (lf 17248821471)) (node (lf 3309873) (lf 7969876222341210996748) (lf 3309873) (lf 3309873))) (node (node (lf 30239724216359) (lf 864785690750451752) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 117660629778496) (lf 128107668906183) (lf 128107668906183)) (node (lf 109412288167125515646877738) (lf 1130534359494672422) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342703) (lf 7969741119849947774998) (lf 3342703) (lf 3342703)))) (node (node (node (lf 900799099506311300) (lf 136348770959418) (lf 127555698212902) (lf 900799099506311300)) (node (lf 62125695672361) (lf 8412616112101741101100) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632900) (lf 8486466160781729382484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130775) (lf 1044916486537379848) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 1117024658043895920) (lf 1044953873557159998) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 8486421108292781178934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 1130480481410842632) (lf 16711885001) (lf 16711885001)) (node (lf 3293453) (lf 7453376393276635529224) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 963880281889751112) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747322053) (lf 14362001466) (lf 117111747322053) (lf 117111747322053)) (node (lf 127558718603460) (lf 1130494776270176282) (lf 127558718603460) (lf 127558718603460)) (node (lf 3195205) (lf 891794094777696276) (lf 3195205) (lf 3195205))) (node (node (lf 26940786663433) (lf 131948912001064) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979639883) (lf 12885770304) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 1130514568956166192) (lf 15906676909) (lf 15906676909)) (node (lf 3375485) (lf 7969876227838769135638) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p37583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c8da52218d66198432a82e1068a0c7290fc34f09520eba90ec31f04d2486e019821ca43309a410e52178972153290ac43d0882484e6ff91671bf91b562eb834f0a1e1022203d1671c71003600691dd235a386436a84071bc5484638d812a925703c407b91c71b01101e70c800d0daa09b4359808712560d1418e8321057e0b6c0c581ab0346101a907cd8b22ce3632906c0f70db927fe51a820913fd480e03a8003025547f690180c08eb31be43fe8758925738640068df50dab47748d6826d00d61adc16a832503e2032c0c581ab034600dc0dc8185081e47f436a8d831a6a36d46f08e031bfe143c114892a8dab01848fb920d241e1b5411082251a51483e1288da71b1a390407184432391483635b81851a6636cc6c08deb1bde08ac287892aa3fb069c06591ad23fa359a905d20701811b7636e80c0a4131fac38d440784a235ac6cf8d8500c203dc071812b080e481e38d92058fd61c1a36ec6dd0e11480e385828f0ebf1b843af51ff800e0ea2005c251051646843ab800b00c201943688d671ae21d1c8b3821123f7175c6b951f7810a021c6c051f58ff61c5a006c00d04da01ac33091fb03e1472603091c8a3b3018402080df233701d4552c0c123361baa42ac4a90269101e6b58e1500c2110c060400d8d6a09b404591f50482386435b8023006600dc8e388552406031c0c581ab014e028c2078183082200340d391f6801b00cc8e381b90d6a09b48fa8241010e095c8ff8061001a2a946c18e031bfe03dc221850f0bae101c8ec81688e531f6c3944aa58402088436a8e11029a346236ac257010e10f42eb8aa504221d2436a87050182038c6bd850f1b5500366da8d7d1b2e37046df80f701c60032901c26d0d664806190832505aa0d128ffc6b504da47d412091fd064a0b5416d8d6aa3fb00cc8e380370356069c2078d691ac6357c6b98d750442175c2878aa4a3ef47dc6b348559c32198442a91fb85aa0ada6ddcdbb1a120f1c6de51f98412280242ac033238e00dc01186b504da022c8fa8241063a464c1928327014e062c0d581a70822103c8fc8d691ace35846ba8d631abe35cc128808701c6110c287822110aa46828fcc06123ee47e412b80871bfe36fc6d38e410442038c22191a0a3f3175c51b51f79b3637846c08def1bd6038c128808501ee0036221850f001947d60e4821ca3e70f4c1c951f1864e06c28f7c33723db0b5418e51e5857e0c9c8f246dd8dba1c7409551eb849a018c06091a10e0e0c9c36c831d0e7e0afc0f351e9864e0afc18e51e7832a04aa8f2c28b22c6079a8f1c7fb0e7547863fe8724a3bf03dc2878168a3bb1ad412351db8ff61e123ccc7fd0e0900360b487250e521b5436e87050f3203040068402a3b31ca43ed8798a3af1cb40d951d581c6474e0d891d18182466c39651cf811a05ca8e6c6610caa01a403582e12329472e063829ea39303dc06087030e0a1c1c36886d50db21cb4392871b036605a429a812ca38f068c18f51a783fe038c8d3806303621cb439886d10db21c0c39d86ef018207a403d80750b0a0e8c0218e3d229e38ca8e2c71d0fb61d028e1c12b00ea470638b87fb0dd546fe177831ca37b1cbc8ddc7fd0e2138668dd82ef1c3146ee18e82e71c3146e62088402a36f20343f251ad811e46b28dac425081946ce048840ea3631b843a147d790061f5a8d7c74301821b8438551ad84d208628d5c6fb23531b64389810aa34f062c0c6818f1b2a35e48d1c08d234546960e181e6a347040c0bb51a18516467e060919d8eae466e3fd8702a33310fc21d91979c7a459c7225195819e03441925193818e1f8606483248dcb1b943f05191868a0c828c7c6b50cba014c2c0514d80da45328c6c0532295462e072807e863f02340bb431d863e034c18e476389b645ca374c6e90ec507360e581cd0cd11b9e37387f6a31304ec17051878ce61a228bcd1790ec9461615882b8a2fb06ac2a551778d8245da272c46d09ca45f23b0c80d0ec1460e08d8182a30311b4273917f8a5e45f608d8494a2f719fc27886c505e21a623dbc80d0f6d45e640687eca2ef16cc34a51758b7e1a523d8c80d0f6145ce34491718aae45be3f887f30f8d45b633784cb08c211fa8b5c021006a0e428b4c3590815459e0488359081d459614691638e761fec3ab51618f16457e3ed871ca2bb0eec2c8c5910b2e19a28adc6b10fa21fcc402515980da0ee28abc67f0a89455633e869a8cb3180435f44c38b92170c33e86990d6619a21f5c06707d601fa205c091081512f626186590979454e2af855b0d7d454668c850f1a39451e0488357228d453e03683d3229b0d541dd514b80ce03b41f4807ea293019c1ee83baa28f107c205514587ba0ee28a1c3dd08b9450635883311002200c3b9513f8a621afa89ec51f0d460ff42f385130d621edc89dc80d0ffd44e61358218a26f19ac3458577226b1fbc3e7c8030f9d08c611886b10eaa1f8c40351338c0244c629486bea25f1a8c28f83fd0a2d32c627e869882e3041c0b84c81990232442668cb09903134426b8c808d1b19ac33b868c92c325dc181896088e311bc2388038a25b181c30480c0a25717bc140862aa2531a94156830b06060bf2893c51b0d4614d42338512a24b449426884d3175144965d384db17b12bae8928aeb09b62c52892c4d109a62bba344c66b0d11) (ReplayFast.packedGroup 6 0x3040f785850c1e187c8cc8e4ea527098c94952ff81ee065404382fb058e059c96892fda4121c9a97dd2a116811d3e3e0874e85af0b5c959476f862e1dac3b787eb0f821cfc38581ef01821614221919904ca187a97bd2f71b294be62078dbea5ef0bec6f952f5881e37fa3c0c7eb0f014bce12f8dc68f1f1dc43c752f18492039c9778dc704aa095c6e88ddf066e18bc15352ef811608dc10c52eda4ce377c13292eb8c5e186a91fd23f01814ba638280c0a5cf00fc02f80df00ee4b96388810aa5c7037c6cc52e181ea03cc6bf91a31ac935366a6812b011a03c40ba52df9bc20bec6fc52dd811e4af296dd25103614b6617d8166a5ab017c06c92d4a5af037c6cb52d5812a01dc969d21d0df54b4607b812aa59f0bec10745158a36119c29a8514a59b068c1318320a597098406a52c9810e083a65cccb9018105ce04686b704c20a7c06380e702e60c7c0808188866b0c1c13d8334a58f097c10e52c585ea4afc03782e72346198432a815525060b7a3b3c8030ecd4b0e02f80df031e06c409592090e614abe35b86550d66197c95752c18e9e1f0437f52bf85ea0b9c6c247758fe21dd295ec1c904ce087236fc74f00361f0436f52bb84c207c295cc68b1c8f1ac43f7880310010bd617a87658cc20aea010c021009e06240ba42f58eca4ae404691a3020205d418f81a505e932e63ed870885eb4a8494f86b306120d0435b86550cbe046c17a8151097e15946638ca119d232e466984cd0a6a391a95cc76525424a7c1778d84a56f1acc0a68340a56b18d430d46e78dce1eba959c33706391d963b28b9ca517198494552af8aa6128429984bf0aca32ba953c00b1b9133e617782b68f73200c3dc47658eca2ffc1778661254e38223b2c69f064e0c0c18e8cf91c122cb415682ff0eca20343f692af05e633a2958c28706614abe33b868a8fe31fcc3f852ad8e160302955cd87234635b2954d1a31b091eae40187aaa54f0ae49418d84a54b103c70f52a3843a3792950c32725322e7294fd29916814a7603191a503ce48a46c0529b866e361294ccb2d06162ffa94bcd3d1c3d4a5670f843d1c4d4a460469290a527068c19252918436086401980d3063d468e0d091a2a51b0234946528f811a00f401f8d371aae4a36080817902e94646138862d0c351c4638887fd0dd927a68c889e8a5174a0c15c52899b02175c6c6519184ea464400691bf1b9e07ec6db5191a37e09d43598271251246428a8d1511a094a2613891bf235a09d4359818b0346069c0d5861f23ee0d14910859f063a0afc53d8e0f1c2a27a421f8279050a35ac6c284a901ee498a495c24b049a371a42ac0611bde37a4495819d10a9499621f843b24c94a1e0d382d706494a161008db0a50704048e3528181c6349a93fcda7031e35ca93ed27d0649495692a8d5f031a3582935c18b1b3606340c78d812346359a6a6c12b01ee03cc6a6479981821e643a447478ff61d1a8dfc2e7237d494e93592531a6549f61728320a317110421e80671a7a47fc6a183dd009e462a93dcd3d007a01d293ccdeb22ce37a28f5c1c323d647e451b5277811e09a410c821d043e06e48f55275881a34f42089273807a025a938c1c30b1607ba937c7eb0e7d49b60fd81ff1a1149ae11582251b651b460d382d7063a0c9419382690da2051c92b46d1a34647dc3688d9b028e050c6868d5303621b64928c731243b1fac37746d1828e050c90e86d10dd61cb40d88d070db2353a90ec06304a21c0c39d80c1087a110436e81ff244e183c51b46dd9a32459c68b46d980c607fc928400b9c32094400692670db21b7400581a723460b5c6bf831d1b320c9c0c681471a16017c8e9400b801a1b7436c8d650016063c6cc46dd810202140438d7f1b8e068c90e46d981c63662005c00b001a35940308e1924ce094406087030e0e1b4436c872d0e361b746e38d9924b20184095812d057e127418e8327036e153c2a28ddb095214d46ea8cc722ce47662eb8dd68dbb4964030808f04d2086410e91dd004600ac6d882011a163774072807f07e60f8c6ec8dd5094604b2005c00d1aca386493382510016371c0478269043208748ee8023005600cc6cc91c71b62063c6bf808523b2342c072807f07e23772005c00d1aca496470c926704a2021c1018d9901c6063c36e82bf063a0c9c0059269844236c236ec061010e063c36e9267887a1104932cdd722ce3752931c0610182481c09a525981e203dc92c5261893a12a42a68ddaa4bf20343b2525d8b1638ea92dc0e101ba46d467f5259a38e35fa69ec09122ce10342128d3ca4af038c0708d06a4ab063c0ca8d7aa4a708846945251807e01d2927cdd70b1638d23acc759013149363fe86f8a33f467c146524ba36a34ba924c2bf234946de6bf8d8d0b16459c6c5513b8ca61ac489d87e48f9b15dc32991b70f99491e91c923aa48b021c03181c3244e084439e92438ffa1d22902d2050e7d45966eb8d19244e03848b25241831a030404b923f8e061fec37b523d81ba08ac146523b8116013c05152398d6e48de0a08182a46b1adc0278051030d47fe21e84411c691b8639d87430da21b84375878d23fd48ce36c92318e0e0302917c0c10e061c1c36886d90dd61e248ffd1ff00f148b63f58788a457018c0328dd4a45306e410e5227838607a2912cdfd2447162c1a783aea36b)) (q (ReplayFast.packedGroup 6 0xc908528fa5ba034c12e824f1be6482e95a8de0a3e34b746cd80df034637946ad80c701a61c0c3fd86f70e5a4c64193832d1bc20a7c99b821f0129081e8f8830f03f2068c0c5805f040e000c947812b04aa482a8f8c06f01be495c06c91f11b39081e03782072652068c10393431ab60c3c0b092c50316017c0608709266e1f6c96a876d044a082418c8df8a68709541258df8840f356c0d1818b01a6017c10391f1266e030412a8257256a389a99bc30f03f2068c8d1818b00be198432a87070e121fac3ed871b025603cc99b931d163a0b9c16f53379a4e4a346a751f182c24b1406980df1a4e46d499b8da6840f4b740b092c50316017c04980d925aa081c11480c10e061fec39691f0a5ab03646ad830f03f2068c0c580cf00be025496a86fb0df20f0c3f587fd0e361c1409980c1093a12a412a82571c3a389c2cf83be9ab74b7418781f9034a068c0c580c701a6017c7118dab1bde037c04382552686030438187070ff61fac37b872d0e364c640958327065a000c0798e031ab60a7c946821f012a35129a1d2dd034a37bc04380d301964d047209167081e38e41ab84411c5e393c02183c7236a186c6a2863525aa0894701534181a610e421e8e391c9e4c162cf861e861f0c3c0d282bf03b6376c96e8def02c24b1406980cf019607c472680370ede103c72785d71c810c3e0ed81a30316034c065805f260a4b8c6e88d9924ca4cbc9968dc72522087410f8037081e36c46eb8089061e1ff437c80951a5e4bbc6e4832d049e08048d0430f8e0a1cbc060830f03614cb60ed926503f2068c6e892e302c24b140c580d300be021c12a80c10e0e1fac3c4932d1bae175c6ef861f0b0a487c6ea933f8b26377299ec6351b914cbe01e803f1a5e4a346a8532d83b649940fc80cb00be459c2078dd5068e0d5c25483a7078e374a982c0d3260a4cae221843f23324cac30f5305a5ba07e40d1932d0f0a1e243c587fb0fd61f6c37b87070e3a4cbc6f2930504ae389c99cc76f1c494cbe99687890fd61c1c96e818b00be4ce46cd80df265e37c4044876f01824cee12e8df2a6734cb43c487eb0e0e0584962818b01a6017c037808704aa030406f92571b3a4cbc99bc5d7266b4ad46d75333865a0a42998d2dd1b654cb6996932fa5ba0afc0fc81a50346468c0c580d3019e032c02f86550cbe07c40fb8037081e369c70f8deb01be021c12a80c10e061fec721872d0b3206c471a84c5061612a45bf532da5ba0afc0fc8161258a034c067805f265a175c0fb8df10b0a166490f8de8a65b0afc0fc80d3019e017c0fb8585243e4cac71e85991ca14cae2cf876f1c7548a61008dc283f3076c0b092c5034a068c8d1818b00be35946b08d6d1aea4b7406f93091ace021c12a80c10e0e1fac3c49229057e07e46b985d7261a35e20fcc0d3019e032c02f9167081e35c401b834706ae07e46b78585262b0f1c1d453118b0a07ca986c76f1aed48a68d181a51aea4c240d18d6d03b6359496e8d6704aa358406f818b00be021c06087090fb61db49148d69065a0c5a983c327054d48a68d181a51aea4c240d18d6d03b6359496e8d6704aa358406f818b00be021c06087090fb61db40b092c5018e034c06586b51aee1dbc6bc85d7062e35cc193840d081e0a7c01a8245014205d23b7c0d30b2a187a0edc1a50346468c0c580d300be4c1c3b78d611ada35d406f82592612076c98680c10e0e1fac39f930f10c7034c06591a503ce48a46b341dba346068c3b78d6d04b2358406f93070cc219540ed82e302c24b1402f86b3068635a40ff832d10c64c523b7c06f0ede4c44994c0df24ae3672988c76f26224c9e0ff81fd1b694c46983818b262209648e1532581a6032c8d281e7264748a46cd51c380be480c3e0874303ce005400291c2a407017c379871f24054c8622191988edf1dbc98391a30346198432a81db05c627c2902d20503d94c4698391a30346198432a81db05c6069402f928f1b42388c06f80750de21f6c98e8b1c8edf07f406980c70ede4c44153531f9b4e459c6d2531d8e661c740c5805f02664c6e29a81b2a62319046e1476f83fa4b5c98381a50316034c065805f064e4c4412c931b1b663704977821d1a5206e4041876ea63709649838161258a06940c580d300be4c043ed876d062d4c660c581b0a623068c6dc530783464c44163930703fa36e298bc641054d4c460b092c50346468c02f86b31ac235b406f825926220d0c98181ff065a227c98ad1a31ac2068c6b6832d034a35d4984818b2342087c9488d6704122d1a989d2b51af14c468d193111a4600f40d28d752612068c6b682591ac2037c0c5805f01a64c3406087030ff61cb437b80c703620254193821f053d4c468d181a51aea4c240d18d6d04b2358406f818b00be034c98680c10e061fec375928d1a9600fc03a930f83fa358a986c0870106359c985d2ef1a454c2621d843f1ae6459c6b853078346034c02f82c7251e368406f80750dd61bb43fd87fd0e061c5c37c9305016a09341298df91bca4a44977821f012a34da982c1a31b42037c0d28e230316017c9828d5701e604b42548e1d22ce387c044843b01814c160d18da101be0694711818b0196017c9468d370106030421d843f24ea387a981cdf9058e35a28f8c18b018e034c35a82451b2e47c414f530184a6070c04387090e82) (q (ReplayFast.packedGroup 6 0x384c126825b266a3672709c05f03164c943a187c10e3e4b426dbc03b0002076c6bd82c704b2062c02f92d10e3a1f6c3a093250c1707f46cb41f98fd61c6c968403b80023662005cb1d06162e22000c1f900760004005860b057e4acc6e7460b83f200ec00092592585002e01d81f9000204a46e49221001607ae8c88ddc800306ac06f81db0316032c02f81eb1b6e384c97887310e661fac3ed86d70dde1c6c39f87090eba000403a81ff03be07746c18e03010a03dc060801b08760d1c97a400181be062c02f8001000600f4096860b03fe077c70180c1095210ec69e8dfe8c1736d4002800101be062c069805f049a0a4406081e90c42182c30d91a6a5e3037c98c4e1381be062c96d92e09b6f07ac15f81ab01be076c0c580cf00be4acc6c28e15010a03dc6db804103764b8437587fb0d9e1c5c00d812d068e127425484a11c1e384c1ec83b883d7076c93981eaa5c3017c0fe804100e900ee0fc81db00764b849398d86a5c34b840c5803b01be09648e181fd03f2076c9398d7ca5c300ec0ed81f91afe49ce07b92c286230bec189403b8252076c0d681f9007637449398d2f03b635fc0fc80df0316034c065805f0362081c399831105f61f6c6e3875d04324bbc10f8dc91b620804145527383b635fc04281f901be062c06980cb00be06c4103873305f61f6c6e386fd0432354610f8dc2840f03dc0428d5b02cd00ee0ed80df0316034c067805f0d6e1acc1638d872546021407b803b030a35440d883430e621ccc97787eb0fb6379436b86ef0e361c24129812d01821274103807700360f0c1d0834707723872103c0411b7100ee163803a83f30c9c0fc82bf063a081c1638d51007749cc0ed8d8701ee04a40d680df0316017c01d80770dd61fec38b812d093a15142a792f08077031c065803b007a010c69b92e11c354bc606f818b25db017c03b86ef0fd61cc40d952a381a6032c0dc81c3254549ce09481db035a0f0c9398e1b078e0f2c70e8e2125c712c496ac55d0a8949ce0ed8d8701ee021409481ad01be062c063805f25aa04b438b87fb0dee1cb40d9854f08ae104421692731a6d4b8621680a4a5ab033c24e85450aba388425192e11c3935460ed82bf063a0b1c6c380f7025206b406f818b019e017c96a81b30e621fac377871b1aa204b41e1849d0a8a157471084a30796387470d92e186aa0ee296ac6b703b6061415f831d058e361c07b8129035a062c063805f0a9e151424e812d0e2e1fec3758d5107864b8471084b11c3a0f1c96a52e18786153c06383cb25ab115c2168e1a9aa31adc0ed8185057e0c741638d87025206b429980df00be01dc03d804103fe35449814d5b8e4e1c943f587fd0e361cbc096830d836612742a78544840f0c9c0fc82bf063a037c0ed818b00be1adc6bf8dd1010a03dc1858dcf12c6060c0b3811b02a21c9c3928b751bb21fac3fe871b0e5e04b426481b283f30c9c06f812903b6062c06380d300be07e41038d7f010a4b4438b871d0ff61f6c37b86eb0e120c340608db1008201d41008ddd1b92373c14f92f1043e356a6e1c03d01290c3606986610cba195493392651bbe376c30f81ab05c6374458e832d25420ffc6e48dd725da459c2d3420783b6081c0f5cd7d01be076c0c580d300be07f40dd91c32406096c3e08d950e8607aa103c18b061e081c06f805f25a21c5c3fd86eb061a34d46da803d03fa01d2187c0df03fe09348e1430d80be062c968871d0fb61d0438b87fb0dd61bdc10380df01a60c3418791c300ea096c00280411b8a07ae0f58dbb8b0a187a187c0df018e034c02f81fd053e0a9c10f8dbb061e096c6e2862f1b8536ee04280d3019606e4002821d012a34ca187c709010a062c060874101a607bc2c2861f1b8a183c4eb430d80be062c968871d0fb61d343a08709010a037c06380d30386094c06081ef0b0a0a7c30f821f0422083c980860f05f606ac713420781be062c06380d300be0c3404292d10e2e1c743fd87db0dd61c243a0874d061e07fc0fe8db525de0a7c153821f1b66370c0e182530c5e084406081ef0c1e37120fcc1db0d6e06140fc830d010a1adc0ed818500be062c18692d10e2e1fec375871d0fb61d0418781fd03fe1c6c3f5872701ee081c0b4850f1b6a354606992ef1b8236cc0d592ff1b710c3e06f818b01a6017c8e18075049a094c12d8005008236d40f592ef0b0a187c6f9430d81be076c0c580d3061a470c12682531b064bbc6c0430d83b607f46be420781be076c0c5805f040e1f6c38e873325a204cc0d98d8d093a153c8b385451b1612a46c8420781be1bc410386b703b606148da80411b7d081e35b81db030a017c037807500ee07f46df80cb22ce10342138dba83f31adc0ed818501be04a40c5805f1afe021407b92d10e3a1c6c3ed87eb0e121c9c0b3816903f246d46eb41f9810a062c33086550a1e376c0d582e31ba24a8418683ff0181076e0c580d30196198432a91a3034606940ed81f9061e081c17192e31ba2376c6cc932f265a371c948821d043e00dc2078dd7011235441968b1d1b924c7497787db1a5e1bf404a4d51a65e4b8c0d892c30e664b843ed8d510dfa4a346adc0951a5d081e06992dd1ab64a3c9958206a51f021c0418089242334cc8f8d1b51bd5081e96e830f03f2068c0c5805f040e37946cd80df251e030438391f10fd6) (ReplayFast.packedGroup 6 0x459c2078e39068e0d5c2c593151c5d12960ed8d91010a062c06980cf0196017c10e80370372103c6e08e4103fa010421e91af018216142c587031c721fec6944071a53a36dc0d3818b00be1acc22184a5068601c46e1808501821c1c3f5878924f636d46cc8dd11bae4cb46e45301865a2f9a6dacdb5264e4c026dac6b3034e0d0c06980cb037206ec951821d1b6a366c6f5932d865a4ca62878be6a603110c0c5805f010a030438487db0f7e1c1c3f5873f0d66069c1a191af03ce162c15f932d26524c046d3850f00154cb62c284430316034c06780cb1c3e38746f2850f043a00dc1e0849d0a814ca6980832d234e002a980c08508862f9c98091a78a1e37fa6e1c6b31b6e069c1a1844303b6062c06980cb1afe361c6bd8d831b0207fc196821d113e06e498040718d6636dc0d384a50686110c0ed818b010e01c46bf8d871af6360c0e181ff065a4c02252c443253a076c0c580cb00be12949628d7f1b8647dc6c092890182175c8b3840f0e0e46dc6c5834706ae1fac6c487892629370e0ed818b01a6033c065805f043a4bbc01b81b91a4a35f4041803d03fa03048d787030b0a162c3fd8d8b1a531bac8d344a588864a740c5805f010a030438187fb0dd612946cc92e11b2d1296221929d0316017c04280c10e0e1fac3c4807124f61c243ed87bf0e061fec37b80d301961294694850f1bd60864977821f1b86350a694c18b018e033c32e86550a8214f424e854f0aa634a46f48ded07b24c8e1df845d0c82168a694c1db01a61adc977818513811296221929d0316017c04280c10e0e1fac3c4807124f61c243ed87bf0e0a1ff43cb8db7034e197432a869f073616ac6948cf31ba2375c287834f08122e242a0853d198615a42e582f905ee129c2528551227534a6221818b00be021406087070fd61cfc38187fb0dee034c065858b261e087410c92ef0372087c0f481fd1b8634a2987cdeb0a1e330a93dc0d30196017c1fa840f006e0d1c1ab821d1bce371c985927880e3110c94e818b00be021406087090fb61db438387eb0e7e1e2438187fb0dee36dc0d380cb24f6459c206840f08220d1c1ab91b5261e4c4c0389274a62702146e98d2f0086025a038c08500be162c91383a900e20f1c9208d38a61f017c6cc8da51b464c2e2c59314a4f7062c709930b24f6387a985c69f05f60c545c48319173a0cac287850d0a0a17542e68dd719f64c2616482c12275384e7098da0a5d7175c5c2529d9b6e069c01d81db01a6037c07080d91af636846d58daf1b3a349c97791b51b36384e6d382fb0bae143c5c24db7807600040ed818b01a6032c02f8d5f1aca35d40428db72612384c6b3821d006e358c0fe929d1af2096c97591af01c203649858d68a5d7033c32a865f0b0a162c6b88d7707820eec1ef84bea53b00040ed8d5f007635d40698d651ac607f49848db7010a062c02f861f0c36161498791af049a4baa8d7d1af03d1384e000803b1aea4c246b28db703b6357c042818b01a6017c1298e131af2187c30d8585253a07a43a187c10e160304987c0e125d718d46b4529d83fe35a43058d769c2700046b28253007635d498481db1abe384c6b9927b8a1e44b62eb8cc69c27076c6af80850316032c02f9167081e35c41a383570b1635bc1e383a90f121fac38380c101be358201dc00103523594987803a8c17034c975403b800206a46b281ab1ada3584330865505c6034c01d832d2542002c6b493131b6e076c6af808504b2037c0c5805f0c161d0c3e0870b0de603041ff844124f635ca305c25903ce0c2c500403b800206a46b28db703b6357c04281ab1ada09646b080df0cc21954171818b01a6017c01d81e90b0a384c30f8d691af2162c6b891671ae610f406087030e0a1fec3fe86f70e92182c6b382fb0bae0852709cdb703b6357c0428d6101be35b40c5805f0d6609d41a1929f22c635e430793009b6f034c06581b9038608746b3403b80be00040d481ab1ada076c6af8d651ac2037c01d808504b2198432a82e30316034c35987430e761f043fd870b0eae36dc981834305224a7c310912d0c3635e26dbc1a90002076c6af8d65035635b412c818b0e861f0439f87eb0ed61bfc3058d6710c70bec18a460b83b606a46af80851ac2037c06980cb04324bbc10f8dc31a4500ee04282590316034c06588630e861cec39f87c10ff61fac38587570ed6030418982fb1ace087410c8037043e103c1458d731ad210f498940018cc219540948001007636dc7098309058e0b8c305929d058e096406980cb00be2b5c17d932303ce06e40dd821d1b654c8e0c59322a64b10f4220931ea53b09640ed818b01a6032c94e93238e7e1fac3b58316a63b0bec56b4e138002384c6d053198bae3792980c25b00be038406087030e0e1fec3f587570e7e0a440f4860517fd4bc66f282211b71458e12680d30c3e186c2c2862103d2458c1484e1381a6000492c8dab1b6e00ec0ed8d7b0c16384c978824d04a6096c6ce8d9b1b5e46b414c861aa5e3076c6bd80850316034c065805f1b3e0cdc6ce80e125e236bc30f861b0b0a1884148875b0fd61cfc0f4922726454bd610e8d9aa5e33674221927723d6366a6dbc00103b636dc6bd5259835636826dbc03b0002182c0008db7064e384c6d051a787760f0c03c47e790061f9c3294e1380760004069831d057e)))) (q (q (ReplayFast.packedGroup 6 0x30438487db0eda0e6c01d80c701a6033c32e865505464cdc32085a0a66f07dc14f82bf064e0c4a99ac327053d4cc600092dd03b64cae9629327a512365298fc5d708114c560ed800125ba36040c5805f0352359c9688207061606c2988c50f13814c3612a933a9a7348bc30581db00024b748fb818b01a6033c065805f081a103c20f91b5082234e46f98de704ba4be40604d39a45e076c00092dd23ee062c06980cf00be095406092f91b1234e401e92411b454be638387eb0f120d1c01b805f078e4c441d452f19b12010c1e38076a52f0afc0f8522f8c16000496e81db0316017c220843f1b2a37cc70c8e4f1c4e06a417d8daf040e35e2305c60b007548a624e920d81ee04b28ffc40f1bd5300e92c8daa93ff47bc70a476fa3de35aa01dc001007627fc6fc876f001927fe000803b13fe4854703876f8ede3812506c5d71739100612a82fb002e00640b68401042927fe0ed800125ba47dc01d8de104aa062c02f80c10e121f6c3b681db0076360c00092dd1bc20bec0c580d3019e032c02f8d9d13fe380c0d482071ad127fe96e8de104aa0bec5c483190a1e0afc6ff840f006e07c2165c05f245d00ee16580010ede00ec6d6493385f62d1a165c1db000200ec00692dd1b42366c6bd82fb0076000496e86b51b2e09041108a6285870b2c161913a8ddf0dec2c04317a2ce3902038c5d7254900ee00092dd01a6032c35986b50076186c006834323321bbc4998071065a0a1c7138de51c12389418b8037081e090470f85d713c90c5e00081db1b0e4b748fb818b01a6033c02f81f303e2166415f82d91c3a35b4220920c80e300ec00080d30c36003435983430dde24cc96e919903b61ad403883171b2a37cc1208862862f076c00092dd23ee062c06980cf0196017c4ff91a104020c5c0f89331253e00dc2eb92f8862f076c00092dd23ee062c02f89ff01821c243ed876d057e0c5a038c1db00024b748fb818b00be389c4ff8071234127fe3038bfe926709fc1408a0c8ddf1acc00080d30076186c00683430dde300c96e832d04f627fc6f246ef80024b74069803b0c3600348cc86b30686076c35b86b518061bbc0498185048624ca377c32d1c4e1bbc21e8441252d1bbe19681db00024b748fb818b00be467c038c2011b7100ee00092dd00e200ec00691990ddd46768ff8e3d087239126d9ce23035235b2377c62100024b743778db28eb70cb44bc46ef80be010410080750dde1fac3ad828d266608846f24db380024b740ed818b00be37040d48d631b7235f46d982fb040d36d638180c0807700043b79229233a36d411280010ede034c30f859f0c42076c96e91f70316017c71d803b1a8e10e48da8e42a3db46d470f4db580021dbc6da519d80021dbc96e8df10d6a000496e91ed048646d4069861f0b3e01c431081db23ee062c02f824b261a06ac8ce92f1065a362c6c6843923f94c3600080d30c3e167c3b781db25ba47dc0c5805f245238e47208439233d4bc612586b30d6a00043b792dd23da090c8da862103b647dc0c5805f0686467419682fb23fa2cec5a083ff1c8547b6000876f25ba076c35989e9068646746c988631be1467699c800090c70cb417d8a4c80e30004069932b0c42076c00092dd23ee062c02f8071001a466406087090fb61db48ce82011b720cb46be88631b65467696e8db680e3076c00092dd23ee062c02f876f245201c46db9199a686093c6f24db78182467c38187fb0eae4ccc978407180021dbc91481db25ba47dc0c5805f00e247b41938db7049646740604db7800236d696e8df080e300040d392dd0d660d1418e82bf00e2092c6f1407183b6000496e91f70316017c06087070fd61c6c98692d11b0900ee96e8df10496030438187fb0eae4ccc1488e25064e47b470b400181a601c430d80010c5a3772000c0d300e200ec065805f000236d46d580df1b6e182c701832d22c606e40e1821d1bdd36d66da80d300e2187c2c281db0316032c02f8db7233235ec06f920f253a087401b81b9081e46bc0448d8ca53b47dc6c081c3235d483e21d843f241d46666db8db501a601c430f85850c36062c02f808523324a7497a91af087610fc98f52f581c218d46ce529d81a6032c0dc81c325e9466606f80851b6e00046da80d300e2186c310818b00be182c94e919901820cb48ced19d05214a76069861f019610ec21f927b065a458c0dc81c3043a49e293dce050b2637f26dbc0d300e2186c0ff8db6a333034c038861b1b6f182c3168e048c17034c95a40019b6a034c038861f0b0a36dc0d3803b0002062c02f92ab1b424a8c711808501be370c8d781ff1bf2182c7124dc3887610fc70f91671c3936d606980710c3636dc0d38db504b2093431a8df89b6b034c038861b1b6e069c6e8824f267901c66db81a700e21cde39b825b04ba374239bcddf04b2389a038d29d1b6e069c01d81db0316034c065805f00e2377c6ca8daf1c4e393c8cc808501821c0c3fd87371b6a37cc10e82190372087c6e281fd008207626dac1db1b2a02140c5805f2332030438287fd0e4a032c17d816702d6000c2878e45081a104492084a5a36a3522038d29d1b6e069c01d81db00e2376c7118d91094a37bc17d8db5087a1104203c4071c8136d62528def0386076c6c880850316032c02f80c10e0a1c1c3fe87eb0e921e2410a85d71c82) (ReplayFast.packedGroup 6 0xdc207520b85f610fc1cd850f010a017c96b8deb1b361024048840d01be00f420892410492093c90552d78cba195404792bd04d6076e30d861f0c5a169a01dc707243a01e2000c0d303b600ec07080d90002360c69291b5256a4cc28f8c49d025947b63208e24a34f186c98286351bf9384e3208e42994f393c2548d788dab197c32a839b098a388c6b68e271a6e12a48da86d5194d356e32f86550736131498346dfa36a3512305ce231a6e143c8f644099bde34cc28791f087f718d469a8e03236a469a103c6351bc1000601d80e101be00046ce820723de367a103c03b01be036469391b51b4e000496e8d9b040e36bc2eb8da108120bec1a58b851b460fec2168b62881300ec06f80d91a4e46d46d3800125ba366c1038daf0bae02c40ed91f71b42384c17d8dab0352358407b92d700be01040de86df0429081e01d80df01a64bd430d403b8002076c06984090076362c8b39305266100ee103840903b6000496e91f70316034c02f803b035606a48fd860b1ab6459c98a934b0e4a1ff4382934901814d2e0b4816b01ee0bec6b6531581a6000420481ab23f6076c96e91f70316017c99a931501814d269a292949adf001c03b43b988024c7a01dc00125ba0ee430580d3081247ec70c8257007647bc6f143b98c16000401d84091ade081c0ed92dd23ee062c02f80c1269247bc0d38e1903b6000496e91f70316017c06087050ffa1e5c103934b269a459c1dc801701ee4c7c6b943b9a69a4d2c8b381db00024b748fb818b00be030438387eb0e361c143fe87970e061fec37582071ad6154424e83b9263e38421dcc0cf00be0d1c00383b9078601da9a6c4091c1d4d2e00092dd1bc54d2638287fd0f2e1c948fb818b018e05ac0b48017268e0bec70e8e2722ce4c7c70f53478e121f6c3df87050ffa1e5c6f492791b3637bc20184110a7a153c2a98ded07b2115a9a2c2fb17114cf638680c0a6770bec50651e99aea143c6b9430d9c9e143c8cb4207881200040c580d323d206ac0d491fb061a4cf46ad9167260a4a5417d92d9040e4cea96ccd79087a35ca103c05f040d356e0d481ab0812076c00092dd23ee062c02f8da51ae24b6407b8d5aa67b4b746f49305266947ee8fd825504ae38749828e26a3f74b746f28de9260a4c32186d1e9035206ac20481db00024b748fb818b01a6017c06087050ffa1c943a492d922ce4c1498a830d02ce005407b821523f635e2186d1e9262a1c1c3f5871b0e061fec39681ab0a66062c0b282fb06194c5638387eb0e361c0c3fd872d0356000496e8de5262a366a96ccd711bd2387407b92d8a6774c946d75339878612741dc53378fd61b5a99ad279087a37ca917d30d267947a6204803b03b6000496e91f70316017c3b78d6f245e06b499a8e1904ae030438187070ff61fac396871b266e35d48f48daaa66f000496e84090ede076c91781ad266a386412b803b1ade47dc0c5850f266e459c6d391c91ae54cde20481db00024b748fb818b1b4a47246b85335807600040ed81ad23de102406993051c1d48be000803b081235bc96e876f03b647dc0c5805f034e34e417d825501821c143fe87250e92059c00a820f043e076c00092dd23ee062c02f80c10e121f6c3b6803b018e034c99a83149adf034c95a93211c724d0418b4d399c3a388c8b3850f1c3d1dbe93c850f1bdd10260ed800125ba47dc0c5805f0c1648bc2048d951b0234e412b80c08dab175c70f44098ede2e243b786d50812062c02f8d6f035649641038d6c9adf1b54917860b03b6000496e91f70316017c0d68e191ade030412b933b01ee359a3b7c6d5081248bc30581db00024b748fb818b00be4ce43b780c1268a0e6c32a865f098a06b499b8e188edf1b54204803b03b6000496e91f703161c143fe872502d203dc3b78d6ca6731b54204922f0c16076c00092dd23ee062c02f81652672030499d934583564cf66f282571c4d4cee00092dd03b6062c065805f035a386412b8d671bde12a428785511bd61c7420787db068e0d5c3c583a7078e379a99cc40903161c0c38387fb0fd61cb438d8d6f0a6606ac186d2591b660c342a84d6f8e0e1fac38d87030ff61cb436a803b0002076c0c5805f035a47bc6cf8d6f23d306c48f492d09adf1b54917800101a6033c0658d750a1e35cc20792f906ae35ba36ac409245e182c0ed800125ba47dc0c5805f0252069c6d98de51c4e095c06087050ffa1e5c99c86d51c3d4ce60ed800125ba47dc917818b00be10243058e271bca095c06080d3019e032c20792f906ae386a99bc257260f359c6f784a9195134e6917860b0002076c06980cf01964cc420792f906ae362267ac4110819154602f812c894f031c065840d014a350c2878d448813076c00092dd23ee48bc0c5805f0c164c3406087090fb61efc38387eb0e361c143fe87970e4a1c0c3fd872d0d3e34e499893071be633d46f5834f1b364c546f7850f081214f45c481690a82174c2e5855105f20bdc07e84a722754c1e3058d392662076c00092dd23ee48bc0c5805f261a030438287fd0e920bec983820f043e4cda983c60b1a724cc417d81db00024b748fb922f0316017c98680c10e121f6c3b6839b0076031c06980cf03724b74986865d0caa07cc0f885a1057e19049838312a66f182c69c933105f6076c00092dd23ee48bc0c5805f261a)) (q (ReplayFast.packedGroup 6 0x162c9895349a54e373a943ce1d1baa4d446fe527382ca48ce0008ced812233b2713c0270caa05948b3865d0b5600ec0cc808500020bec7138b99173a18149a78b9e9c4f389c06c84a49c4f377c12a865522ce19742d5932100be030438487db0eda0792676c0ef10ab4d2c20741e597320c640f08a00807700040f2803b25ba3794136832506420afc16d83271ace49cc6cd403b804e0794282816501224c840cc808500762154124826904be103c69c8dd11bf20d5c2c580e103fe4d5c70d4855807605943b5c09125e9141670c8e26807707940b29167004e4c840cc808500be37cc6e38de504b600ec67d92330a0900ee0138df31b8e096c0f28de502ca0244131840f06ae00ea282c71b00020c9415f88551ace4a1c6f141e582ca024401393210332021402f876b04921034207841106ae079496e82611bce378402180e10812030404987030ff61bdc929809883cb0594048876b081e00dc12481e504be086c282850da36a4d6a282c21f004e05948b38091081e0d5c282850d26420664042816100be1adc06087030ff61bac97c91b519da4c260c2896299db021402f80c10e061fec37b8091081a104434f82f905ee026c93a8d2f19da34d42c581ff25a14be602f8ddf1c7a381c71981ff00860f1c03c41e583ca0364204476b82ca024401393210332021402f8cfb0ed601ac96e876f261a03048a38de725f2103a67dc0910002035c06c8409043a00ac06a476b82ca024497a81e48bab00f404c41e5804e4c84042819906121cdc02f80c10e061fec37b81650122102401e8cf5012d0596287802726420664042876b02ca37ac0f28e1f04da098c9a4935e83cb143c0b28deb0ed6092401393210332021402f82fb0baa09846ff80e101821c243ed876d03c91756013850f1c8a05946f5876b04924c840cc808500be17349a480c08b9b143c6eb81c305f62e742ea85cd19f614142868199010a1a7c38287090ffa1f6c3a4876d041e0c6418a8307261105963b58249004e143c9908199010a017c134825f1c3e37fc07080c10e121f6c3b6816503cb0c541968da682cb009c990808503321dac124805f0a1e097c6ff80e101821c143fe86d30e061fec37580cd257a375c0ff8e4504d2387c0688cfb0a0a143434f816505f20bdc9688585249e453c7218e2b07b6010c1df83bb00f212741a383cb003638fc0f284b724c647a2968c0c10e161f043ee87070fd61cfc8d781ed0c2e071c164862322751dae013850f1c8a1414286932103320214000805f26c237ac12b88851c3e0c9415f934901821c1438387090ffa1fac3ed87490e361cfc3b692d10ed54d2606f8da6910b37ac17d88851102035407793489c9b391432e86551c994d86013850f1c8a4c840cc80851a52038406c8dff25de350a9afcdd71bfe4d460ff91ea9c9b16ac9278b988ed7095c0008dd71c9a387c1928321057e1daa726cdd70386095c67d8199010a1a7c17d820f042a0c5418c85e9060e17549844d2980be023c95e821d1bae00ac01b81b904b636fc06081fd00821c0c8d787fb0b0a34a4927476b80be46940ff8e11066e37fa013c0850002017c013876b1c9a02448b39307081e38e46f783571c5e010c1e391b51a8a036437c824904ca09bc7018ddb044a070c0ff820f00f248743a546f98122103c01686f90c3539363b58027010a39049a8824904ca09bc138826b1c06376c7118def01c2070c0ff81971c9a0ffc5ce4e4d80be46bc2c28e4d0c314d463b5861b1c9b18b47265331866e3852968c2db25a247a23b5c0850332143c99880cd04920994137827104d61dac6f28d391c3e37e4206841f081e03841a3935d1c4a38c62c2862d0c311dae998826b04de099412480cd0a1e0664013808526a2459c20691b5083e103c1a3803b26b61dac316844716aa38ec1e38e308ed7017c30c858526ba37546fe81ff0ed54d7602f843f24664d629adc0e101b234d29acc05f0f121cfc1d483c71ba637ec0e181ff03d100ee2878199010a017c2048de124f2371c6f380d9007a10fc0ff803aa6a309ac13782650492017c6f58dff1bae07fc9a8876b838618642c281e90e7e1fac5cf874b0ed6083c140831480770f1c01d80c0a6af0f1c165535583fe46ba9a9c61b26a318b4721420b811e0874015820aa69337fc6f583090d661ad40748da706864c566a1824323ff089443146f981224d24206420b8d6a023c10c931501a9009e0b2820b23fe009c06882710df2388a013cd750002009c711832506420afc19392c31b55009e17d86f91bde00ac013821ca3ff058c042805f23fe4cc4124826504e209ac3058de51b8637e406c803d044a48fc04a53318002186c998934f81221034207844f269700b406a53318c3618b42878e42a41708844f451ff8a1e0bec905802b004e00b4068821d23fd082e034820b0df2388c13892871c291be600086b505f64cc46f7420b80d20004287920b041634e49a6919122ce390a105c0692416143c0b28163010a000402f839b087e4d2c9a6860b1c3e036401e8091081a103c2088347012e1bec37c87eb0ffa1b5c382801b041603029a6c65d0caa09c48c883250c3e0b6c2d3534b80d2000496b8deb1bca024420682710c364d2622780d4a417000435a82fb24161dbc998c08f04d6086430d80d50c6a4c560748246a60f023c13592f5843a) (q (ReplayFast.packedGroup 6 0xe9c1d783c70b16374a165c0010122103c1a383f500be49e416587890fd61c1c06082490df24c32194c197004e00041038cfd065211048ce843d266a01b490b808f257a4b6493382c71b4e0c3c6ff825f1b810ca667e825d032e009c042800100be030438387eb0f121c6c19492dd1bd633ec6f492171c4e359a67dd2dd069e0b2e000805f0a9a152424e83a707920b2a194ccfd04ba02140cb805f01821c1c3f5871b004e00046dd92331aa248a41948e35242e33ec6b94329804e065c12e808500be030438387eb0e3648a42888509065148a6000805f1baa485c6b28e27a4521532194c08f04ba017c06087070fd61cfc38d87030ff61d5c18480010cc2195434f927301a2153424e92ef242e0b8c98581ff1c4e086c10f828b051a0ca49508605235e07b40e282c719de4b42713c7070fd61cfc38187fb0dd6017c01b81b903d2079c2c282c70776358c1e18e26a617017c98181331ad14bbe38187fb0dd636f69708dbca50f0974145832d1b4949ce000820a9aa30974042819700be030438387eb0e7e1c0c3fd86eb073635446eb924f1bfe07fc0f4800500e93546042805f01821c1c3f5878900020d3c6a8854d0a9212741d383c9249715746ec4d51869e017c06087070fd61e240008d50a467023c0008e2f84be08740158dc181de03526ddc25d010a065c02f80c10e0e1fac3c480011bd6371c6dd8de9242e33ec6b34dbb8002017c1a78d518b160ebc24e854c99fb009c10383090002198432a8df31c8a023c95e8ddf19fa46741ff921705c635e495080f7058e4b0c6d74cfd9be6023c95e83090e6e065c042805f05f2030267dc54d01ee0b1c18cc49d24c50be638187fb0dd637cc04792bd1bbe4b846e24207832e021402f831925ba09bc982861b1bd21b7c17c87890fd61c1c060824f040d0c66000819702ca188c18c86df242e161c6e38de11ace2e7e0ff89ff858e470a36fc1e525ae37a20f2c39b08720792311c24f04b2372218cc00102ca065c042805f01821c1c3f587890e7e0be42c48de90632182e1358dba8b13153424e8197010a485c2c38dc70076359a2c3c26b04150c6602f8dd51bd237f4047826b043a07fc0dc81e885f300042a6849d0a92017c116834f075e0e9c2c283c90c3e09ac165c55d1bd908b61cd81e5a5ae37aa0b2c265256900ee07b82c724c5009e013803b02ca459c71c822d0b0e0b2c71181e51c9e0c6412b8441010a017c0e182f90b16182c8d742cb8b0e02140cb82ca8b0f036436f42cb9c9e095c8b38e390882024402f80c10e061fec37b82cb1c0646d467a8d448597459c2c48e4f1c72110412b805f01821c0c3fd86eb0e0e1fac3c48b9f1c9e38e4220805f1bb6162c6b783a8845b009c01d8e4f02ca459c71c8441012202146f792bd1bb6096c2c58587045a388c0cb82ca8b0f00ec6f7816501c233ec12f8e028597024495e8ddb0b12459c71c85870596182e0ff8e028b13459c71c83c7228e38ba2c3c00104be33b20b2c03b02ca037c6d544498b162e5a18ac25f25dd0596013803b1c9e390421e81651c4608b46f785d7062a0c666ed89ff00190c5601d82f91c0607fc51b42f98002098c9988320845b0214000805f011e4af41348ddb043a0c9412d81b9057e37040fe81e70e861f0438580c103cb06346d54165804e00ec727816525ba4cec6f74165804e00ec727843d010a065c02f825d01821c143fe87491bb605946f785d705f6070c10a41658076376c0138e4f087a02140cb805f04ba030438487db0eda14242888cfd0d3e059470181ff03ca188c1168319062a2e7416482c10652174c89d422d8c4602140cb825d05f20bdc96885890b0e44ea0f2c08f04ba030438387eb0e7e1c0c3fd875719fa1a7c148919f0652087c10d81b9235e079c6e085890b0e0b04116913a82cb023c38187fb0dee00ec042825f25de08646a88d448077009c000816500760794224923301b2182c1368ced001948ce01d802702ca0794224850504ae02449908199010a017c06087030ff61bdc919800d1bf233d4305523382ca07945cfc0010a1b098467644498332021417d844904c214340488449081e0d5c1a3803704c2095410191672642017c35a80c124961c1c384870b0fd61f6c3e087890eda1f7418c8315236a090c53192330c2e2e7c1408dfca4670afc035858503e92e7e02f861707520a041e38dfa889301ac04880010892035c06a444984aa01ac101916701224c84000805f0d6a030438487db0eda48cc18a91b5228e4d3c121840d01aa2e7c5318449050237ec5aa83c71bf9492e990825500be030438187fb0dee381c04884a519eb089467a85d49c4f010403c41e5807605940138e2703ca492c06c860b04c61432925c02702ca00ec71381e50a0a02442078357068e09248b393210332021402f80c10e0e1fac3c4924b04c64a1c9ae858b2691492e013850500be34e46e8930b1c350796124865522ce19742d5820326420664042805f06120bec13981e50182036469e84a51732162c92541e58492195432e85ab03321c243ed876d03ca0c645cc8b9d0c0a2e7c50081e10c8237720f2c7090fb61db432a865d0b5607946ef4e2782ca00047138ced0a19389e01d80271c4e141412b816522ce02449908199010a017c06087030e0e1fec3f586f724e64a1c8da9147081a103c208834726b2) (ReplayFast.packedGroup 6 0x1fec3f586eb0f1201dc00383a6a4eb0e6c01380010a92153413986550cbe09bc30f85950aba13049a68e2493f733f41cd8273004e021402f865d0caa49d428285ab0882492c72487890fd61c1c060818d02c636746cc858b03fe27ea93ac39b004e00042a4827303b649d421c92b507921d6494382710df14ad61cd8cfd03b649d421c80270002152413981610d6e1ad471380cd04e209ac6fc8e1f1bca46d42068d370486061422282251245389e1cd8e2683b7197432a824903b549d61cd802700021524139865d0caa49d41e4928704e2076a943c55d1c4149d667e839b004e00042a6849d010a017c93a80c10e061c1c3fd87eb0dd61e241d38347000e0d3c8d980791bfe07fc6eb527584e6063471382711b41389e32e865503b533f61cd8027000215242a68273010a017c32a865f19fa143413092750a0a467495a82572596030471392871c3d4b2e0b0818d24aa368416d83249c4f0d3c130806b093a000402f87070fd61e241d7858503e600bc0778e26a56b4b742a4854d0caa197c6f292878aba0c9416d84c0a4eb098495a4cfd873609cc01380850002017c1658505088249d492587890fd61c1c060818d19fa369c6d08d4984c633b267ec27307360b2c2828441010a000493a805f004e492c3c487eb0e0e03040b1818d0f0a1fec37b81610d6e0fd46a48cfd012600f404b83fd030a257a925c441073600042a6849d0a92017c9258347069e46cc9278759075949d6124825704b61cdc1908dc7066e023c0779273a39a0352925c4410002153424e854900be0e9c1d783c90b16492a928c1ff14653926128825b1b9109ce01380010cc21954184827301ae037c07080d91b3a33f417d8d27011639247138d3d1b4e36946cc806d242e35bc1718d611b5e48ce16391978bae2b52724c27301be0364693808b01c2367467e82fb01ae000471391b51a91389e03592ca9a930e6c32e8655059616ac6d38daf1b32175c2244cfd9b360c54693444d9be60c546a442cb8cba195467e427385960bec139844d02c21adc69e809326111136226802704e60b2c17d84411bf6389a71dc26f0df137ee048840f06ae00b40008549081a0bec10183090d661ad46b791b50aba112c2228243068637ec7168b53149e0a045994e2d87920f1c7164dfb8d6e05840c28dfb078e2542713c091004e103c1ab80010a9210340b086b71c6610941e38445030a2542226c2730122009c2078357000215241a3854d093a0b2c12a8085032e017c06087030ff61c1c3f58789089a1bdc93a444d80be0e9c1e483c70aba38b2139c2cb05f6065c01380850002017c139854d093a10042268e35242e35cc07b812d1b771c6c3f5872702cd21ee137930490f30b1c56b444d804e0b2c1398401000215242a782fb04aa065c042843d07ee0ffc5b1887910f6389c6dd8d510e2e1c74225844d0ff61f6c6d78b9b01aa1cb43a68261036e084c1408e069b7709bc6dd4e2790f621e400083090cc219547138d6f233a21846ef9217058e0b8c56a4e278612000433086550d66389c90b82e325420d0c5a04e2786121acc6fe8da50686374e1968b409b77112c30d4d6f84ca3702200c0010a92153c0cb805f073610e48ce875926a6369c132826f1bfe375c0ff832d00f649440db4273859609540cb8027010a000402f80c10e0e1fac38d827308024cec71a92171c4e35ca200c27305960954042819700be030438387eb0e36009c000854d093a35446b79229080200ec71a92171ae535be13793050c3e165471d4d518002153424e805f241a2182200c027000215242a6849d05960954042819700be030438387eb0e361c143fe874905f648a40e1821507fa00ec430840119f618642258b6699f7017c2c291af03fe49ea200c2650801218671e92171af100ee0cb80850075100618480010cc2195495a8e3d00da485c6e082e31af20b1c430427385960954042819700be030438387eb0f121c143fe82fb004e0004139933b0a9a152424e875908020e9a3acc3c90aba38fa200c725010a005c0b3432980be35ba139c27306523914137935286530b2c12a8085032e017c06087070fd61e2438287fd0e921c94013800108023544137854d0eb21522139ccfb05960bec1398dd71bfe07fc500427385960954042819700be030438387eb0f121c143fe87490e4a080c184802700021004194854d0a9209cc24e83a7075e0f242c286190aba18b47244cfb99f609846a893531c8935461658255010a065c02f80c10e0e1fac3c487050ffa1d24392802708020ca267dc39b0cba195467d8e4519fb099430d861f0c5e169a67dc2cb04aa02140cb805f01821c1c3f587890e0a1ff43a48725004e000420083290a9a15241328759893a0e9c2ae84a58792392a194c00100be15342a4849d074e0ebc1e485850c3e157472542cb832e009c042832907ea02448b3840d081e104401b83570596259495e9307043a086c12f821f094a465c6ea8dfd1c5207fc0218d3d0eb24a1a252d167088238cc25292f900864b4c04c49658122103c1ab80010a9210341fa830902c21adc35992791bce11041e38df3236a1be4222818504ca366c1a18de1065a2592165c0010a9a1274048840f06ae0d1c01b91670612017c16592bd260e087439b825f01821c0c38387fb0fd61bac3c492f919f64bbc6ea4cfb80be))))) (q (q (q (ReplayFast.packedGroup 6 0x87c005821b057e06e40f351b98caa19741cd85ab000e0b6c003816b0736021402f80c10e0a1ff43cb87030ff61bac97c91471c8a39441a783e724e5009e16d8df28033076c0b58085004e00649a188db1ba2070c67d8619045b18b4712401982d6000400c85871bc900660ed8027077205ac042805f049e030438187fb0eae488493c8dc7240a07fc1e180190c424ccc6cd4019810a017c06087050ffa1e5c0b580070c3618640648cfb08b200648dc41db832e06346d04027804e05ac9a183b9000e021402f80c10e0a1ff4392874903b6374417d816d002a49a410741db8e0e1fac39f87030ff61d5c02f81ff234a489c15f85850c321884316829100163892013c39b0772001c042805f25ae076c6f281970182481438283c3078e1ff46f88de70e4a1e5c3169147004e186c11680c924e7100c8dfc41108b10ee60b583b9237e37d28e6c26904150ee60b58007010a017c6fc8197241a381c12e80c10e0a1c1c384870b0ffa1fac3ed87c10e4a1d243cb871b0f7e1f748e68dfd242649cc96e83b91bc149ce0368df91c0e09740cb800700021acc35a8dc924e6380c71485411bc2127429e820b0a9e0324965d2cb0c42191430b83db0b0a0efa965ccc70cba1954664845d0c0a0f6c2d18cc2a39b05ac9068007240e4b748e6520d82d6001c000920ca54f07fc9a4527584323792939c0010a9a12e424e930aa44300042c3520d8b0e4732903c39b0caa19742d58dc905b6381a902c08500be030438387eb0e7e1c143fe87250e061fec3ab86eb000e371c6f281ff234e01e42c28003000a18640b681e70c420c2c14851cda5be2e22724ce03095235a271bc78f074d38a69a28df89c1f1cdc7248e18925724ac1298dc882d705ac130806b000e000469443178a0a03bc676831701a934a60778d28862f0c5c70f4dbd893a017c6f484b9241a359a6a8ce391bde393c8b382fb25d63902694c8e701a933f61a7931e969b12a409648df832e066471148db800e4d120b5c16b04c600041908337239a001c46d80ef19da059406a8dd71c32023c46f85d71b8d236e0b5800702ca3864131800106420cdc8e688db1c1e459c0778e1101aa023c46f85d71bc5236e0b5826300020c8419b91cd000e197432a839b059638642d5858b11b63702252c00104c60c8419b8d9e85f34814060416b82d603bc003800102ca141417c8e1d00da459c70f831701aa097c67e4317811e4c6446f42f98a0a14346e8416b800e00043308655032e05ac17c854902ca153c18b83ad22ce485c17192d90016129493382c7163912966a887171b5e1fec97743ad8002152400381610d6e4674048840d236a451c2ae8445030a38a471b83cb13010c5e0008549000e05841cd8441233a02442068ced228e1574222825f1c5a4bdc5a642f982ca4c847278441087a0c5c896416b832e021402f816b02ca1cdc06087070fd61e2438d82f9249648a40b58197010a017c000800702ca1cdc06087070fd61e2438d82f924961c0c3fd872d0dd615242a7854d093a198432a803b1b7a485c1718d61001606da17cc0010a9a12742a4805f1aa2157425283ac82d7001c000816b01de2e2447188e701aa0bec979416b832e021402f81650e6e030438487db0f7e1c143fe87970e061fec3758007240e05ac9a29167073601b40cb80850002488417c927904be34a2910cdef065303bc8f742f980da065c0b280070002197432a854111ce14f424e854f01de035412f82f907864c8a17cc54f000e021432a86b318620ca4201841107b2116c6f6917509a2332a0b5c197010a017c06087050ffa1c9400382f905f605aa903c0070002197432a85ab225a0b6c9034dd98a82330c24f83a51bb230c41f68ddca40f001c9a282f88a1b197432a839b0a1948063fe8796a3df023c12f80d4a3d70244206512d8cba195471e85ab19862e2466388e30c0a0bec6648de904be44b28d3c05f01821c0c3fd86eb00f200148d7512d811e086414dc29b01a933f68968de48da3374416d85048c07371c18a8d2e875b0e6c1d383ad068e0d3c8d9924f1c8914362d582db8b16330a139cd37062a3792013c197000e021400b834f02da0bec1164007800209cc00380d701be038406c8da11b3a349c131832101160cdc939400780021acc301800724ea09b490040078c06009c000854900de098400391ef064a0b6c2ae815c800f09d4003860304c2469c000850d04e64a5467e4603800e009c00085490a9e153424e81612596180c90392d11c9215743689167242e495491092a723d64c9490a92d901ee0c3c2a882bf0e2e0c743fd832725df1cb40db51eb810a017c06087030e0e1fec3f586eb0e364bbc134930503fe47ac03a8d67000604b2982cd6901ee1542977c00124f91b4632a865f1baa36946fe84c1031a1b4470752d1a40e009c000854d0cc219541318321064a0cdc8c45207a596180c00382731c3a481c8b39294a59709cc282816524ea4ad6282928784e2000419086b324fa0d1293ac02704e600042a68549000e153c24e8e1d1b42485c0c68d6d01ee15448fdc7170ff6475a67ed1fb19f9481e39b8cfd800e009c000854d093a09cc042805f1c3a485c6b680f7032a27ee06092070259001e01380010a9a12742a48273010a017c67e89fb24ea141400684411bf24a1c6d082510792063406087030e0e) (ReplayFast.packedGroup 6 0x21c990871d0fb61c2447380c08653001c0008d8b10e201b4194440d8c0a28ea164c1650e6e001c000805f0a82153424e88db07ea0244206840f082200dc01a834706ae0c7c6c48d951afe46dc02183c708820ebc3c287870f1a1fec3fe87c10efa1b4c3a1837506e64b1c00392c50bca159c678805f0d3e47dc6c081c3244e49c400d81fd05920b0423287cc91b700042a0854d093a15241cd81650e6e195432f88db234627e627584c091b70e6c8ce800700be36546bf8d8d0b160d3c1d78d7d0f1a06ec0fe87c10e8607a22a0c65502ca19741cd85ab0e6e001c000805f003215041fa8091081e00d41a38357063e36246ca91b7078e11041d488fb0f121fac38380c101b246d469245418caa059432e839b0b561cdc00392c50002198432f919d11b6468c0f382e3098a097c1dc808712ca175c9278e410a8235ca4b2c08d000205dc07891a3000e00646bc8ca71bbe0b1c93188e781be36ba46dc6550cba0e6c2d58007000236546bf887101de162c047825f11f203520f3c6b703cd21c6003932a8df3359c9618d9a8da3001c96280011b2a33b49444541895232da1dcc6550cba0e6c2d58401077114f602f8d79089a377a252c19b1af235cc227c5d71acd1136163812a880337cc2c58dc68773371c6b382c716550c5e12c8dc683cf02348e781770052040406a80e7031105ae1d380d7a3b61baa039c0070002361c6f2808d243605da00cc19b033e35d48d18d90800f006406f80e11b3a001c00c80df0949001e00c80e1000e035c714800702d6079c000807304c201ac18b407381ae001c00c80d902d6079c69b8505236a387c2eb83ad145a035c0b58505000e006406c8d37236a387c2eb8073185e0f6c71243ad9ba2141432e86550b5638742c58cc083cf236c06bc007003203840b580d726b6378404592bd240e37f4517801901c2001c03981e71861035e00080070032036413980d7052301ac1308d2881af006406c860302d61134000800701ae1434896806d11ce035412f8a2f0032001c0398c3107b637c20f3c3db1c0905ae0b28019004f038406f8d9c8033001c0b58019004e0a4470c800d03b6079c9334291804e05ac94341eb9bfe10ec7014027800e009c9a281ea840f0cb459d41eb803207ac99092950a0a388c8b38441075907ae0138019000207ac035887b04de1be41038e1d0872387a103c61b00021be400382fb26a62e1443883f901aa113c5ad41eba41a009c00c80bd017e000402f81eb040e370c6e88e231c3a07fc2a684b9093a35b407b85510e2e1c743fd87db0dd61d0403a92270086161469e420783d64834013816b000e000433086550d660bec103834300162cec171832d242e3692103c207000e009c17d920d1bb607fc4fc42078032483493281ff004e0bec00389f883d748340138019000e058400086b7087210fc0f58e231c3e152404891b5228e10342ae8445030a38b44c041eb803210fc21c816b000e0bec0f58dfb080107ae10186b51c8246d41218d45044a295a005c00b17cd009e00c816b000e1acc013932103b60794220843d080e0eb41a1932522ce4c0470f41e58d6614146f9808f257a377c1a18daf03fe0cb450341dba42a381a013c01902d600042c38de5004e49e41fa843b040e37ba013c43f03ca25946f7401982d6001c1dc8019004e00349538a2e804f00640008271064a464401382d51c2d009e00c81eb0772009c1258001003205b61388325057e0c84193805f03fe469439d87fb0eae0a44310861a804f000400c816b232247346f84019877205ac003808500be076c00c92dd2332030438287fd0e4a1e5c013816d0a7a4d142828e1d22ce387c98f801702d114f60b6802703b6021402f83b902d6006496e919901821c143fe87970e061fec37b80070a7a141467e8e1f012246d467a8d368a7b236c0b6c02703b6021402f83b902d6006496e919901821c243ed87bf0e0e1fac38d8de51bc605b46f4853d1be201ac1ed8599077d14f6003849d1b7a15046a8416d80324b746f281db077205ac8cc800700021acc0b6831980160d0c5f3416da5ba021415f82d91ab6359c2a680f70631009e0ed808500be0ee40b5801925ba466406087050ffa1d24392826f004e05b430f85951c4905b6137806b000e021400082fb10e205b400a820f044a187c06a859501d2351a013c26f25ba187c2ca8df08033076c1dc8007010a017c00c873701821c0c38287070ff61ff43f586eb0e4a1d243cb873f004e14f43688e1d1ba214148b381ff1c3e489c98f8585069634f68a78e1a8da3001c39b81db010a0bec5c2816d002a083c1128d3d0da247646ef46d183b6021400382fb02da000c02f81ff00e914f601381db010a017c00c873701821c2c3e087dd0e121f6c3df87070fd61c6c0b5800700021acc35a86d11bbe37546e3922900da376c10585410a7a032424e854f25951b461dc800703cf07fc517402783b6021402f80190e6e030438387eb0e7e0ee401381e705f6374428281ff0b16489a0f3c0071711009e32a80190cba0e6c2d580070da2001c00c86550cba0e6c2d581db010a017c39b80c10e121f6c3df87070fd61e240138ddf249637646ed4027800e05ac00c86550cba0e6c2d581db010a017c39b80c10e0e1fac39f87030ff61d5c1dc800103fe009c047820b019246e4310919f0522)) (q (ReplayFast.packedGroup 6 0xb04060932107723902160c06b00be1c0c38387fb0fd61bac38d82c083db01ec0f292dd10e202340008177020203c401a8071004e468c98681eb00be01bc04481ed0182467421d843d1c9e0ee62a684b102ad07b600392c525ba0be4035805f0e061c1c3fd87eb0dd61c6c0f685d71bd2354c01f82c180ee4ce409641ed8e0e1fac38d87030ff61bac035805f1aba38f401f8077025a0f0c24e8e510b320ef20f2c1eb00f601c439b82c123461f34038807b03d61cdc160802723460794473921283cb01ec39b807103d60b0400392c50772080c0f681db087a0ffc0f241eda5220224046800102ee03c401391a300be030438187070ff61fac375871b0a7a11340f6932f250a01d20f6c08900be030438387eb0e7e1c0c3fd8757043e001c96281ff051a18148d781ed0376113e1638d62889b017c6b4844d1b910ee6046800102ee040407880350052468c3be88db0a810b0600380011b2a360c6c68d8b1afe022421e82c10336006490b8d5e8583038402f80c10e061fec37580e1000e4b846be41eb80f601c400392c503d64b7443891a3004e1294438808d000205dc080930d0736467402f82c1077237ac6ac8087007e030438187fb0dd601dc3ac854887730234000817701e2468c9868007258a017c04482f901821c1c3f5871b23e2153218cc32d03610b06438808d000205dc07891a30736467400392c500be0b0404480c10e0e1fac38d82f90632175c653812c8633017c5a68dee85f3113c6bc42c180be37ac6b98e41010e12a44fd42239bfe37842eb8e0683d701ec03881eb23461f34038807b03d6000432a91a30736197c2ca807b0e6e01c40f5808d2346009c000817701e20e6c8ce805f0632030438387eb0e361e1403d80710e6e07ac8d18319011a00040bb80f10cc2195417180270736467411182c12522087c17c43198cbe19541cd84c50cba16ac0448e451ae6390492784a911a10be60ff839b0caa19742d5805f12ca46842c58b9906160be2160cdff260635a4724808924c5088e0f591a3004e0e6c8ce805f0e820ee42a08dff010e070c927935483d70e6c32a865d0b56001c6ca8d7f0b16001c9288d8280f7001c000807b03d601ac137887b1b1602348e7817701aa04042e841eb80f601c411191a30f9a01c403d8223011a468c00091cf004e05dc0148101140e09ac078862300be07ac2a6849d0582371c6b28dd7010e04b438e87db0e120c6406042c1800207ac2a4807100f6088c04691a3004e05dc01480350c460b0430c8a3b03fe140c5174a3b9bfa140e22883ba858300040f5854d093a01c403d8223011a468c8e7802702ee00a40808a0704d603c4311805f0b0a0b040ff8503244e021c0e1874319f61f0438f83191ae628b616381348633198432a82e300e2001c96286b307fe0c62160c07124f507ae038807b044602348d1800102ee00a401a81eb1baa4cfc51641eb80e201ec111808d234600048e7802702ee00a40808a0704d603c401a862303d607fc2818a2f145a0b044ff8d72945f27fc6b84a2d8caa197c1dd83c107b212fa160c1c3010e017c2c28cfb244e10ec3a18d750f820b1c90141eb80e237fc6fe93031ad207ac0449263058212741e04a07800227e62e880d48bb32e7c6b845d18d6e281a281c9ff1acd0b066f081eb038633ea111c623000e00046c18d8d1b1635fc07081ff0446153425c8d5f033627fa111c0070002161c6c081c3258a17442ec80891b0607fc0708cf100be1a7c00c8d91241e46bc0608cfb0e0e18643f586210e7e467c8d28223041219e41608b890a16140c89d407b80021adc03d808d239e05dc014810113f209bc06a8a0781d206224fcc07b23461f3403880270c46389c13587411bfe239e6eb8b9f1ae51f360cd81911ac11d061a784390112188c046800102ee03c48d1805f01821c0c38287070ff61ff43f586eb0da61c6c39f86d10e821e166b2926102591d06046800102ee040407891a300be070c00d803f1aaa352c0ff82c723491b46046800102ee04046f08d530db2371a2cac54d13f2152203dc0071b1a01ec164c26f0c3e16546c9407b869e10e403880071b0603840008d7f03fe0b242a4807b0aba363a03dc0010a9a127402f83c9074e1e143fd86eb00f50b260038d7f03fe389c1358d81038610e4044824f01c2017c00c91af026338c46c94073a68646646f04071800e4b1400081650262361c282808d02ee00d4038813100e6097c6f2413182ca000409892dd04c2079c3684131800e000416481310122459c194c40f1b1600d40bb41318592059439b8007258a000402f86610caa0ca404691a302ee079c1718029006a03c4080825f0f9a153424e88db11ce175c6eb8e351ae635640e184b1058e00fc71f81310e2e1c743fd87db0e1e1d0408681ef08fa161471583bb07ae390a473d1a31bd6359c0cd877c91b700042a6805f1af235746f98ddf1c7a066c163803f038612c429e8e4b0e2e1c743fd87db0e1e1d0408681ef08fa161471983bb07ae39423e6c25f011a00040bb80f12346001c962805f003215043be92791bae35cc0e182c715ae04ac104871d14961f6c14a8741165e18140f7477d811a00040bb80f12346001c962805f011210f42eb8dc71ace0b1c095871d0fb61c2406080df1b3515060038019011a00040bb80f12346017c6f98e4f0a7a) (q (ReplayFast.packedGroup 6 0x237c6b68071a42e0b2a013d1f700021ad4038816503d6009c03d806d0582344c70f850501d6175c1ee807f009e48d41228db91a6e08a449843298002344c1cd806d1a720f7403f9235137d0b06330865505c60bec1608dd710f235ca160c6610caa0b8c19482c1058e4cec6bc43b98a1e47a41638dda86530bec42f8acd15aa143c17c85d701ee393c2a6849d1b7604d203dc02702ca07ac32a80710002197c03d8d131c3e14142eb83ad0a1e388c7048153062f13042a6407b8caa059432e85ab004e07ac330807105c60bec03d8dd71ae6391492782c715a501ee013816503d601c403d86550cbe165216ac2c71ae235e417c844885834cec6ef41318002342c68192331a41009e0b281eb0cc2195403882e3004e00046868de51bd6371c6b38df300ce03ac163843d00f20e6c098854d093a00ec1ee8d9b01b634cc0f6c04f00fd04c63b78b1c80f3197432a8de90b561004595407180e205940f581ed242e0e6c098802700f2387c69c85050bae48e44df4079a42e0e6c0f591f705824cec6eb8da7080e018c99093450b9a0f74060807901b6350a160d21707360c349a241ed8caa19742d581310d6e07b470f8dd11c3a14142c585d7246e274a0f6c2fb1c9a0bec32a865d0b5603ac034816b1ca2175c5cb925d1bb901ee17d8a0d00f6393a0f5d327257d05b60a38e1082d719041f885c3231e01fa098c0010cba19546858d131a32348417d85d7170a454490b85ab0892345a057c1471c2901ee17d850f171101c66f581651be610f46e38063000234340758d81004e47dc35b865d0caa366c03880c101b634cc045804f00f20fc41ee85a324ba4c3c6f78549088a48dc0524079809e03ac034807e80e337cc21e8dc700c61c1c3f5878900e2485c2a68de9093a0d3c20083ae80e31c143fe87251be610f40008d0d01d6371c6f7850f02d2143400b9346804f009c12a82531ba1009e18b8de4800f143c70a400180e2001c000826d064a0b54945807103da001e000807b012207ac03d809100e2001c0138d8104d24bd2013c079000e360c6bf81ff00f6459c1fa8071258a197432a80271c3216ac8db91f913c646d48ee4027804e02bc05d8071000205b203dc071000201ec04681770066486403d91a300e204c40b58e1883cf1f6c38a416b804e001c962926b0bae49fa098c07100f24a1a03dc079004e02bc05d8071000e000402f8d7f1b0607fc03d808f235a09a410e821f06420c940dc91e480f7001c01380af017601c4000887102da3602013c071000201ec013813102d638ec006416b80f6009c09881e7000201ec038802702d604c2013c07100023524013413180f6024400081eb00f601e48b38071000e017c32e86551afe362c6c181ff049a04c470c85ab0882162c94e884324ed01ee038807b000209b419282d506421acc160834503cf0004038826d03cd0b06038807b03db00040b5c26d064a0b540038d8480f701c4330865500f605ac8d1802703cb4b34949833705c105ae06f80071af501ee03880010cc2195403d824906420c9419382bf02d602348d1817705c200cc0788337043a24ac37c416b80e200041248321000e35fc126929b1b0501ee038800100f602340bb8033243205ac03c8071000e4b1402f806f03ca38641118441087a499c307860724f207fc500820922c9079603d808d000205dc01491cf00e24a0c13889f882d701ec038816b04d2079404380891bd5079600392c500f201c403d816b04d209c41118e1900be030438187fb0dd61b442eb93511bad05ae046800102ee03c401991a300e2017c1908325043a0c9c15f86f9010e030438187070ff61fac396871b036204ac6b0407b80f201c418480071b0636346bf807b087a4ad203dc1ff000e363404480710002017c06092770e0e21c46c087eb04e21cfc924832480f301c400380010cc219541318321064a0cdc95482e080e3001c00080791b0e02340bb8035254a001c03c92ab1b0e0234000817701e200a40198071004e4b14044807b1ba24b746f280730bae141413781ed02d6017c0f280c083db10e443d8e1c83cb017c38387eb0e364a5c095407b800e01e4955807b02d7063c6d0407b80e201e46fc80072556361c046800102ee04046ab80270db21bac3fd87170e06093404480f100be0304096843b093a1534711407980e2001c000807b00f24b740398e3b02d606443e691a31af505ae8b38091000e00041948091000205ac0f580070002017c6c18d5f23ee3654070844101821c1c3f5878923660d1c1ab8d89078e0e9c24e84a90a9a36420b5c00700be468c6c191f71b2a038422080c10e061fec37591b306ae4bc203cc07b22ce01c4003800100be079405780bd003215348d987cd093a0d1c1ab91a3096636246c18d8b1afe38b402181ff02d601e20f2c0710c4601ec8b383f5000e07949098d8b1baa03848d185d883cb01c403d8091000207940f5c177006a103a0f2c62302620fd4003805f1b2a360c6bf91b7088203840ff91b306ae36241e391a70dc200440f44131a2ce001c000805f260e46cc01a8357063e36246c18d8b1afe360402183c701c207fc03c86eb0ff61cec098922680f7001c962807b03ca4b7443891a3094a01ec0f292dd10e202340008177020203c401a8071004e468c98681eb00be01bc0f68e351ae635646f5803f010e) (ReplayFast.packedGroup 6 0x101a09cc0011a16341c92b926d00c60cb48b1412f8b0a06e401b802b0046188c0cb80010cba19546878dc91ad24c0c1dc806301ee07bc2d38743228a1f0424e871f025d02be06386b3068600dc01580230c46065c042865d0caa06b409e80af0772169c09c9144815f000468e843b015d04f606380370056008c000865d0caa343c70183b90a1e169c005813d228902be0008d0b1a0e495c9368063065a4682038c019050a01c40008d1901a6186c30f80c7019e1acc1a18da7075a083c7214071850a034c30d861f018e033c00c86610cba1954359834300e206a417180af02da0bec10a804f041e101e2d3840187ba01fa10ac0011a16343c6838d03065a0b1c563420f809e0ee20b6c0d30c3618b46f840af8d6600641a186610caa0a14069861f0c3601c40d482e3001616143118197010a1adc35a8243030a18b46f882fb015e05b46cc91ff1a5d05b603181c302da07bc1638d7682db070c03187430e7e1f043f5870b0e96085410783ff044a4a0406040af8cc219541718dc9260624da038c6b300320d0c0b680af1bb6143c03843b98b6a01fa142c019050a37ac17d8dff0d660d0c6d3832d168d0eb66f58dff0d6a4c52142c0190c46065c04286b306860a146e38dc91b320bec19680e310da2d0459d83ff0a1e03046ed82dd8e0615243fd854f25dd0a1635980190686188c03180af0a9215342a7855d093a0b7407483ad05f61024207804f077211246d48407080211341428a00889b2d041fe8b35085a112c2228da30c322ccc1e28dad0b263692203c6610caa10e41ff84071b4910060e182fb00c6065c04280c100761c142008d608893019c1968b4107fa2cd4222807e881f15740008d071a36495c1968b4116760ff41ff8b35007610b42228d031a2a2ccc90b83c51a2d102600c8063015e188c35983430a92153c16e83ad0002343c6fa92ff028e35a2203cb41242e0b8c95044018ffa1d2410783bd843e491a1d6c5490aba153c2a686b30686188c6f08d9b1bda0cb407183b9075a2d041fe83ff166a162421684451bd2379c1e28b328773198432a800b02760b8a1d6c197010a198432a81b50e661f6c38480c107fe1b7c94c921705c50b7603186b7030a0b7417d896285bb065c0428de11a66366c06e832d05ab06d44ba896d0e660ffc65c42c18e120302057c0630d6600641a18623032e02140b6820705820bec16580710a1e36ac19680e316820ffc06087090fb61db418880af077101c635983430cc2195403842cb8cc2195470182738a1e01c6038827300150b0604986b3068637846cd8409260109ce0a382e2840f1adc35a8243030a081c17d82730582143c6d591ff1a890b0659d8a57065a089469342739c06143c4ac42079bc2366c6f7832d0a1e25b20b6c0011a1a343c683915105f6081a038c6610caa1acc16e833f0015006600c80cb01a6062c0388d871b1a35fc044806304b205940f58d95062a086410e843d1afa349410f8023008e04c401380db1af504c60008d050826452c6c440718032034c06580010cba195403881311a2605940b68de5043a00dc16a416d8262059494a85050e6e00646e892a31c3e000468980710316031c06785d702da06b492c83dd03da018c0428d3701b6030438287fd0e9208441148db882db031c0d48328826301c400c80d3019600043308655026234646eb816d05c635cc163931d1bd608741608e4282db04c4000816d1a3104c60b2873700e2006406980cb0d6e198432e865505960b8c0988315043a061401b82d5010a00046858d031a42341c6848cff00c60b1c21e804701b6252c92083fd128504c600c86610caa0b2c171816500e2031c067813107ba07b4139430d8bae4bea139c6610caa0b8c35b8185061a0bec1398ddf1af20b1c49b430d9b8e359c163894c85ab0b042d1914885970594038839b0032034c06581a900f20f7491c82cb004608740b542cb818e033c03f416b82d60bec9a2830d04e7175c4af416ba62237ba03cc0010d6e454468e93451a1a0c540c2931080e3021400c818b24560b2c8ce873700e2387c6e885051c3a4a8c1a7858b00f235b407b816b0bae09cc6dc804700361b4c3fe87050f0e030490f80db180505ae32a8dd10596141470e858b0002344c32e85ab0d6e274c704807b829a060a03ccdd10596141470e858b0caa19742d586b7025236cc28783ad0bae379418a8185137901c603882cb1c8a493c32a865d0b561adc72682fb1bd6275418a818480e3006416586550cba16ac9158085018e034c06780cb0d6e198403d82e3077a01e41018315043208740c2821f03720b540b58dd51aca36643018db1069e03dc02380db003601c404a416b80020b1c681816b1aed0b5600082d51a1605ac6ee42d592920b540b5925c85ab000468b858b129101e632a865d0b5604c403c816b05aa37721dec6550cba16ac0008d2102d6394203dc65500320b2c33086b3035201ec0a382dd0682001c00542d5858e0b5417d8d6680f301e416dc2fb232d04c60008d0d05f604c2160c0eb0056008c0b1c3e300fd006600c808f1c5d01ee32a865d0b5600046858d211a2e454416d4071a66e1bea013d23f0131006632e8655004e00640f58197032a237c70f8dd11bca14146b692170bae16ac70e83ad0b16058c5cb401980f6361c0cd801900e2357a03dc197032a)))) (q (q (ReplayFast.packedGroup 6 0x81c049808b01aa06b409b800b0a1e0fec6d58e3926820cb40718065077a47f201dd2dd0002343c057826f0c3618b468f402f803200040b2802f1a2647b401d402f82ca0064000802f1a32384c01d402f82ca01e400c826100d6197432a865f00f603ac056803b0c8216840f98023005e01fc6e083ef08a2086201dc0eb04c24b7435986b5054e0a8c1a0803b048902b607586b70d6a0f7403f801f004a013c0298dc1228a10dc2a1845680f74b740008d212676343203cc01925ba47dc00086550cbe237c03c8d131c3e37946d08e2301d610ec28781650a0a48bc2eb88dd0652387467e87970ffa1c1406080db0daa052471084bb093e32a203cc01904c24b7400080791a3222140a38e1080f3237c00c826125ba47dc0b2930d00f203ac03d829f043e05ac0dc813d015a04e47278def0bae0bec0978213057e0b643a581f91ae904e696e81390373385428793451bc505ae21d843d1c9d04f696e930d11be47dc09c8e4f1bde175c17d88770f32084a09cc50f00160b640d6829080f703ac13092dd00d61adc32e86550d661ad41a0803b030a09140b582a3073619042d082eb03ed00ee075826100d6197432a804f00fe0bac1f883dd0b4207da00cc03b1afe018c6c680890032361c3118d83257e1acc1a18d7b03220cb4071813903d63654047843d01821c0c3fd875700f64684999821f0c0a086c0dc91ae8273361c6bf92bf02720ffc980413981c60644044813d0c4201ec09c413d81c6064403180c10e121f6c3b687030ff61d5c196933323fa087c09e8d81011e44e209ecd930002341403392bf041208941898b431a4a0784072820f167d04e6031861b0c3209ac2c2929c80f707ec6be403b8076006470f80851b42063409c92951c4a38246fc8da101c63744031824d01821c143fe87490a0a0004689806701da0fc403d807f1bca007c09e407b849a000468986b70386175c108821f044a34dc03d923a827b03b403386b507e201fc011804f048e086a09cce091bf236840718dd1049a018c09c820b1b7206ec09e84391c3a085431082c30196034c30f858503d21cec3fd8757051a087c1109274827b36e40dd820b01c606341268063010a46bc305813c859709ac30f42c381c606342a4854d242e153c24e8d6d01ee47ec0964215831a018c30d861901a616142a6921703d212746b6874301ee1f0438f812c827b3794071818d049a018c04280c1027a0852142c549043315140d484c0842b038c12680631b6e082e0fd8db8827b1c1c3f5873f0e061fec39680e3031a188409e861b01a6085209ccda1031a1acc1a180011a260214711843b0a1e04e4135820b028f051c0d641399bf2038c031824d01821c1c3f5873f1bca04e409e822d1bca1ad45c38cc504120904553413d849a018c31082870c32161491341399bca1ad459d8be504120904536412f85f60c32038c605198500ee03880190c46198432a86b3068600ec0978dd71bfe369c031832d01c604f472081a905c60b546b9412f8076034c06586b300320d0c03886610caa04bc29981a905c60a1410c8139058636646ce8d611b2e0b1c0fd89f08587087c330865505c6002c28485110c46065c042869f05960cb4071929f07fe0b6c2e985cb05ba33cc6b28ae505860bdc5a342dd80c646840fd844f15c90b6e6ef8dc500c607ec8d042cb8cc21954171800b0a22372467b930315ca0cac950913d129a028458142858cc2195417186b30686188c14282cb1b32366c6d78d61058e0b6a165c00b032e021419680e3253e0ffc17c806101821c243ed876d0596175c6e382d5858e2b92165c1971bbe37cc1638310850b088c96f92fa825f1acc00c8343000204bc1658d0e84e72cec5a0850f0bae393a01dc6b300320d0c0388623032e0214000803b1a32375c6ff8e451b4e018c19680e3027a39040ed80930a9205b439987db0e12462c06041db8d6e06144bc413d9b4e065c042932123a500ee3598019068601c4000813d025e00ec0ed8d0700ce013c0728d9f0a92153420080011a0e13ac32a865f028e13020edc623032e021419680e303b6377c933854902da1ccc3ed87090182018491592171ac9076e071832d032e021403181db087a0b74060421582da15220edc06301c60cb40cb80850a92153424e816d0e621ccc3f587db0e361c24060843910c203dc516416d8a9e06da01dc623032e021435b81850a9215342a7849d02da36646d793251a4e018c06e80c100761c1c6b087eb242e1e249118da482db065c042832d01c6207416a412f8d6600641a1807102da076c1398215025e376a139c6b30686198432a82731b550856072804f0d660d0c10a86b3068604bc19680670802197432a85ab1c72162c5fd4215a65a393a0edc0011a0e4544980416d8d660d0c35b81850eb61adc0c293111b5504f635983430c4600046878dc91b3a076c7038067025e380c09e804f01ca15242a684eb0802195432f84c10002343c0a38df4827b018c0cb80851a6a036c06087070fd61e242a6849d007635a490b92248273023c35a8247043104be330865504e502be0008d211a1a341c2eb82fb1ba501c6038826b011e08740dc8019015e375c6ff8dbf1b4e018c0fd832d01c6458c2c340af803201c4047826b043208740dc802b0046087c32e86550b0e031c30f861b015e06a409781390772) (q (ReplayFast.packedGroup 6 0x33fc07b804701b602540b486f7005f1fec39140218016098c19b8321004206ac01785d702ca3862017c6b70d6636046cd8def0a1e054c0a685651bda060c2a989b88043000409740198016098c19b832103560b5c6af91e90042006466340218002002c16b8d0304c60cdc19081ab1abe47a467780cb04ea0c2435b869f062a4b1c0c28d23004603c44b6895913220c0c20b8415228100660b282f8801701ec7088019005e01ec09e81610cc219548d182df05ea1acc19f80af1c1202b400592dd00e5002e00c802f00f604f4057802102c2198432a91a305be0bd4359833f011a1adc35a800b07fe02b496e803b063e05d406381a50482029c0c4814f0372051c6cf403b8042019c8d1865d0caa00cc08081f103ea0564064826f00fe0fcc01d40af80320084033807b234602bc063807f01e24a340b640f18d6e1ad48a58436815f0064010806700f6468c04686b7239e05dc080818902b2039405740c1810603741158047012901ee017801902c2000403d92dd00e603c49558d131c3e36846fc8061031e053404480e31aae03cc0a98e210182069471181db02d5030600c8161255636840178df901c6387c04480011a2600840c7806125ba01cc035808d0d6e473c0c480e500fe452c1ee83c303a6386c70e80c10696128c71b870c81e31acc01783430032468c00086b70caa197c0788d191bfe369c6b9814d01c60cb40a98e3f026e06947208565097e12842a98bd8826f38fc8d18d731ab203cc0308da724fe06c439887eb0e3604b424e84a10a9a3902078c02f00f64b74039806b0d660d0c00c8137004205340a981b900c2066c07880c7034a01fc1e181db028e353c6d48dab01e612840f541478caa468c32f84bf0d661adc2b2819b028e038c196817283b710ec9a0417380c202248e941479c02051c70140f1803200bc359834325ba01cc09b81b903360184010806b011a1adc8e78177031203c4072807f0786074c0b981db03d704b438e87db0f16452c1ee8da31b4a0d2c1d341db9b521274250854d1b55074e03580d504de0f748ce4173803200bc359834325ba01cc09b81b903360184044817300d6006401086b7239e0624072807f011a00bc96e91a30caa197c70081d304464abc701854d07ba13020e9c06b04de03520dcc089005e4b7403986b3068600648d18d611ad20cb40e981b908724b6443d8d7083a74b7403288991ae221ec17c41378112468c0008d0f24ae340c683806103360cb409b8d0101e6074c0d28d1d0876030438187070ff61fac396871b036e04ac09682bf0a6a002a0e9c0012346340c030808903621cc439987eb0fb61c6c384812d0182127421d854d1a3904de0008d0d1a1e1ad49468cff0486089453d407b805e00648d18161000201e409b92ab1a26387c6e88da11bf2063c010814d0112038c1268d5701e6054c710807b239e06947118dc302d712844fd407b8d6e000468980670312039403d807e826f006401791a30cc2195417186b3068604dc0b541b9a34635846b4819102e7038c19691d282d7468c0008d0b1a1e340c68382c7065a49b44f5413981e604aa017c02f25ba01ac00c91a302c2198432a86b30d6a05ac1a082df02e60bd495d82450272008c94680e700fe05b61f7815882d700bc130806b0032468c0b0865d0caa197c17382f5257607dc0118033006e0c7c06381a5027201fc0a984bf228a05941f885a0828f154c2508cb4827300bc96e8138827b0004688413980023464097cd0d0bae0594690402f803200bc70f80011a26023435b812f062a097c10e803302ea06240a68e08825f05848d186610caa0b8c17a8de50bae059428240ad815a002a017c0192346198432a82e3005e0084075806702c20bd404686b700fe04e418a825f043a00cc0ba8189256e053400582a7088e04ba09cc0192346198432a82e3005e019c075802100fe023432e865f0272074c8a583dd07de05641b18101007100860288020827300bc3308137829a0aea010c08d0d6e0082097ce11015b0ff46b58b03058e373a03cc06100c63592017c16105ea468c0008d0b1a32341c681806304b202240c882c702ca348421e85d71a1a4a4418a821f1a1233fc06d8047004e0ff458e401980324b7401782c903d500ee1f085a0805f006496e806b00021ad4017803b1a26387c6fc8de500f214142eb80ed015a01fc02792350482494c49840ad8002344c03dc3f11c4901e6137822d0c3500ee359802f0686006496e803b1bfe369c6f5832d126500ee359802f06860064035803b00f203b403d82fb015a100400c802f0d660d0c01d807900f604bc045803b05f602b407692dd00d61adc32a86b50cbe01fc1f781370482029c91d8445030615140a084c0826f0bec1398b9d0446175c1968dae825f4b7417d8a0d0d6a090c7038daf24a6218a03dc0ed0d660d0c96e807300d637846f98d9b065a01ec1ee81ed03b501ee96e8de11b360cb49948def01c610f4076819723ee01ac32a865f1bd2019406087030ff61cb403d804f02da15142a481a9098202be1f7807e80f737846cd832d03b501e600c802f0d660d0c01d92dd00d609bc43d861b0c5a01e46f882fb00f602b635b86b5009e48d4029843712b2257c1fe895280f703b432a865f00fe0fbc228828480f309bc30d862101da21ec0cb86b306864b7403991f700d6) (ReplayFast.packedGroup 6 0x1e662b7856d00711e5e26b84810212062214dc29505351dee28e877a8eeb1dd41994795824a0aea3c9ce470d111e461df87ba8f1b0224041841a8f130224043877e8f0b1fc43ec477f8ace14223bec6cb0d7d1dee23184a68ef3018c3c6922d23621dc6918801103d11dbe044843d081d0b762c683c105b91b560d886d501291db602b80a48ed314ac0c443a980860f1c1d480d700ed1d6e3ac90b9079642ba3acc3c7079242ca3abc04f01491d560d0810302dd1c2630084368673098c14f82a306721c223a9c0950daa06ca3a4c10502dd0fae075805307d51d0e0cd82c702551d061aa84b922b116762b186be8b2b0fb42ca459b8b361674334473f8116061a39dc52f0d7d1ce61ae835b0cd11cde8e2812a8bb708f42ed473386761afa392c33704c61c6a391c2b1056d1c7615186c906811c6e07793168e2f01dc38ad2d3012d1c4e31f86be8e1b099414f470b8c8618ec35f47098bf21afa383c069034e0352382c16723521c9a381c2a70df317ec12246e38c861afa36ec2630db91b860d580f08dbf0d241d346dd8356370236dc0ff027d1b660d3806901e11b5e0d980970dab493439740af807a02ba369c4150df51b461f484568c33186408545cba43a105490485cb00ed17360718045044a1732367c03d00e91ac609691c503dd1a7e31e86370d7d1a3e06480c706411a2e37580708ca703a40bf842f0149188e025810a8c3347d43874615881e475a307c47d0219182e09692fd02d1180e19f86148bbf0d5400c45dd857e498a2edc431014d176613883208bab03dc0c686fb0dfa4824189812b03620afc193831a8ba703a421680a68ba30d541ca45cd812a4b0410845cb821a132c096459984e20c8a2cac6930b8d16260cc91c8804f020c013458780c646ba2bbc0db248115d6036915c8aa3021c96745418876487a29ec0f525cd04e60c781388773019c1dc451780da370228ac18f0aa10c3e0c7830e8a27020c2ea451184a64912286c00122a101d602f807480ef017c03b45098d42177a282c6a10bb9140e35085da89cb1a8c2894167810a059a04cc08301310846043821082d302140b443ab80ca0eaa1d4c065075102560418094880b022420243a780ca0e9a1d7c065075d07be03181ee83d3018c0f4413580c204d2096c061025904ce03081328257018409544038112100a04bc083012d120e3378482890f19bc24344858cde1212240c66f090112fe335868a85fb1a9417e44a78d46145a180c6a506010bfe35282fe894b19ac347447f8cde11fa235c66d0ae9113e3368576889b1fcc3e842f790060bda224c8030f41105e401875285ab1fac16a44158fd61c4a207c7fb1b690b0e3fd82c288131fec3ca44078ef61de2200c77b0ed10ffe3e587c887f71f2c3d743f38f961e921f0c7cb0f250f063f187d4877f1f8c3d143bd8fc61e4216dc80d05b50b663b882d887771dc43ef43ad8ee21f0a19fc7c10fb90ca63ed87be862b1f6c3da43138fb61cca164c7fd05910c463fe877e861b1ff439c430990161ac217cc8090d610bde40086b085eb1ffc35842e3900e1ac216fc8050d610b763f4865285b71f9432942d98f4e11aa00dc6e300350b5e36d801a85ab1b5c00d42c98da6006a161c6cf003502be06f805f015d0a4607b806123cd0a362979182815b0634056428580d64aea139c6a30a2908b629784e484471b048ba421d80da451210dc0ed2285029e04580a683e301ac0f841f580d607d20f9c06b03e507de03581f68433023c10e4217811e085a10ac08f0435084e03683ba827f01a409f40a581160292051c08b014502a604580a880ff019c03f4171811a05c20b7c08d02dd05d60468174841f01b41df400787ea001a105c0010db9081e33e917683f30d648ac41ed800234820f5c0011a3907960008d1a83b7000468c41d38002345a0dcc0011a2905de0008d0e82e70004686416d8002342a0b5c0011a1105960008d0682c70004681414d800234020a3c00119fd04de0008d0482630004689412f8002347a078c27101a9032e2fe86be815f4b6c03a40ad810a03d40b3409b807e038497286d880f71f8c3aa407181c21b6201dc6cb2261008612780e3065a0a2a00cc06d0781001e00586610caa001c8d181e4800f1adc0038315030a275c0058019232646541318325063a001c8d682990c36032c96380230112062c0d381ab062a087c01d807b1c320084038403b800200ec68140218016098c00c832503564acc010407b8cba19542d181630b55001e03d92bf0016098c00c92b3198e002c19281ab000d01ee00580192566361400c800b00f64acc131831d1bc6175c70c861b05322e241048aa880f7002c131832503564acc0034021800e361200cc0210caa198400c82e10cc2050415c40798ee21e72038c0711991008609e8019857e1adc00c8021062a06144eb40218016098c19b8321018e033c06586b700420a9c03c804f00fe05340c18447014901e60058263066e0c84063829f0d6a0912010c00b04c60cdc19080c700020a9c3208d1e803300640058263066e0c840d580cb05ae495403c808906121adc0108315235a4b1c0c2821f004600ec078814d1a9a1c5c38d87fb0fd61bdc393807b1af6477c601407b843e022404d8d25026201ea04dc08901ee05a425383fd00f7036c04d403b8002341468391511a12))) (q (ReplayFast.packedGroup 6 0x211c25287f707fe155c28c869e9a1f0f0c67d83c702cf031422b845d0c8218f43bc806b1a1e3e1c7d88f9701c207fc0b38d131f55059e0358f870b16096c22080691ee6031422b841108ba188447c80d1019e0174014802b01120d3c0b385d71f22085c10f919f0d7e0654298816f1ef5344e210869e9a130f0c67d80c500da34247cf845d08ae0f1c7ce8fa31a1f10a434f4d0980d2019c0ae8d09078613e40368501091e343c688d0d9078e438a687c0c50786117403586411a1e341c1e38d109a1f019c03683c30ef22cbc0628457019e34342a590d69a1b1044036806b00d201741e3804320ee3fbc81b825b01be063c03a86eb0dda1dbc92690dd084a025c7aa4d09898e139c68483c7078633ec062845d08ae343468786411971344683a81ff214932e66548cb89a1f01ac83f90d903fe10a438590ac9a1b13e4685c847055220ea3a2c74500260eba684c06d198a4382683c06d00d641dc3cd864121c5341634f90e283bf020c01e80970df61bdc90e9209081e01d40ef812a93f316b434189f89a0712742a54d01805a00742fc85f7072533fe1a7840291bf065446f4cfd819e00a489f816e99f7033c033854903d51b4e04b86d3021933de12d824d1dde18bc76a4cf58a963aba679c04300ee0dd418886ec99e30a641a24cef819e152a467c8d30b66233a676c46108fd0b8634082e905c10ea61a483a89157225414388d2915322ac26484d5115122ae45584cb119916f606285bc949701b4034846d098116f62de8a4a9993448438d90be8cfb01b403480671e163a542518f0289f30bcc0338cc51dd613e4662806900da12f403590eb21c23fcc83e83c9094622a4664867d0d02233e467886503c220f2664d0eb00da43840348ff3094612f406886990d36088c36288d3112a1c6c41e8287215533160678548891b123435f48f9818a11742fc845689f313fc27888f90d26033c035854b20fa23e427c80cf0a961a4c0368779115f43842c590f289f323e434980cf09fe13e4278854b018a00b400e845d0b6616e445788c311de0e541b790d691f30bcc66480cf09e2152c27f88f919893326068806d00d619f434b85a90d82186a47cc8b111f20e9446b4cc580da4382661c1fb1dc133061639040997301ac0338ec520d608048284ca983fe07f482b4a578bfe1f5415b42e180d601a415882e093f301b403588638ad6169a3cdc06d00ce3b9c0ff90a68ef3031452b474f805a10842054745849a1de22c3c24d0b0d1cae1a483c5074d15464d784d1138511c6012802d006200dc23884968a230d5c20543bb84a2037491841cd839a07c20b3c4050c260cfc3cd400585f608940028167000600541dd40058e561ca43a786fd0aa2001404a43bb8496218a1b0c3610cd10a260ca80f70c150a0e072807e84fb02242eb81c304fa161c0f485110e8a0a0c1dd861284fb09f4108875124860eec97482890c2509f613f827d13f2184a5cbc5f1172d329e2378392985f0dbc601c56708d52e7e1739184972f0db42354b5b86de1f2a5a6c6bd030a060c02a80a6954f15ac5534117856a045c15d42438c0202841214b3b86ee0e1401c42358be60c1c0ea827b04692cbe86d8eef078e439256acec520ea0f1c83b4ad386ca125a554cfe320d60b1c8514aa78b6215ea51dca3b0af902be0c680ae94db19f434b4a578c5a1172525c5b908b913a627489329477199415b4a2f87f611fa516c5250f25288e2fb86be94230ff48934a0d85ee1fbc2524a078ad615f2500c08b011e17fc12249fb811602342978125030d138629384e10f7d185e30b89f9867e4ab24f8c66b257127ae2b3844e93c70ff427249d588c612024e9c5fb0485252633282ba9063252441849bd8cee0b4434486e98dd21fe24b2c03d00ee4b4c289495f8d7a06124a5c08b011a14ac0c249498116023408c8180926719fc34c47d18fa211fa0f9c7cf05ee192c22741c984ce07240f9492b9446285c1b68a10839f073c0e886688587018c0dd82c291cf10f41a7858b075d237e07b880491bb022421d840e91b703740718e5691a3039c11b80a6916f190422c48ada26a12fa43cc06910f1228645688a106de22da456c37106d622b244cc66b0d1a0c1c7234785860e0a048a045058f0a1412313c627110b1b943fa487b9f26175c7e1487980da12f243bc24d04a23e3a438c50f0805218e112886290db092c1268f3890c7025496092c890c3175c202485f8e521bf404b48438cde450240ed2d30129183e025860e901b023c13480d484db09b40f8480b88fa1372388c3cb08fa01dc388810c9013041418f480785921bb2402c06113f5200e064861a9003092c0de822104211ffe0d08103027d1ff6258820e8f3b068c134831a855314843ce855685430aa406482a08ff714c405081888fe7159427d84588fd7098c19247e98dba0d123f2c52b0ac91f8e29386be8fbf04040b747dd86b2084a1ccc6c10d7d0e3e1c7802507311f6e07480a68fb3015c213835707211f5633285808fa30fec17c47cd8d861afa3c4c5e50f111f2e3d587cf08d6193c23f47c98b7615ea3e3c2ef05791f161c187c388da125a3e0c38309351efe23684948f770e1c2c047b58d8e1afa3d7c6cb06811e9e3e285568f4b15bc01c47a387f61fdc34447a184d20c823cec7c50f8e1eac3f884810c921a2220dc5ed0835) (q (ReplayFast.packedGroup 6 0xe42145c5a9038e032c33e828b102a03141e1845910da0c5c1e180c508b234048a9486d90da01b40338cfb9e0a0f1477e486d8ab60c5c34f4815818a0f0c22c83170ab6019c34f8f0c8b8700743ed83218bf61afa145c5a9038e032c33e828b0641161e12681bb0456009c04c83a30df649bc0f44321889610442af855b062e0f0c06880c500da01a4033805d00560c847808e931d5a3afc77c818f009a3c3435f88770c0210c478382a3042e39a421c8edd1a16036c44a80268643112c2af855b062e0c848a9806700da3aec0358ec901a20314015860108620a8c10b8e651db222540fd883286430f0c06880c500d601a403383c51d8e3a347538eb91dfa06ec0c786bf10ee17f430084311dee170c1518e63011210e42c28ed701b607ec2c34317819e01b4034865f0caa0c5a145c42b085a107c20885a9038e032c33e82a906420a2c8a986ff80ce22cc0bb428b864e09d41238cfb00ce236c068806d00d201740158217102a21b4685828b1d763a1c74f8ebd031e343c21c91d0851701ac0348067008e026437e86ff06261d7c14581fb1d423a24687c18f036d342e0358067049a092c761486d80ce236c036806b00d201747328e571cb2399c72d8e5510da063c0fd8439234133ee06880670056087c10b88951cb2088472e4321838e10ac20f85a9019619f41909152912b08941158eb4864303440678321001519f61e180d1018a01b40338f0b1e0621e433e83c51e1e3bec6818cfb0d721b2c363871b112a11644698edf085a0a0412388529a0700b400e842909220e4267dc06700da3c0c78583c51df63c3c0f583c3018a275634f86bf08561162065c5a9038e019c065855d13a933be0248cc5844a009a4eac1511dd523de06880c5054d23ce905817291831afc459c06b00ce00b48d98007800e076a450c8a111660db446048198a3a2752065c5a9038e20640654877818a18dc211845890330f1c036855d1031032e2d4855d019520660a890e081970f0c2b0856309ea032a32bd0f90e4a42d2065c001018a032c88890d70d261a7c35f861388b217f42e440cb800200b400e839501960e422d4c2a911d50d4e3f787ab090d071e033806d038e3ed403483510552071c32b806700da39e40358f890786031422e8641091a3e620e3c1c707920d4c7e08fc50aba33121a9c1c7078e0f0c1a98067029a059a246c1ff107d0d4e1e181c7078e0f241a98067029a01ac034805d1f7e3e2c7bb8fad0ac63e042d4842b091a33f47be45a9805a007427a8390891b03dc0c780df0822107c2168fbb1e2e0f8621c81de86a7019c03483518aba055a0e3c0671cfe0f841a883c3038d0d46034806709d6055a0e3c49d00ce004c73841c5838e071416d42cd8b16096c918922d075e005c1a9835124c60b34162868905b61fb21f0c0671cfa01a40ab855d00ce33bc73e42a9819e019c2a785a9055239f4738854700ce153c1e1849d1cfe004e03480671cde063c062845d00d639cc0368e7900ba19043bc8e751d0221dc07184410b160cfc1d78013002e201219fc78b245a457c918800f02590aa619f854f0b5201b403382a91dce0544780433f8a9e13e4067806d00d2131c26d84cf11aa152425e42a989f223dc2d483c319f60314033833f08ba3bb434f82a90a3245c2154c4f90b52342c19f8067018a0f0c22e8eed0c823b54071806b1d8a1de4777858b088233dc0348e8b031e3bac067805d055212943e9881907c20f441a49231245a340c1d7433f82a212342d480671d7d0aa627c85a91a1612341e180c500d601a4033805d1d8a3a2c22e818f0c42129477688190ef2190467b8eef1daa11042c580e3255a0aa419f85ad0c2623cc227c5670bca113a246c5a909f2123447b8d0b80ce3a940a88eac891b16a41e18cfb09f20314035806708ba23e46878d1f0c6218d47678ee103f6211c26d8f0d091a342a68fc3c311f2031422b845d00ce34843218eed19f613e40a886bf0a62347c4154d2180d613e4033881302a2347c4238cc399863b3a68fc06709b63c32687c3c3018a16a422e87790c82343c0a8881380d601a40338ec51d163bbc76a81bb031e11042c581fb01c6204c2c34d1d8a5a1a7a687c0c5078616a422e864109f2343c68e84db09aa231268ec06b00ce3b3476e81fb1a15346e1f087f69a1f0f0c06284570a5a117431e8cfb11f21afa684c5c90b8e15ac2c04a4b81a2031431c85c90bfe0a8a2d4cd091a1e05442d448c3810a15da2d4c5a90786230c1e48a4b094a1fdc1ff85570a3233ec689c69f018a1172525c3c3018a117446183c90b5213e40358847149607f4100864120dd292e82981ff0c824162461cd0f09f2230c47bc4db09aa048446248c38b520f0c67d84f9018a01b4035908d08ba190468990b88b53343c68484f90b52054447b88c309b6135426788d5118a1a0c52548f78792331489048c380da331488c45a98b52033c0368549223916a66878d09078e0f242d48151221d16a61e484f9078634246878151018a115c21488f908ba01ac84a8cfb0552162c2d49122855323dc15488c3023620a2687cd0f198a3f1268ac05d031e466a32bc06d1f6d16a631886be8b4b16a432b85a49a1f0f0c67d84f9018a343c22e84571a2a131c26d84d5099e231446a8d198a5a1efa68bc4251e293456035806d1f1219047cc8d1383fe) (ReplayFast.packedGroup 6 0x1584036806703a6157a19fc8eb038e0f0c065833b00da01a4062845702a23dd40ce841f1f6610ec19f884508520d4c2738365098e122c47084a51a360f32245c53511ad0d4e036806703a61a4435f433f80ce01b40e980c508ae05442168f15010610a442286bf00da01a47ba806b1f12019c73c80c508ba017434886430a023e6424e800286770f0c0e380c500da019c09e833b108a0cfc1a98d0508b90d4e033813d0b390cfe1e188450676019c09e81c7067e167403380c508ba3bb43bc86411d6e204c752433f819610fc1e1802d003a122c1c8842d083e0cec033813d038e0314035806900ba0d4c8748ff520fe3d5c044819d095203642af845d067e000c856433f80d641fc0348ff5005a00741c8841f21d2017431a90f504b60cfc4734353878600b400e848b072a0cec033813d06ca071c263855f018a11742de8641197220ec423883f094a14841a9455f908a1672245c1c7091e0fee034806702a90cee1e181c7005a0074245842907210bb6333865b0989071e1e180c5005a00740e382ed06760fec21483910a4e115a1fdc06d00ce0fec77383cb21a10fee1e483c51dc90cee17681c7078601b40338fa11dd2437c68183c721a90bb60e382ed0a4e231c065853310f2071c28c82ed0a52149c1e1802d003a0e4419d82f305ce157c035806708c212041fd87f70b0e22ec423836b1df242140fe90628b0f19d4344455f917e232c46a8865116a118c346836b0dce11fa19dc2f3118a22fc26c88d485db071c35b86bd0786031422b86bb19fa108421785310a5a10a420880cb0a6621e4034806705e60cec176882309523a4c1e38ffe86770f0c45488c5117d0bb6036806b00d2019c02e8f01200e42348258f65222a407c0ce80df087603dc0ef41c7838e032c1e180c500d2017419d800105da0f1c1e4855f0cfa3fa47ff900f01c207fc34f8fd708b23f440208411085a064c2c38f1e8cfb032c17684a90a661d622afc53310f201ac0348fdf0952235a176c0cb0a6621e4036806b00d20bb4846855f1fb90bb606581c7067600041e180c500da01a402e82ed200e3f9c1e580e103fe09347fd900b0d3e11647ea8fcf083e01040c9900500ea237437542ed8196071c299887900da0bb485c855f8942235a176c24d067607fc07080cb033a071c33e82ed0a6621e48e189ff057e157c03690fb0aca034406786cb06450bb61e182ed091b03143ad845c800703840ff824d081e2014375800300e90bb6299887905da01ac034848d218242543cd900e891b14cc43c82ed0786031422b845d0c4201b4035806900ba42e4803908d055203840ce81ff049a107c21691151eca022421d919f04564192176c06d0792123446682ed0aa64132246c3c900da01ac03484a1099e3f9c2468fdc85db01b403588cd05da154c815467d867601b40e380cb0a6621e403580690cfa437c7f8907b21521e6e25481ff107919f603680cb0a6621e4035806907923fbc83b879b0abf128441e433b80d2019c0ae80cb0a6621e403580670cfa214c2af849f0676233417685531d41157e036806900ce157a429c3c300ce3c3403381e51a2519f6065853300da01a4033867d1e023a4c254875990f2235a33ec0cb038e14cc33e86c70ac919f6299887907860344062806d00d2019c01584590eb2074c76c8e8f094219f435f86010862214c10b88951cc91d662998879093e235a33ec6cb0b5322ac41e42ed8786031422e88cd0c42136c46a82ed119d1666034806702ad157e7478ea90942154c466433b80ce127c46685531d61071e034806702ba032c0e3833b11660c3e06880c50e160a9a154d1070796446a145c3c70792443a0e3c8b30a660f0c35f856511f1032e1e181c70b52032c14582a9078e0f242cc830f07860f1c1e485990abe000468080d1018a443c3208d0b08b1166633e855b22190c3e14582a90b52032c2af83c9078e00041e180d1018a01ac034805d00561afc4228fff221e42143ac869f10ee0384126904508b2442c0c784110c0210c421c82171ebe331485042a9819601b42cc911b0516032c03685992096037c035908d05520c3c9709064861f01a403690072096063c06f806b211a034406786f1062606dc193871b21720c3c19682bf064643ea2ccc28b079616a40e380cb10da156c2af8001078601b42cc91071a031afc422c0c50856340422c4599851616a40e380cb10da156c2cc875b80021a7a2ccc28b079616a40e380cb10da156c2af800105520f0c06880c500da116442290430b321d6c685c6590545166603680691ff6063c06f806b2106031422c8001061e07fc15f82c721ee166419381b70d7e1cc4218921d0d9e3d722ccc06d00d6420c12680c508b2104400080d1019e0174015859922121afc43b86010862440c10b8f5d087a427c662c03d1989211606283c308b216a40e380cb051621b42ad855f0856275241bc845050220da462c4d309962312664c22b0a264b4c03a49d580021afa436c55f00020f0c062806d22320f2c882911d1a0627522afc0d100da1b2c4368cc90abe42ec38d911c99931b2c06883c90abe3322436c6c707860314035806900ba038443683c70792342c0ff855f221a403422c9067209e10442168041031e161c7b74d0b8abe424a436c06d00d620542af908e902b07fc424467d805a007424883178a52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104447c80df007e019c0e9833b0da61bec37e84752412172c1898515211a06cc24e850109f21a4429a86bf0a622092289d1ab06750f360018513079a01b403381d302120f0c034815704a7158412943cd8026000c01f872f249a0424036806b00d2019c02e87691022055c26384f509d613f44108823105619bc23086750d121fd43f683bd0f620f34256836b06ce03cc19d82c91e7e34ec0e245138a9e004c18bc0df0365004e036806703a6000c1e180691d1e03cc00983171e023aa40c7812d24121cc428985610c26036c2af46138a9e019c03680691d1e170e0c781b28abf094c732451380ce01b40348e8f0006004c754818f01e604b438c83c3018a115c20891bb249a019c03680691d1e3aa407984231cca10b43118ef48847011419dc0db012d0c5e0338069098e04240ab41c7882a1c9a013c02d003a149c18b4013838e000c033806d00d2004c75481090676009c0ab43cf808a0bae06d86d2804f000c033806d1dce0f0c06884c70d260f3c1de87f5094a23fc01382eb108e1c6c44d82871db1009e033806d0aba3c0c3498563018a116429480691d1e063c0358ec903a6219c1638ef10e4a3b6407182530d7e399402280268677000c033806d0026074c08485130b31004e24e806700da01a47478ee703a60f0c06280131e02115c22e81c70d26347428041c780ce01b478240cb8cc61262009c4a1099e134c27c88e8800701b403380cb038e000c211833b0026054473c40138786004c03386e6802701a403381511cde39c425480128677108c06283c308ba000c19d80cb00da01ac034806700ba007409e8e771dce3b147458ee5087e3bb40ce84a906921de43208b2f1daa162c1d7878f0c263984329869e8847000c0e380cb00da019c21185c31d52019c75886930ac614cc2b083c30abd184e041824d01ba4cf22e1c4230006019c75244238c26000c19d81c701960f0c03680670326108c09e8ee71dca10fc77683490ac2170c32182531cc1190e38080c500ce017404180db00924cf467b84590822025a2e1c06700da3b9c0348e8b095210fc068878f075e16142c5862f1ddd108e30980030676071c06583c300da019c2b086431e0a01b40338ef50846399402480db03a6064c2b1869f004e1afa211c06700da074c129c5630b861afa013c0d1018a01b4033805d0056116420886010846085c77f8ed30876094c013822505463b622e1c6b9018a10c42e184588c87071c00185610e260f0c03386431cfe13f41dd475980ce017435a933d11b6036c72f46b5849a1ad22e0c43f01a2019c3c783af0b0a162c2e0861d1e211d161e180c508b217dc1e188a08e27071c065859d0a6714cc067806d00d2019c01680290cbe19540b191b3063e1314254850d11951b9e0a88e7e8d6b094c768462f8c5a18722e0c0c50d6a1af434f84590bfa1702314c3c300d2019c0b18e970ac2158c349855e8c27000c0e383c300d6019c7628ecf0ac2158c349816780ce01ac0b6855e8007071c036806b0006059c83b81511f11157e1dd86be82cf071c2af81670ac615844ea41678006071c0b3861300da05447bf4613800601b481b4167818a0f0c22e845702ce010c001833b038e032c03686131a22341c3bc8d0d21c9184e0c980df018a117422b806d00ba05447db862f0ef219047dc8f99088607fc03a86eb11ba103c7d980831a2d157e00181c70786157c321806d1f6e1a4c1dd455f82ce010c001833b01960f0c06880c500da01a402e802b1a223fbc31b8877033a116486e903708221804218843b01be085c7aa909704a6009c11282a3214d0eee06286370c250b36115809882cf000c19d81c700da43440a88fa8829b09342bb400387760f1c065843f0676071c1e180c500da01ac033805d0abe0674254814d1a2241d40b3845d0ef2190459790a50b1603840ff87450005059e03590751c1a382c254819d087e131c02e844b206a13ac27e80df11a6205c3cd88d5059a12944428628829b032c1e181c706760f1c1dd855f00d605447c38faf02ce1a4c29484eb029a1e6c7cb41678002059c7d743ad8a760eb4390455f80d23fb40a88f7287770f0c06581c706760f1c1dd855f02a21b9a2afc0691ee612a42af46e78dce0eec1e3833b01960f0c062806b00d23fb483a84590f36190485246e7838e0f0c06286b789d6115a2afc43f00020314035806900ba3dcc7c3816708b218f40ce85610c82170c7cb8f130106000a289c5610d3d0eee1e3833b038e01b468881511f5d0cfe19f83908677071c1e1802d003a0cec1c880c5067f13d422b433b8676071c0a881c707760cfa0a6c067029a292c33e43bb8a52019c0a683c30abd0cfe033814d067e0f0c1b280cb00d20eec2548e6f02ce3de21ddc067029a032c19f83c306ca0eec0b385128cfb1ccc38988f68a270eec208843f018a01ac0348f8d1ef2107c216845d033a3ef478c8089007a036428988e71f8e18d47cd81ff049a34547c1451381b202240358f8d01a201740158787245a4934918851304a6087c10b8f948777019c21f80691cde19f420f842d033a39ec7298e7f018a1174033806b1ce601743bc86411d0239d4473922d077519f604180891ca6109c73d462f80d601b47c4824d04b2096c7cc8fa51f720cdc31788f68c8705440e345bd841244a21a9c6e709490cfe0e383c3067e) (ReplayFast.packedGroup 6 0x174280882b093a27e4252812d10521fb438c8673249a0b2419d81c51cb50c3e033806b00ba3a847518eb11d32236c1268693032a0c3a0b3c39f067e019c2b0855d0ac613d427e8167031e067475741678d7e0f0c068806700560e8420887090896085c0b383bb1d61059e035806707f6059c76743fb869e10e4033805d02561d6473584a90b810f86035806700ba3b1c753812b1cc50e861e180c500ce11643a2869f1df9077621c80f307860e8412983c3018a019c22b88f908ba10bc1fd818f091a0f8407181dd1dc1123634f806b00ce3b841268ece87f7019c0ee8eb087c30f0c062845708ba23e421c80cf00ce201424e84a90a8e077478743a18786094c062845708ba10bc067806b00ce1a7c7708eb11d3a3b3c2a480e3049a1624787439f81a2033c93e800a867f019c0168089067e46cc0ed433f867e02241e180c500ce0e7c217842508621afc129845d0c7a3c221cfc3c3018a172a19fc08901060f0c0628067028e399c3a78e6d0d3e21dc2ce845c83bf1c640ef92e8861f03cc402840f093a1c3c1cf41df874204b20dfc00106ce0d440df80128383036c36a41bf87860314036806b00ce01c405d86350b4a3c440df856108ae14c4414858b1d9d06fe05d88b30e1502ee1e180c508b2117405d85610ac6180446040bb81a2031415140719166034406281de80030d9c1a8801300060f0c062801d00020f1c0df80bb004e4124038902f0bb6190433e856108b901c60358001004e40a407980c500e21bac8fa809b208e157422b845d085e1a7a05dc1bf00260f1c001803f00020d9c1e1806b017640b48148f2b058603648108411047a40941008cc8817706fc00983c700020d9c1a883c301a2031405d81c12092077e34986410e36292c22e85610e65070600083c3108a0b0c2148733061d02ee0df83670026000c0e080bb01b2038479640bb87860b0c20f841103be02ea161c0c5005a007419f40bb807e03cc02e8f2d0176408a0efc03f01e601c437581df1e6202241a782c31e51077e03886ed249a00fc04b41c1837e004c1e38815205d06fe00983c7000600fc1b380f30786031402e80df031e06fc2b0845708ba1044214842f084216641fd81df1e960f8485841bf80260f1c001800106ce0d441e180c500ba06fc1fd81c111f2117424686e307860314013845d0d3e42da0efc18f01be03cc32086351ec2444c22081de891b0f0c06284570822117402e83fb01be00fc000848d0e32457c92686f106764b843858f34891b0f0c06284570822117402e83fb01e6033c04d8515093a0e741d0812b0a963dc43208f508383063c06f803f01e600b400e854f0aba13d424681c10722104422586d70a16026c3a18f711eb61c947a8450b81be0344062920922be1cc437881b725c20c9c1538f348383063c07981c0891b153c0c780df0002009c0e0d1fb01361d0c32b9110837f063c06f8013078e000c01f800106ce03cc1e1806b091a157427a84eb09fa06fc0e0809b004e421a0e0c54f01be47ea0dfc3670aba153c0c7800301e6004c03581bf210e47ec04d41bf86ce15742a7818f098e000c0798013078601ac02e802d003a0e44208841f0baa1b5c6968d2b1e823d0c7998439069e12a404d88d50e321c84252920105921e3c3f78403038206fc2a0850b0ce61f9a246c03f01e6031403584570822157c24685131e89175604180891e811666062845708221174035805d21123cf43bc864101060cec845906d0dee1104128840e8abf031422e8457000201ac216869f21110e7e1cf810c87f7063c06f80f300e207fc12686eb243a47d48f18515074a0e843b8439f88ea140205dc083037602ec970839d100d02ee0dd81fd0106036497086eb23ea478c161812d073e02ec0f443cd8f5611fa1b3c003021216620f1c411072104ae022808301e6063c19d80db0df61bdc90482d5081e078c0954027908a0314216845708b21b1c01386be847b211406880c50c821c6c22c845d08521df20adc06902b504e62b185610d7d026e0ce84a90259004e009800300da04e481b809b20620d9c1e6823d07f6157c82645cb84a6115a2afc0c5003a0294036806703a60f0c33e852b08ad0fee1e6823d00da019c0e9904d085e19f21e6c06d00ce074c06880c5003a028c0538531209a19f431c82a286cf01b401f8f2f01b20f3437d8095043e03440628366879b01b40348fcf01e601ac81592090e8640fc392904c8137000c09c801300da01a47e780f300d6026c815436785de0a7a1a8c00302120fea09cc139031e01a40368193201206347e5800300ce04241a8806900da019c0e983c3018a115c47c845d2016077631e8cfc8273004c00180df007e0f0c06780c500da00a41e6845708ba10442af85cb0c2614b4298842902de204441085d506ce04e437d833b1ece19047a681ff103504e606f803f00da01a402e921d00ea01c409c900b0c823f9a09cd20901e604e40ee82d48bab0344067806d00d23d747fd901b067603cc2ea86fb21ee48243a14613882201b403381d30d3e1c2c01f8f67217a0cec96980708b9703141e1845d11f2115c212842f00da019c0e986bf0d3e1c2c318911f04b6037c036805d222e42f43b7868a8abf03141e1845d08ae004c036806703a6000c03590770abe3cfc217869f2121157e034806d00d63f7407980c508ae)) (q (ReplayFast.packedGroup 6 0x2c6241dc83b0a36148c62d483b98ce147c65f482b90562ee428f8be09057146c2918bb6905325b428d896e8f2719ac3c9482786ca1f4a412d1350d1120762f285e9125d1d6e2f2875a9037270c2918994902f25bc2918966902b272c291899a902709ec8a048119912147c62748078bce179462347d38bca22b460147d18be60bda3d3cc030f4b28bc3e9479b83e216aa3cbc56f0b011e3628e852518b51dfe1b887ca8ef3075489b47758a3a14942908c568ee314742908cbe8d3b1b042df869c8ed7135c58f475b8bd229c23acc5bf09fe1a72171c52505c51d5e29089448ea7160c2be838b0f491d3e33787d08e8b19cc25f436186be0d823a1c4cd09ae32aa389c5e50e251cce077829e8e4b1c942f985f1151d1c9655985f518d11c4e2f485e715151c3e22f84848e0316042be85bb07211bfe37f898d0a46268237fc5250a42264a373c27504811b8e0fd83308db7179c2f28c5c8dab179c2f289948b5b15ac2d6857c8da71a0c2d046b5963a1a346654693899a26b2348c0011161150633a85408d1700d48d9467d81a61daa32bc7b90f4d194e076807e8c6f135c31b84a48c8705840c2463d8bca1dfa31cc677097d18de29887ef0f561e5a311c6a10ad219cc3f3862283a307442be463187022a9a314c4cd0f25188e3f784be8c2703bc15345dd89a2136c60b45db8f6e1dea2e6c4d7090d0e7e1cf815c805700ac06882188b9715648b784a48b831dd4346459d871616022ccc5e319b916263f786888aef135426b84c91851157e2f185e5139d15362f185e51931151e67285eb19b115062688792800b093c002453381b61d4a00ec0db00390cee12585cc859b19d419d40f1811603c2154c04705990a2e14582a88a271794617450b81de22da27cc045012913a62f6878c87c306942a4416f834a05ba0edc6c919e1074e07485da805b02140448d8d22ce362c0438d8125ba35fc9838d950cba19541f040298056034410c8029019e0c7c8fb806900ce058c09b80f700da074c01691b303b610e437f806b02da093429981eb0a9a12740ca800b24ae17741924071834a01c2256c6c309d1123608c8b9e8507013c1414171834a05c21fdc26b01a90f862c585ab11f50f3635188e4877718ac44284a4874303cc01f8515238201da1cfc6db02bd02a607480a8873b06ac2a4439592aa0c0c4b44367860625aa175c51d05d50d4687490f50bae426219fc33f06a217b42f58c6886a30cfc66b85f118e10cfe2f185e70bca31aa19dc4cd08c212b2175c52513210b262938494858730ec3028c3c84a703ac153423d86e20dbc5074107807a041a078c06701ca03c20efc04f07e20a0a0e2c0e50ead06fe492892f06e2249a0b3c35522b105362c98212820f036440e807480e3041c18f405d8d820bcc34b40278a561b1c1904013834e0c8a001c5f108d500061b3806900ce0004009816700063a141e180c508ae0f1c013806908523f32013c3c300d2019c0b180c508ba1a7c7e9400382ce00041a88013000604241e181bf007e0f1c0e2802703be0174034806702c60314036806b11f2117435f869f0c623f8480885a50b1620a202ec411078601a4033816300d6017435e86bb19fa10a42108fdb20063c6c7e48ffd00e2020c21c814d1fc9009e0e2842f07860f1c034806702c6031422e80270d3e400a0e2c3c3018a115a0dfc1670786031422b8003000201a403381c51caa0114041806b1d12059c0b1835100260f0c06880c500ba00ac20888f908ba06fc35d842119fa3a4474184391d2e15dc03882190d6906fe033806902c606fa0efc53103110716000816700ce01a40b183c3018a117422b842f037f1a7c74b41678002004c00183c302ce0f1c01f85610aba158c2a7806900ce058c06286bf04a621147e6900120063c6c06f81930c6e46fc36b4167800218a41a8412b8a5a126205fc51d08c611fa05dc7ef0a3a118c1e6401d808a1b5a000c36700060d44009800102ce04ac1e1839f017600b400e839509ea139c05f81df01e6033c03380271cce395c0448439037e397c12681c50952151c73541df80d6019c0138e5a817f00741e1802d072610441ca847501e601ac0338045017e0bac75040bf812600741e1802d0726104406780c500ce017405f845d058608f475188db03be067467a423d8786019c11e8eb08587093412d8ea30c6a3aca05dc2c9073e0f0c161841108520e1c05d804501e601ac033833b0a263a8219dc04501260f0c033805d017e3a8c75588db049a077c0ce8eaf0aba13e4280849d061e1e1c4738eb30ef23ac20efc05d008a020c07981df061f493404b40bf808a020c079818f01b602fc19d42c9873e03cc1e180cf00d6019c0138e671cae396c0448439037e397c12681c5093a12a473581dd8aba151a0dfc3c3058610a405dc70b017504ae0b38367078606fa05fc6fb249a48240ef812d017e0e7409541bf883e0b0a0b3c167005a46ca0b3c01306ce000419f81bf000603cc035806700ba059c7558ecb1dee3b6c0c783490096038c12681df059206ec75e41c5831e038c402416780260d3c21c8351073e0d9c000833f037e000c1e180c503ba059c22b88f908ba104421b83e10d7614c4296804b19fa2084412847906de1a8c413830f038a13c427c84a9104507160c788210cde00041b384c7000603cc1e1806b00ce) (q (ReplayFast.packedGroup 6 0x91c14a82450c820742638c5e70a83148c2a04c298816002a60fc56f0af907460e8821896232c446024bd3a0e607f47714b4fa3d6002a0b2c56f02c929c61228247052a0862531cc29099a13645d34a0d80fe055a286c1770a1a051a110c221066122a628d88a893eb0e345e9449986fa11bc24c49e98bea17a45b148f38bea17a45df41658bee059205dc0bb005223ca147c091051d23ce08c8188919b27d429289f68fb314842ac45ad983e233205dc1c90bee16b405d852f0a56234a05dc52b0a6221e4297851901751d9606384568287034c8e540bb817622ac0a1866b141a1cd618387018606298a286d1ad13d208940b943378192115a147c3570071072617785dc82d705ac5a784d916d505ae26b8a70828732940a18cd482cb008c01b8700805703cc096402980561b2401485f70a5e04943b286be805300ac014817f0f8d058e0f08a14828733a46208c79077e332a04ec269043100a62fb85ad0d920c9c141808b0c421afc32e8029027a05ac2c087d900160cdc0bb816524ae31c40c18137028606340b180f718f6153c0da872f0e6a47843af81690a1a23cc10f809d04820a3c37081c91c1d23ce8d688f298f7195432f815103ca132c8a684c098e31f6400591c7006645ac050821511e531ae2eb8210806700dc01991c715d346cc005435f86be102a2bbc57709b62ba2467c307119d31a61b5841c98cf112c3ed4c47988e2b12588cba106162cc2579c66b14192bbe298869e81772c4405d402b805619944ea402b8bee00ac2c04ae995d22bbc26b8af2968f0c141838b468057239c0154c5b86162e72402c0f3031e201262bc355175d14462888eb719524142538c4db16951dc65388770988f33a41048ba0805700ac2e94bf18afa19942b6856f0576045401c4baf85660ad401c45d380ae174a311c66b0c4514465d78c4684fb096c13e402b805614443ec46b58a461562015c5f70056090435a852f02361c2c00592cd03051ad62fb802b0482015c05083910ada19042be402b8056015c04586b517a70df408d88ca9713179c5dc48cb822e0aec15980388d6b015c05083650bee0e4401b821904d2002c3da80a10406234c05d848d0eea234c5c487ef11961ad46748c41194a31e466a83bf8bce0efa5d7c20103f63b125d4c30b06061702471c5bb0af9122e475848b11c51ed629587b491a7316c62b88d296232ec45e2836b17a91a1634291888bbb046415e448389062c4226ac5dd175e2f4c26a8bf08bbb177426c84d71751316e6208ca509aa335262bc4d909ae30d25c4c7670f562e2405f8b1322522dd25c4cb1d22522e2205dcc0517f62f545f380bb230d313e17982bc988f41ac6548ed498870c0c18047cd8a561f32619c52f03111c262988708945b19ac2668a2c90230284122478d8f1a2042617c25f054530a65d284d3178d30961b78a2e983f1a0c2d14c178ffe055a5cbc567172d14261018508820f08ac083450987ea1422281c5670a05232e4658688965f14742928af8964b118c2308bd696372fdc1838ab6958717a455b4abd89a231f22a0c66b0a812aee28f8c60915b1a8428f88ac8ef319dc3bc437986f212623bcc5670bca1de254ac4d109ae2a5255ac36509352a4e2f28a92955b102437b49eb83aa27ac2524aa78be6179454d4a938d1227ae89a89ea8ee31dc464a485581222152538c5210a363222525c5311491088e33f84ed04451a6e276869a90a7214c2f185e90bca2ad2524c5f9073128be350915b18051dde3bb862a941f0a1c55d458d8ad219e430281e10b191c961bf889a88330ff420c47138e261c924ffc26f03991dde372877687770a1c1dd49f9850209fc5024885910a18aa4eac1190575273e2fb857c935b1eac2408109057526468dd878692db048c15d496b967615ea47fc8db17cd23ee2928c6291f31a8467448f786d645b246bc56b11ad23a60b081828f9317dc3e446d38da61d2e13781f085ab06f416a874b2591235e1da86d28c5319d431447ad8bee160a3bac77511ad0efe23183fd09aa0dac23f8419077e1eb2473c5f70b59238647085f50bce2a6a470cc4b0bd22a1246dc463225d235e46b85230a36310a46bcc450a3e321a43cc6a110f1235646a85e70bd22a2246acc610bea2ab2282c505097d234e64a84db1841120e59284d515e50d4e1a984828bbb17745e448cf84f60cc22eec4db174915de58484d915dd133e061845c8997132c2bb85dd099d173629085cc8997234c46784ca91a731ec64984d31835233e26684d9184923368ac85a48caf146c32b44cb9866132c65944cf9906133c60f48cb8cee19cc595465784e614d432b48c5824a14bc460c499117f199c15d46638bfa198c3dd48bb8cc6160239fc08d0e7d22de0c480e502ad22d633b867515bd22ce291851b15f122c608691bd036522b617a87b7225d14461c38510915722ac2f385e9152522ae55f85f518e9219e43385e90bc62b0a454c5350cae449a432c8650bce17a42f18a9090db21b42f485e3158122862f485e31491226e297811b09ee126a318c5fd0c61225658d851f15f521e63518cc690ef13fc8aa486d99ca17bc55e486799ce17bc55f486590ca31c42fa8aba90cb17b42f78a8e90a7214c2f785eb1565214e66b85f31575028e02a80a2908f148c28d8c58908b146c4df483f939a17cc498483d8a6a) (ReplayFast.packedGroup 6 0x5d632d86610cce0382082c10502e9047e33b8b188227044c08f803899ff063468345b78be216da66cc18d19b133f60c78132861b147c1864005832e001267bc43919fd073e07781ce8fcb1b2c3f248e38bee238a386c0ef0e190de629683788a1b47742864cd781b233f23e2c49f19ad099e035826689c7138c3e24a71810633da314c66f0c511e9e2fd8a70843b17943d3406380c6087220dc52308350efe28e83be875b0eb40154d0781b606ca0cac1951a0d34361128d0c8c2f068c406419f833e185a178c6c505e11f2e1aa91f28f83148c1b884d70f951efe09087be8b9713dc3e0432f865e172a39dc5fb0e7535ee17a925f05fd35e62f987929aef19d426b852122e535d62f6862490ef0aac3f347e98d961fa43d7477f89ea45fa313c627097d16de292877e83b316dc43b404783f606ec115804703b135ce2f285f314e935c6336866f183930963608c248fd7098c15180c70fd50bee83482fb20e50bc61788699856e196c34c4c578d4a0ab43f34c2589e224ca50dcc41186a13446154a138bca3092490ca1312420c0c48f4a13860e0c144a7486180da315a3d9c43d10c108f611e87b3143524ae39c91588f6724ac11e836b142508f611e892a89bb10fc2a9849f074e1ecc26e4d6d86162ec2388c0f50e2121c621d88708c970b7c325846a9ad717c42f38cda9ad31e646ae4d6780aa0292574c2ab05750df635e837d0fab1f5415d4669975e2ba4334485f89ae1e4a0b4c04901b6217c0b44b4d8bf62d326b2c5f90d8e44c26b1cbaf057515fe4a4857e9ac30dc4001412b871204aa342c2e70e450ac615882e70d09218e1da88629abf17ec3008458919703bc22e446d88da124a3dfc4e70f7d0df61be838d0922232a08ac2b5022a0aea1bfc37f1a1d35762ff85809ab7133423083710a4a11fa6acc3070fa1049e09382ba9aab038c6aa4861869621826a9c4d109ae2f1a3bec4591aa61174300877c9aaf107c22c440d881a28da6aac251246105361aa814c9aa71164294845c98d7064c46e46b187b6456229fc0df00ed086612b8c6a839f18d422e40e1839e0862020c0e100810ca624f8cd70a7e0ca43c5427d834e04fa0cdc19b00c20b1c13e923124c649bc00a81ee84fb003c00886b0843b10f413e41b586b20872010c021065a06440da414d87ae05325a6c5f9169935465f484d717952fee26b8aaa9733135c5224b2b97f62e641858b2a9a9f2ca45fb830b172935365ea8bf309ae30126a5c0250425259606c89649a9306548af8729062604b498d81689a8f005c1d34d45a0c241fc0fe8eec99833f4c660902c9a7b2c4c5ba830b17a925465d8830312a134ee3528b5492470c1c4914d3980a601fa456c4fd09e21512119c5e7115901ee03d8232945b19d45164d3788c213342404c7b8bfa31ea69ac68d22f244a23f1c6c70fc531ee296838718f513ce29384f30f811be6045808f0df1346627381211a3134be300913e8b43196c33285a08f0b17bc3c249d38116023c4e947538bfa1d4a696c65b056d15ee2fe857a819714b41c380cb055134ae33a8aba997b256c2908954957720943dd49c78a42268a4acc9590a3a2552423c847157632f2073c0e70149211642289c69a531a842f187929a4f0dc43dd4d2581e6067409647b3a3b61eca06bc0d719910b66212824d81d2116200dc2d9003507a612681e89a4749342114d2181d210b43b64a2f8bca28ba282c28302ad05be2b486050a090406080816e9a3f0c0c185912906621b9e10186e69a3b1a9418191409a3707c40e582b69a2f12c40fc47cb8f96162268ac6a50f25344e15982b6998717fc2be44938a5a0e1c24942cf83c20b3a4f1c9e319863b024f1c9e303fe07f482d49e3a0aa080483849e193c20a1c54e48b181e6063c45840e5809e039239ec51309b22092186c46713c5076639e830d03b134462fe858284d709ac10c4d0f8a5a126a680d159004a01fa020c0411a011d760208076836b06d4189875c874701941d1840e9a1b00f404a4d0b85de0572683c0f7025934160e78216821f10540874d038d0e1722680c20100e9059e1e9816699fb00f403b42ff855a0bfa67bc087010a3c8267ac945123207844e2401986b20062678c3dd00fd3396221855685a7018403182d2827704ec0ae47bd82420af234dc67f0d350ae65d7803902220ae229dc53b02d247843de42e585ca1c8a66ec50f20250b5e1a5804d05ad336601f80f501be05a40e8807699af10fc3954267811e099c06a4cc988720d3c1d34cc787a61d02662c0f5031a05a238bc3cb08261c5a18bc55303260c5a081c10302dd1c4601f8710997f0fbc076855d08ad32e6867858b218932ce2918556859f0ab416744ab88c212aa654c4a920f9326615582da98070ab418582ce8e13028438445038bca140a2cec6010b391eee2f28c02855317f43dd40f1835603c206ec0dd0551142e1ed850a89f3036c27c44e98a4613a264ac5ff183d324e0c7802a91bf021446f47d18cda1f420f9c66d03e532260b09182990f147c16f45718ae24562442c885097d23de29288f6990701641c84c7d89ea0b22639cc7d19ca17b46394c7d8bc6179c63b461b81a6186a63dc08b012210da2bbc28b1e19120e185833081cb0394053400581ba0012122c5830afa15b41c841d1a3c21bb205dc577090500a601480bb0bee)))) (q (q (ReplayFast.packedGroup 6 0x34ec61e85670d121fbc3f384631861054639c805715ea10d45aa8bb102a214f48c08a1a8a7b0c0c297868d0fde1d9c64482fe886b2bd45aa8c39184210d45d84495814214c40c24435860634ec61e85e50486147461841518d8e20b202bcc411316054460f8af502a214f45aa81250a5e1ce42e084c7092a2a8402b8c330cbe10d441c86cd227d170633b852f0d121fbc3b388e905fd14f60a88b550606307c5d845078d960d1218dc4c705de080a0a8c98b03920542101c94b0fd21f920a8c15113120e844a88d711a7617043f7831b05ee080c2f58986874314f44be42038e7235c460e8c3717562d445788507055a080a0a8c151098e046441c88d282a31ce418e85c91066127487f90cd0296054c0a890411ff23bcc7d380df0741170625f867715e90c6e3f887ef1ae234ec18d82f70b8230641538c0690671724419898a8cb314a42b1865890671ce418e883321fe132c08c88389067046441a43fb87f625f239cc73910662b6241cc52b0ed2060c1418837a346055a41ac31d0a02153c295876903060a0c8d18af510663bcc7d38ff92082037c01f818f25d920ce39c8d6d16651ce65aa830b15e915d639c85748c0b147c4bd439382422e7a18dc31b0c0a303a02bc52f092a126c237839300ae0622260c4c116660c1c527482d8a5e1dfc08d84f50aca01c40c143fb931213344bf400180020fea089c0010225160e0008582904700044b546178002185a3f4c0010fd120460008d62901b00046b4437d80020df2334c0010cd11f060008d6e8f3300043cc42b980020ae23d7c00117e10a3e000828e8f4b00045d74785800227d23a9c0010ea51d3e0008b3a8dc300048f746dd8002203214dc00105351a4600086e08c4f000436e40d58002035201cc001007118162f885eb1825170628e8525181516d62f38a2c8b531d3c32487928b4f04643fd40038a4a0dc42df86470c921e9400145878b6e162229ec51d1301141e69d8c2d175629fc578851d06161e1217ec6011021090e33b89f084070c0c3f787f90ece101c17e8331040609d41218984843b118410e44c1860a0c0c532448b8a1e308a18dc5ed0be230da0fec5ff1475033e17787ae807717f401d400180022122035d0df20f6162c877400180021a42033c46118ad000600082ef00ce0c6c26080cf00d6152c245907d03fa417a034c0450381019e000806900ce141c17781548a0f141c0a8806707da3bb2283c00100d2019c68544c180020bbc2d342e785ce0aea18dc58705de0002173c66705910b863638a228037141c00d4221860e0c2c1109128818b19cc1704001818a0b9c00042e18bc61814313400180021a42153c6a3190d000600088c700d2019c27b82a6859f22fc63e40d189ee01b68bf86670f290006434882d05c21f04000806d00d2046415d86670cb6034426384cd098216a2068c6770d121fbc06885b70ff2101c3f78767113a0c6c143827b10fa22e4167885886371fe420387ef0ece227441b8835107220cc167c6011a3d03463fc84070fde1d9c44e82cf106e20d442080d110650b3e3fc84070fde1d9c44e828704f621f4478885901a317fc68f400190d21f0433b82e104ea20b444e80d1019e114447584d702320aec18d866511c600042da853d108223bc16788728a7b19dc44e84d70d121fe420387ef0ece14842df853d04f6170442b88750bf6347a2e0c677059e220229ec677113a1a243fc84070fde1d9c41a88390d4a0c0c2fc8d791a3e20ca000c677113a1a243f78767000201ac03389e3106a0c0c1858d810b823bcc29e8fa690430284300824685c30b84434882d120a19dc44e811900d2019c0ab84c70d121fe4203882106620c2c4404821913a0c0c44047c185c224122dfc5f10f810b8617980c4854f04840ab415b86063602062c0c502b62084034806705c1056e34884f70242056a062c0c5120a0a9c47586910b0f01a403384fb02b90a9e15386910b0e169e034806709de05722c3c06900ce208c170c11902a90a9e26b852100d2019c2c384610fde1eac240810902a90316170869101a2169c2df80c5054e2274067806b00d20c8c480886910920a1c55445a78d221a6c067806709fe0e7a2d0c6650cb6198433385a713fe16820adc06702b5367e1348174983f04843e346078c0e1892550c52f09351d1688090fd0bae4272374cc1f03e90b3e18582cf0dd21d1254aca951542133454b4d9d80a201fa6cdc501099643b2006c00d0015366604180891e4d2b0613d82871581326e336866f1935047e33a811e9b2f021c04180891e8d137623e84dc9b2b127c7f74a398a56060a4ccc98d1332263c17586289453133426b8a2894170bbc19e49e79472279c1408a0a886710cc3b6416f8ce605ba0e8ccc503a201d21fdc08f07f51d260d187489b27031c22e4d7f9afe258a6c8c53518551c7611e90d88287034c06381a70e3a050a03ac03f01be01d22c1c5ff0b76160c64a8b3a9b1f17b417a46638cc6124a6c6c4f706fd28be3368a2e9b17135c40c4a078b62281a6c4cc9f0bce31326c3c5e716c925ae64a896a9b0b3614398435fa2d20d7c2604d85a41206526bfcd7f12f11b3e06c86ce9b0733ac51e828718090c063b383008133036c04c4d8186160bfa6bfc30b129935f64b4852112dd341e5ab84d716b92c6662585e31899095612c825520d1) (ReplayFast.packedGroup 6 0x64c8e941cb8b62218c3a581cb13a9277e5048a0513be27cc182880c8c9b2f444c0864c876b16c41da48eb86062bfc2c38b648b1f23bc58b43a58ad207841d2858e90af212442b88ea93bb0c0c18389dc966716ec01447ad8f5a00a2533c5fb0d7e0c746a78e0894071a844038b6d0606090a0ffc1ff2145006e33b8abb0d1a1fbc33586a10ace1f9c1a687ed0bca006c2c38477162a090a00dc68d0fde1f5c3c4867715762a4c02685670bca1a844fd8243003620cc0ea8a528dcf1b9c0ea8a690b0e299a373ca050b0e280a062c6e701892c8e6258523191d29de2f485e314ed2c862f485e714cd286650c8ab08c9b1a8453b864d0bd2203258fc5e30bce2f0258ccb37041229a258bcb1b13e12c56181830714a12c36533830516692c261568476841b161c39e8ba280371a343f687610fde1d9c33b866b055a056c69a820d18ae0b4c07e801a94ab17944f445a98bea14941b585a8858b118433b82c48ad71a343f787ab0cee1a84694824319da15aa3d7ca010bfe15f433287ae948717a42f38a4293d3159c55d896d86ca0bf24a1c89915e60c0c52a493d8a46090a166c307124d0b162b48623074a163c16282cc8f5f25b43d74937927a0a9c4a1456f860624da154c3071239032e1548c7b0195049e4f48a5c819715bc0654117822e14246ae8665024d14ee06c853a8227199c08941518d0e0542001c4d700051d4e06c8d0c82df178c0b7457b8af61d4a3c2c78511891eb62dd87ac90c716c4431457b8ada15ea42fc0851b3111be3358c9a86f311bc1bc46378a4218da325c66d0c950cbe357832e901b148442f471781ee352229dc0490e2d0ca60cc853a84b310fc194419b84b2066a010c0e300411c262698d2a85af022416b437d94020df2284ca0110190bf617e85090e111a4e34984d709a226721b3c36712ad27ee4ba8a69060a2cda4bac3070606294a4b4c56712d11e164fd878492d3118464c89ac92cf087453a830516810876183830314b906fe4b381bf116a161c4b441bf8ae61abc1838929037e0874493496792ce0c1c492493192ea0c1c4984b0792a6161c1ca4b0596e20c0c5e7495392a6259a57fcb7306062f42578c30316cd2b1e1818b7486df1a243f787cf0d5e1ab455d8b5b172e0dbc1818bb2957b2fdc55cc3031729254e1818952956f266c2c389a8953b21e43ba8af294431e4c1218aea86df0dbc1b68b5688ef19ac2b387d308ee0b6a50bcbd1161e327c54e890516e526fe4df8c2b099a30824dfc4d309b232124cbc93f0a3a250a095cb0b0a422c7a089c2b3022604ac3d24971937e147c4cb490f823e27c2323c66b05be27c422686470cea19dc2358b169217242c48748d792ba0c0c4b8489d8a4a2272419c8331442148c50b474b90c61d2c46b4a9f99422dd45ea85bd153d2abe049841c95330574557827c9333266454c8b089333135c2688b04905b23ec26b8cd10bce318a369cb2309ae2c3a354c6a90d5e0bac41689988ad7179c62a43b5876a32542b586d310c52abe0af80ff02b91eb61c187ac95532e0c29a8b78954f15a40334a99899a2c5252dc5f1189527fe2c187c902220aea424c849060e0c0c52d48eb91d627fc3c94a2d96da14945af48ef97d214845e54841945a268a3f2c84111de32323a1c7430fc91f2633282b3056a1d3c3e44a8d9642135c5864a198b7a2e424ffca1913fd2a2e4898b2895070c1459e4a7f9a7a14945818bc506162d9a53eca7d15f614945844a7d8a46148457b4a7382860d040d584c494cb2d1c53d4a5f964e135c5894123856e0af409187a48e032d1c3808a7a948306ac0d384bc947f29041838303147d290656383051481293e17589a88eaf1d5c49f4a2d8a4a2652514c3071269067e221819e907f35cc3ad8bf4903b207441f4a1f927a148c4a24a1b954e2a642f48c96917f22fc48a48638d06218a50cc5f50bce2ae24ffcc6f15fe2a345de890516c127d65fc85e914e5278e29387be938f271c53e85e71501271e2f485f51821262e54585231555261e5c5852316bd26064c08303060e297a4c0ca77060a2d0a4bfc61b064919366688bef16462abc4828b8e8b5319342d4497d960e147c57b464d8c9a11fa4b5c5211231242e182890a92272fdc66d8ab7172a24161048d3492031a943508a5c8af70dec2bd48fb963217b46c448f18d4a1a845a048ef899a32b242bc85718be149464648eb8d42338a471c8e31922148c62648e38a4223ea463c6a119cd22fe2928912848f17fc123456f8ada15ba3e8ca290fa122e62298706913b135c2668c5091030e0c44d487d96d213445b548759aa62f642668bc890e7235426b88e08d271a4c4d045d983461762434c535199d15be2b7811288db139c2364859860e24ba42bc5210a463122424ca73060a2cfa420c4d109ae31fa10bc037042d20d60ac815d00a2194a419c5210a4a2862416c51f133d1fa6003850c8fcb2af464547d1943e134451045a5860e29622d1cd3902ad15c62d285710b451aee35e86bb0c891b363508cda8c0b271c4e145c18c0a260229ec365118910d61b887d2863731040a8c98b00af054460f805702a20c6c57a86771a762d5461c8c2111a630d429086890fde10d454182990d92000c60a8d2f0142477221ac3050fa10c6e0a8805706361b24416431b82a22bd433b8b5518723084156831b0cd6)) (q (ReplayFast.packedGroup 6 0x179c492428d82420df213ac30102420a3427b8d8d0b46193413a838992ba24144974275824214b46c685a30c9a0de433b84bf099e04841bc852d0ff2101c6a7833104ea274c1c4474b82c2056c5ca44cf899e0e261c488c089ef0a3409084f70e4b19dc350864d103627c432fc5e718d9193635086770bca2aec12183650a32230227bc1210cee12fc3f787b90b4613dc31b89af132a270c50889ba8c6f19ac1df45a38cee168a315c1210ff50a361808677097e1fbc3b3862b02b60584146462b8a5e048433b88c106ca1f4c5ca46258d0e267426983fa8c471a8452782428707131c15383830c450a9e33b84bf0fe21a8433585e7054e090c29189b88c47188c26d84d318a1188e60484d11819182650b8525152224145b2432f865e2212303c6071956136c613460789a630e21c2c987120a262a1bbca0114ae0adc1bb83850f490c0618089788b9734dc1b281090b6f25246ae42c982420b2432f87e287130e24408449986ca14221c6c36502121f521bec921022f0df45008117057612641c687a48ab320a489285b70d42156451045b78242168e46b86890fde1f3c3e98365118214b44a88b9712a5160e49089f0892f28044ff43838706172c24b86bd117515662f28bf68a7312fc3f787b90cd6048427b8d8d0ab20efe57483be88ff24444bb858d12e50efe2b386a10f9e1f9c3dd845f15a50c061df852b0d4219dc343847f0602160c08c81830ffe055c01485390ff629dc4f8851d17cd16861bd87a48a7319dc1df8301023214ac0c187ff02ae1a1c014847f0b061a8458f8bc50a4a27c20abc1190a56062427d8156860319dc18084750a72298c34487ef0f9e05442898bf68a730efc2228677060212fc3f687ef0d4214e42928bbb16122cd2180c47f077e14ac33b8119030605843ff85b70b42168c5318689166e2c643f782ad0601168e29584f5154222dc2d145b789f60b9c5ea45a18ff6168453188250a7916862958189013e1fec3bf84f5194e2a8229ec9e9179511fe1df852b0cee1abc25f87ef0f5614f42bf85830b42298c08c818908fe29922dac5fd1a12344223fc115013e14241b28b2508fd168629584fb023206240c187ff02af055c3b1844501c9160e5ea857f8a56046c27a85cb03062a843ff838d116e283229ec57f0a7a13345ef453d8cee12fc3f787ed0d5e1a843358bf712d22f7a29cc3bf0f9e1ee429e86770cd614e42668bdb1a4e2ed229cc5390d4225a45fb457f877e19dc25f87ef0f9e1ee429e87d7179615fc53189e914aa27ea2bfc677097e1fd41e0894b0a56114427d8bd10232060c3ff815700fa0aec50287a50b1a2f341d983f10b4114f6295877f023613d422f818903062a840b083650f762f8c897842d177514e62db8bda877f2fcc2bf87250cee14f443a86a10d0e0efc29c8521101a34a42c185b500522f722dac68708c22ce40148a768b0719dc350880d0d0e00a458f453990ea19dc34487f50dca1a1c2c1802917a2178c315827513f2208453443bf8afe1c9433b853d10ea1a243fb83ff0fda1d843fa86e50d0e1ab429c83bf005214dc05086370ca21184169889717ba181c2da45378d5a1a243fb83ff0fea1b94350864d0c0e189431589df0fb21824071827f109a213c3a543bf8cee14f443a86890fea1b943fb83ff0e4a15fc29c86af0d5a14dc5d38bb5077e2f5a29bc6890fee0ffc3fa86e50fde1eac3438d770a6e00a444388f7111a222c5e085b58c4a18ac30487d901c61d2a29cc6af0d5a1a1c5e38891111e2e94014853917a115fe39286770a7a21d434487ef0cd615fc5e48bd908c216d45dc863117d615a43ad45b58c461a842da46238cee1a243f787ab0d5e34dc08487630b632a0c537457f8e4a19dc29e88750d121fbc350866b0afe18c42d8811917aa20343fd85e913ea29ac5538a4c8b6315fc08c87fb14c915fe39286770a7a1a842bf81190b0620343b18b208b071a845e38c71176515fe39286770a7a21d434487f5078204642c1876311361d8c35786890fde1eac676846106ca0aec2bf82ab0b62188c42b47639402045415d866505661d3c6ae458393f604542c1809f00fa0e1402d45838bfe224c3cc858310462f4450285b10b1a2f32392c53d0e4a1d8a4f4cbb3172e2e923b1c67710ea1a243f7866b17922f645f484610ace1d6e62b8b3c8e4b19dc29e88750d421c943b189e917962f6c40684610eb62ce6050863693d31a243f787d70d42179452a880d14d227ac4ef476390ea1a243f687ef0d4219ac3578763163627ec4b4889b96720c1453547638d5a1a243f787d713d202845e58bdb08c218da392c53d10ea1a8433b87250ec62f2c5dd85e710191d8e34487ef0d4217942db880d0a822eca392c53d10ea1abc5fb86770d121fbc33586a10fda16dc4b48bd48b6f2ed42db8bc68a7b1e1429e45898b12226c1b287cf0f721eec39288810ab32eec5f48bdb14222f8a29ec53d17ed0e1e1c388c48a73181c3b186250c56156429c8b3a910f221c4448bad17461ad46ba8cb30c56064c6728b3b8c12475229ec6770a7a1f4a52dca2f165126ae4d582a70196263a51ac5e70485279652d8a9a8443279411089fc941f0a0462d8483919e283c198428193ca28d44fe82810905296e467830b16e1282652d8c9693d717a44f549f3888e00a2431c7a5056d1d2e29087d922e6) (q (ReplayFast.packedGroup 6 0x17fc34384cb092e281c64087d10b1a1f92068c121022d019e02684c70cee12fc3f787cf00ce03440d689a903af13340eb898e835b048417340d180ce013433b8301097e1fbc3b3811909ee28e40b0815b16ea13345bf4067809a131c33b80d10a32019c1a6855080cf0134068889d0d5e06b42638677060212fc3fc84070232019c3e9836515421f4464084cf10f906b610f804d098e0c0434385fb06420d9c16481ad0d561aa20d6c6a1035a0c0c15741ad835a13344ab41d79a4e26ba0d6c677097e1fbc3eb87ed0d4219ac403898d103e26744d18915133e159c3e9913703ae119c1fe8369035a0b6a1b3c11908a220e2190c04d098e19dc06885190642206c1a6c6ff0fa6048455a4321809a034444e84c70cee0c0425f87f9080e1fbc3b3811900ce1f4c1b28aa11a3e21f2068c04d098e19dc25f87ef01a2154434982d58cd604841df40d1809a131c33b8301097e1fbc3e786a10232019c2f285670fa627c41b28303154221f46b08d0680cf181c0688742809b01340338301126a24144b142c58cee12fc3f78767153d09d647082cd13e1054639e844502a101360338677060212fc3fc84070fde1d9c02685ff1a3e258a026c06704ea19dc18084bf0fde19ac02682c505aa26dc23089d10ace315c4b142d58c020b4e33b84bf0ff2101c3f787671a3e2dd2162c06704ea293a026c067009a09d416982c513520b542f285e319bd0b5633b84bf0fda1fbc350866b13e226dc4b488d6858b14a43638d65058a353c18e8a671c42054c09842d380ce09d435082c511ae0abe36a8242852b179463641ad855e0b52033c04d035a252c14d8066835b013408c806708961fec180827510a60a540d68912852b19dc25f87ed0fde1a84335894313e227ec4b48b1a80cf0c0433b84bf0fde1d9c02681190a56060c0b0815b0ffe1da44a582750ff2101c350868700ce055c014811510ca0a5435788cd0c120a1c53f8330852b19dc25f87ef0f56250c4f889fb162a23dc26041158052045415d809f0f5e20443cc865b0566142440485c706aa034c30d879a80cf0c0433b84bf0fde1d9c02681190a56060c0b0815b04ea1fb43508067145a2754155847716e9019e1808677097e1fbc3b3804d023214ac0c1816102b60b4c13a86a100ce0a544f842d38bca179c5af4295957a161c57840678cee1a844038ac713e1013613a8301009a019c169829512420c8465e8905124e148449643218cee12fc3f786a113e217a449385e9123e24a4230817c852b17f433b84bf0ff2101c3fa83c10fde1eac3b38d1f197a0a54694832102ea2dfa190cb7316d2125c4738b4b13ee0e945b742d385a60c84302832b12d614843bc892c865724543bc8926864319dc350832110b22b0c4f843218cee12fc3f687ef0d4219ac2f28d5904860b344b4892885a718041698677097e1fe420387ef0ece0c3668f8cbc85a719dc25f87ef0d420b1446b89f1134626bc2308b9502fb19dc335817c858b19dc25f87ed0fde1a8433585e504860e544b4836680cf013429881190e7e019c14dc5fd13aa199415a82b30b020dec1c58038835b1abc33b84bf0ff2101c3f686a113aa0aac23b81ad120a0c2c4f08330835b294c3bc89f680cf019c02685a7151609d402685a70cee12fc3f687ef0ece1a844ea82ab08ee2a7a033c30104ea01342d386770d42019c4f885e51515019e33b84bf0fda1fbc350866b0d5a27ec58d89691285013613a83010d4219dc02680670dfe0a6c49081ad13e10a6e37f8677097e1fe420387ed0f621fd41e087ef0f561d9c35085ff1a3e0a544f88d290bce2d645ab8b65092e239c5a482c516c10a561ca836702eb172c676406784ea0c04350806702ea06b40dfc775048506b633b84bf0fde19ac2f485e711c22a1c528846102fb34d42e78c5682eb019c39a830080cf046402682750cee0c0425f87f9080e1fbc3b386870ec617fc15d8d1f0cca16041b2802900ce05d40a5c6ab029620ca0bac6a10cee27c42b588fa80cf12fc3f787ab0d5a1abc033832f16a62df48b68afe80cf2dac6768b76809b09d418086a10cee0134389801b0dfe14b40df89f080371c4c350867700360e1458b401b823219dc25f87ef0d4219ac2b382bb0556006c3f3846112ea090c4198779150a150454b404d809a274413a804d0cee2ada026c2750cee0c0425f87ef0ece1a843358119009a05d40be815b1a6a05840c185190486280c2f385cf00ce314a0bec6a1130e28d45af41758bca2a720a5c3bb11c5013633b8301097e1fbc3dc8303009a2e2c5af8b7917062aa4186404d86020c0c13a86770d0e0dbc18d864d009a168c475404d8cee0c0425f87ef0fae087c1818a93157601343f6876102320aec15582d30ace19ac35087e7069a09d419582d507ea0acc33286670bba0d942fd87a70df2027c3d2817502fa151418e832104820a541b183b30536187c0d68129029626f443d84791a790b563c485030c7a095c16a432b88d211945b4432184d608dc35d91eb07b60d8a0bac11906020aec15982b50cc20c8418e81830bf61ffc18f80d302ea07c48f582410c7e18cc660832b0e8919365b5858716b9168e356832e84eb09d4167c121059d14b6389885913e113de27a806c86fb039460b427584ea032c1be44cf86164ac21bec67704ea1e141468121022e1a8440a89f10bd2) (ReplayFast.packedGroup 6 0x20b40618c5d188a125c26c8c0c8187179c26d84d7180e125c403409f898e048406887bf0f8614641538365145e31b2033c05b0036013433b84bf0fde1fd43e783c100ce027c4d0899309b2349c4c189c31232125c1da89c90b1a271204fc4d70729019e263812101a21f0c1b287d311ad016e026801b0cee460408c809f097e1fbc3fc8767080e016c03385ff0ec6347c0b540678cee12fc3fc84070fda1d843f787cf0d42030c36d82431066052c03380cd18b9052e6458b6b089e0c2c3718c028187135c106405b813e0464026918100360c0c02d876302d5016e04f83030cee12fc3f787cf009a030c02d8b5d1a4e2e2a02dc4bf0fde1f3c8c08c8b188a2e5c02d8c1a8187027c181804d2302006c0b5801b09ae027c1818677009a460464e805ba3021f4c1b2886f00b5027e00d804d2302046434384d50ec6354433b809f09ae10d45dc409f809a460433b88930fa60d9402d407d8d42179c49e40578d4212fc04f87ef09ae2e24061401b809a1a8433b80570036248403e86ff11561e4a03ec6a10cee1efc28c82a70f2617a4492401b80ae01f402686a12302006c0b281bf00fa015c0269181003605940d6849d0bd22944156814a835b1a842f380cd0486148c54b890516d5059633b868706060c1c4ee8a590b4606b44c0414b8d1a1fbc3b385e911c22944185815b02fa26f4231828880af01f434687f9080e1fbc22487670d4219dc02b814b0bfe034468f86ff02ca1e4c2f3868d0fde1d9c2ff87f9080e347c5b3416581a21bfc4ad89530b4625840688165092e1ab40eb89548297015c35086770296072c37f87930bca197a0e5c1210e49052e02b804d0d1a1fbc33b814b160e235a0a5c6af0d5a112427381210f8618dc1b28995083226ea02bc04d00fa1a343fc84070fde1eac3b386770d0e460408c80570bfe1d8c15d8d1f0eea19946ae83650052052c54e8d291b0d052e356814b017e2e1c1978b8082971ab457f832f16d5015e026918100fa1a8402b81cb067e052c12141cb80ae01348c0807d0d4219dc2fd81cb0eea0a543c9420d8d42201c0df41cb8d1a1fe420387ef0ece1a8433b85e7019a090c2918c8b1a3e193202bc04d00fa19dc02b8ab88383118c40c80bf11b60ff4272804b01ea066438240cd8d42179c292824280fb1a8433b80cd164201f440b89210f2501f60668b21009a1a8433b91810d121fbc03e879301862ecc2918bc880fb19dc06686a1009a4604590807d13be1a243fa83c10fde112434386af13f62c340d689810b1a21240e584c10a6e0dac537841d045e22120d6c0290bee13bc0e585bb109207843749094819b033440b86a10cee06b43c985e7178906b6066807d0cee1a243f787f707fe1fd437287ab0892013410f81ad12a6070410686ad102e01a44b7420d81a22f520e0c0d102ca1ab440b81c103af1e9c4a8809318d107060688394835b19dc34487f50782125c1da847e819b013403e86772302046415d87630cca0acc3448d5d0fde1fd43fb8365077a1b941ff87ab035a179c41584490d4219ac06682f6835b2ecc05f8bb6819b20ac10f86ad019a02fc5db8be100d22abc3d340cd8d5e1ab45e48bb3174a32cc35a83d1083a064c01e81c0818719ac17b880d0a4a2ee204fc6a117922ecc2f3852313e101a6034888680fb0134350867700fa20fc04f8be91776148c58d8792813f19dc04f8817124206b204fc67723021b9c549407d8cee01f440b81ad00fa01345fb86770d121fbc58384e705a901f602686a10cee460403e809f11de2eec2f38792813f01f42f2804d2302046435086770d121e4c55d87ef0a320d943e7873f00b6083429e407d8cee013402b8bf680b704644ea805b0cce19940eb881080af1a243f787cf0d5a460408c86870ace11ac1b289d50cce19941b7805703ae016c408808f0116030c0668703047d016e04f807d00b5075e1d891eb06c501a635a8cb306d610740c980690b9906b635086d50f25055e08c876903061ffc0ab850480cf1a842f287d308f627c2026c301009a019c0d681d7088a26fa0ebc1ad0242131c17341ad898e19dc25f87f9080e1fd41e087ef0ece1a840eb81ad0cc62a5418385e90b7a1f4412183350aaa2dac2668b7683af075c3a182c90cee075c3a185670bca1f4c1b284bf0fde1f5c17e869283af131c33b812106fe343c413860680cf0134263830100ce075c13a82db051a0abc2f485e711c2133454342af8602013403384c704ea0b6c0eb828d0c460c1c16684cd12510a3609084f3055e0a342f485e7138e134c54342af860e248c2698928851b19dc25f87f10d4219ac12185c109a626aa13ac067009a19dc18084bf0fde1d9c3508275152a21cc18385bd0486227443e427583ae0134263812100da0a341c141d780ce01342638677060212fc3f786a1055e0b3c16d81d704ea0cac42041d78f9e075a16dc52b02321da41be8182855f0abc3a182c9952a1de43e842af898e19dc25f87ef0cd6048415783bf0aa10abe263806c80cf013416d84d9099a019c2638677097e1fd41e081ad05920abc06885ff0d0e26cc1fd8917140e16344d842db809a019c2638677097e1fd41e081ad05920abc06885ff134e189448a8a070b1a2692164c11914721da43b187ff0a090abe33b84bf0fea0f040d680d1098e1a1c24b83670c4a13641fd41ad81a2))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac327848480cf006c33b804d097e1fbc3b3811900ce14c4050809f030d019e033801b009a19dc25f87ef02321d9c51c809f82c2056c5ce4067803619dc25f87ef0f56019c8c0809f019a318462584d72302312c2ff80bf18b1033604f801b009a19dc25f87ef02321fe420387670d0e03342f685ff0ec6347c0148b9a819b027c2ff8677009a12fc3fc84070fde1d9c00d80cd1a3e2e32066c09f0bfe019c8c0801b009a19dc25f87ef0ff2101c3d587670a46033426b8d1f017e2e1204fc01b18ea019c8c0801b009a19dc25f87ef0f9e1fc407e8ccd191e17c41b88525013d03f600d80fd0be2336a07ec52300ce460400d867701fa135c06640fd8a46019c00d867701fa460433b8b71160a3452033c01b009a019c0a881ad18c214840be41ad80ce14940a88677097e1fbc3d5801b035a32bc2668174835b1494026801b02fb135c2ff8677097e1fe420387ef0f561d9c0ba8d1f16f5054600d8c750cee12fc3f787ab00ce006c0a88caf1ab633320a8c67701fb16fc66d40678036019c0688ca080cf19dc00d8067191e312c5048523019b2dc458286a513e1027e666864b06062e32033c52f0236013400d8c751ad623041b280670a46334a033c677097e1fbc3e787f119b6192c1818b9c809b2ffc00dc677013e12fc3fa86e5019a006c026912b1269013603389d90037006c0df817d01fa006c33b8151003601340be8d19135103f6026801b013e019c066817d1a32214c33b86a101fa06b4121880d0c0a24b43bc896a835b027c066817d145103f60eb80fc82fb006c0268119035a013404f8677097e1fbc03380cd2302214c3b386a1058a1cd44068a18819b019c33b809f097e1fe420387ef0f561d9c00d804d0d0e1804066846d02fa030c5008109023a044468f87990af614241b2837b0702171c341831d16ea2564387866882fb033400d816b8232030a066c01b009a019c04f80cd0cee180468c816b135205460a889d082d719dc25f87f9080e1fbc3b386a1061a05ac2af824282d70c0c4b140fd8d420e542a68242819b006c33b81c1013d019e04f801b009a1274033846d019a05ac490844b02fa249c5588677097e1fb43b087ef0d42135c40680fd123d05f633b84bf0fde1d9c35085e90b7a32f4121416b8036019c34389f281fb1d9c185815b1752063407e40cd809a006c033846d0bf219dc04f84bf0ff2101c3f787ab0ece1a1c4f9820d092e030c68f844b02d632f406640fd8ece19dc156815b02fa0b4407e84630c15083623685f905a5072e1418ec480cf027c00d804d0d4219dc03381cb0896248468c81d713e217942f48a1b17f60e220ebc677097e1fbc3b387ed0d42181465e82ad0b7a11dc49341cb80ce072c00d844b013e019c33b84bf0fde1d9c35081d7045e2c6c406820c845f19dc343873d088e0c6a106cb8b0b7a2aaa0ebc04d2302019c16241cb8bca2b0a033c01b0896013400d809f039617e433b84bf0ff2101c3f787671a320c340eb80670bca2742033c677097e1fbc3b387f9080e17e468c830d0d42090c46b873d00cd075e350839513e2179464e41cb8cee070625f87ef0ece14c4050805702321d2c0c340578bca015a04fc979013e006c0dfc5310297046439f829a813f027c026801b1a32052c490883f0d4219dc25f89f10fda2fdc5ea8477055a253a0a5c01b009a04640a581ad89d6059622288388297027c41f804d0036346435086770296277c3bc8a7a829720fc2c7409f809a006c68c86770d0e169c04f8a010186042408e81110af61e64284836506f60e040a5844b0b8e0c7425f86830fde19a43d5845f17aa0d4c24284d90741052e33b86871afa135434487ef0f5603345ea40c38c020aec06186650ddd0336084811d0222126424340c394020aec40886650b3902fe40c838d017d027e026801b013e2fdc33b8d1902a22f5204fc04d003634645ea8bf70cee1a1c2d38d191afa2f9c2318d4d0cd61a243f785670d4221dc4d64067888e254202bc4bf0fde1f5c2b3896d0fa5006e026801b00ae01f4033809f10ca1a8433b858280fb13ac29581190ed2060c072883680cf006c02689e300ae019c490878d0d4222ac121406789d60d9a02bc67700ae12fc3f78767009a019c2ff87f9080e347c00d805b12c5019e33b84bf0fde1f3c026801b0d42278c033833f00fa027c121839511ae349c4cd409f93c6293a03ec01b009a278c33b8057097e1fbc3b387cf023228e40b0815b16ea027c03e80cc813f19dc25f87ef0ece05840ad8b6680fb349c55e406780ae013400d84eb0d420d9c03382eb00fa090c066829480fb0bac33b84bf0fde1f3c181845100fa2654289897a80fb1ee43d587cf1a4e26144dd84d90381019e026801b09d60d9c4f186a1100e0e543c6824280b713ac08c805a80af015c4bc405b8ec620e202bc01b00ae18e408c8a3902c21fbc3dc8bc511fe2f5202bc01b13c6013200dc04d0d42006c02d80571242019c43986ff0485019e03384db11aa090c28c87be80cf04843df851904861c4c27189c680af016c00d804d0cee46040338057097e1fbc3b3807d0186033404f8a8881872a5c2de8b6a80fb19dc25f87ef0ece135c03e8a85013f16f4683405780b6006c026918100ce19dc02b406793f6135c2d883030b49016e00d804d0d42016c033809f0dfe090c2f285e30bce) (ReplayFast.packedGroup 6 0x16415e407d851633ea034c77d0545016e02d89db05de1b2c27e869880b7276c36282ef11960d1202bc2ef1532033a026c3450fd60d0200dc04d00362cb2026c01b129a013402b806900b606b403e405780ae006c4a640578176006c02b851d1639015e05d851900d201340ab84c709f604640c48183094a1fd437286871296045405f805700362b74587912b148902fe05d805700d2013400d868708a200a44cb40bb8176015c03486a1003602fc0be80c31142243a061c01b009a01a402b80bb017e112c0be86a1148624fc3148940817f24fc4a08675019902ee034804d0d42006c343852b0232055c0c181891296131c27d8029022a228451f8af280d3006c0268069017e030c4a684eb023202ec0b2807c8177169c05d40c38036253400d8b2900d2013400d80bf02321a8408f84bf0fda0aec1558477162502fe28c86ab0d5e19ac27a89e30242126c1b284f7128e1eec22689371b1a24ec384894081772cbc4be406980ae006c03480bb1652013400d866b1626284c2228af48177006c02b80bb00d302fc0348b12817f2b941818ad6817705d42d38a3e80d3296c59483711605015e167804d80d2015c28c804d0036032c0a5875680d3013400d80bb0036013402b8069017e04ac0618521148e27ac4f740c3948a27ac4f640bf8036013402b8069017e251c48e89eb121902fe090811280d301a405dca5f1a3204846c68aea80d3146425280690fde048431587cf128e1eec1b288c080d312943f787d70f9e1aac3ab812b0ace25b43dd40678186280452b82b7023a168202bc04d00361a843438057019601a451f80bf017618c4546867313e217a403340bf8036013402b8069147e1a843438af30bd222844f9891c80d3032c34380c302120464088811d0a120d941c080bb094a1fbc3d58487127d015e05f805700361a8403481510bca03f2034c05700361a8403440bf80ae013400d86a11a3204846c68aeb00d32bcc2f28b2880af013400d8a3f00d2045c05f81751672192402b8ae306062b4205fcadd06062b2a034c04d1a3218ac093404d803601340348a7d0f0a287a034c0d100d2006c52f40698036013406880690d422bcc25285e10bce1fbc57b87ab017e2be2034c0d1009a006c3438069133202ec08d817d0bfe125c1da86d3151a03140b7411b947e04643b14069894a006c034811795c20c0c5674069803605d43f787ab01a2013400d8a3f0bfe01a41818acb017e2b32034c04d003628fc08c86870ec6087c3fb83ff0fea1b943f787ab08921ab40688adb15ba00a403440d1822e013400d86a1023604840688a4315e6131c48784e30f860d940c38ae709b62bea0c3c9450d4219ac2f382f907e6136c20c8aec82371a84343888123022bac57985e30bce1eb45804117809a006c08b80d102f9045e00d811b022e28fa026c01b009a22cc44a40679732291a026c6a10036019c0268af314be006c02686a100ce2bcc2638121121e1f0c1b28a5a82fb0aa449c404d809a006c0bac56f15c9049e00d856f116a14e42ac404d809a006c08c80670d422bcc52f8af3098e460455083650c8d013600d804d0606049c5658acf15a2000c56441518ed62c2a093c1190a5e23041b291810036047c3e98b28809b2b6c0268ae281fb297c57940678bca179c57e404d95c2000c56e918115be22d4268858915760db456c401b8036275c33b8151009a12fc3fc840701fa049c357806700361a1c0c3412782a2049c07e801b0cee05f425f87ef0ece25c428c811903ae05d45b1852516e105f65df851f17c90546033801b009a05f40a88931157e219c33b84bf0fea1b943f8866b05be44ac463415181fa054409381ad8a52052a0bec1510896049a0a8c0671156019c00d817d126205420bec677009a12fc3f787ab0ece049c07e806700361a1c295811900fa05d40c182db02c2131c27d815b005221940be8307113234ec5b885a916c505f65478a9b154623dc540417589c215fa093c01b13ae006c34380fd00ce19dc4b3812702ea12fc3fa87f90dca101c0be89f30502120c1858a5d22562e6a0bec78502f905d65f685210a462f3c1c38bbe824f019c00d896701fa0464343867702ea12fc3fc8407024e061e4f98a0e824f19dc25f87f9080e1fdc1ff87ed0ec21fbc3b388790486049c46a82ad0616056c8948c0306660cc416881610496070c0d782270422060c3a6852f0e2e21cc2ab417580ce006c4b380fd0d0e19dc53a88f113e223cc2f789f317f903f607e81750cee013425f87ef0ece006c2958119030605840ad8b93009a19dc25f87ef0ece04640ba852b030605840ad87690126105c033801b035905d60268067003605d44e6881d108a24c433b84bf0ff2101c3f7876703e627c448081d5044105d633b804d097e1fe420387ef0ece019c00d8119043a05d45c986cd15660c2c0ad91290662058411389f10a32060a0bac0670036013408c8677097e1fbc3b381750a6206fc0c381c10a422e340ebc8e902b5070633b84bf0ff2101c4f28a24830f006c033804d043a19dc0e086a7030d070625f87ef03e627c4352890103aa27f20dfc11902ea044e298873f06f2044c3ca41ad94ba08d44fe41878cee12fc3f78d59157d05f659185250a4231820bac713043a211c0a8c8790485019e03380fd8036275a066c4cd0f4605d204fc7cf0f56)) (q (ReplayFast.packedGroup 6 0x1e1a03fc49d00ce41dc83d807f1d8a06e4216841f1e76065c83c41b98182115a03fc059018201fa070cc2b079206e2033c1210037006c02c81d6803701641aa83910ba2023c109906922b241fc2d7803b00ce0ac400d80e083af0d5443141cd9a7205720e1c49d22b107060a08ec4837741dc1a581f920f106e603f8ec4832f0f240bbc0d719ad05ce115905082db3364809416387be12d4257857482a747ec649414d831e03be0a48fd8818303bc076906b1d8a03040209050828f0f2c1e4907520fe053483b40c18dda49340748f3b01de030209ec7df202504de0b481451fb1030683580c120a104c633685eb05e904be3608a6c819b1ddc95840cb8cfa0c7a061cdf71a3901ce5a786be80c7127c1e287c50f160c5426f405d8696104c4388aad012d00de24e8544800f143c1944005804a00dc3298005000e01cc0b6865d0caa1acc1fa9167041646d409786410c5a14340f685ab0262162c1a18b2a800f188496e81f504da0a140f881730b0a04c4005817701a609bc04383f523d6496c0f6820b089601942a480cd03d500160128653027a00943298035006e001c065826b0c36200c098800b02e60c7c42a813704ca05dc16c8005028d001e012865300ba001c0318073837e002a031c65d0caa009401a803707ea459c147820b0b5606e41e2812f0b2a079202ec0250ca600d401b92dd050a09b40f8817302ee01cc098800b01a609bc92d83f5051e0c7c8f581ed041606e409b841100ca110416c819719de051a003c0250ca61acc01b8153000e09b4098805d0e71001e35980070196186c40181310016215439c82650685001e0b6865d0caa00d401b81ed018616142d5839b076e0d64105800b000e02748e3827d02ee05cc92a806282a706ec012865302a60c6c09785b315ea0094329803703ea05b40b18c3a837f00ec18e415382a600a44c441538caa1acc2dc8695025e054c34b41bb8076006a0d7c6c3196106b62fb918d0b01067e0328089087248c2023c1bb008e07ec0f44187860e204a0beceeb0a1e3a6a0bac66f05c505be2c9820e80d3031c06986410e360fb40344169a3ea476c254843f1a8e026a0b2c6c32265055e1b0840a82a341dc21f907c81c3038447e414b8bfe1e5a0a1c4ff007504ee00d811b8392033e00d811b183e033c25f87ef13961eac4d489c11b1604243e340cf8006111401d40038d0a000c00d40cd84ba067a04fc18d02d1000e0e48c1f019e033440a82e50f8e04244d4899b0be2000c1b88a5f013e1fbc31c40cf809a2742066c54f00760bbc067813b09f6098c066818b034e06ac0ae83dd07e2463487190d921da0964878413b85de141a001c0030b0e19dc593412ba0ba41cc0fd90a2809b0134095803b05de0dda095c68500350136026848d0bba0bbc00d404d8d0a20c4343804c824f180c38f411b8cee2532026c11b056a0acc332801b00760bbc3a787c90b021ae4026411f97a6417208ec19d0759046e4ed8cf9003504464f38ac118022b0408d40398222047401c411b84fe29e208bcd1303e904562a385e50b3103ae18182f706121dcc2008d1e81cf039c18283071689039e530830314f1038642d820910fd02ee06980c7054900ee177803a80b717dc2c0405781c208fa01dc0eb05de00ec33082b68077016c02b82ef007613ac09d405b80ae0bbc283805b10620a5c02b86cb05de00ec1a084eb1172057202dc0570d960bbc1a280570d96016c89982ef056e00ec2568293022a039c08b8a57140213ac05d8a410199045e17785c9071e047c38e405b85de016c02b4115819e015a073c5270229015e177813d007645ec17282ef00ae039c364834481cf015c14c80e702361f744188297022e17e417782b70cce196c33280bb1a0a16042e281cf023e04aa073c05705de046c01d83b70d060adc333866501ce19040e785ac80af232c177805682370bbc09386c9068a0bbc09386c9053200ec15e82b70cce196c08d8a730a9104ae1a88a36824f0bbc01d82bd056e199c32d811b11960e7419e411b8236131208fc2b71a8a0acc1424117822e115208dc145097502ee05d8860822f045c14e8456822f1b241778344822b03bc385845882270aec3328cc281cf09840e6407d80fa15da01dc1c90075033617283248077307c01d405d850a09b41a1403b85de03ac07382ef00760b9415b865b0566017436481db068a03341428501089618ec09c91eb000d03f6210845681cf0bbc01d86c90c820d12068d0511e7608a483440af9b3a0af202bc0570679016e365804c807700ec4eb40579b261f8422e403b80760bbc075403b80760bbc15b82b30e46016c3438115050a35146cd8057098e02bc0fe80d101f902be02d803b05de0af408e82b705661c8c3438327022a0a140898d451b360e3c073823d019e41247b08efd0e9202bc80e411585de141c50585011531044e17782b70cc21a1c6cd86cb019e44cc29480ef067100ee177805b0d0e00ec68140d185de0af408e82b70566034207ec8bf01fa2432066ca99019a0cf207ec67710ca1a84485879281d71c8c15e805100fe032406380eb064a282a01dc2b705660af4391811d0076015c22a80d18b6a0dec41882b880770adc33085010aba1b2c2838561007603bc3f940cd82ba050c1cf40cb84e225fa062cc311b2230d2061c2c3187d02fe06f81b68177) (q (ReplayFast.packedGroup 6 0x104060801b08663cec01e907b006e065c24f855b20f9006e01e907b008200dc2a7801b20ee348479d914720f201740348ec519ae065c378849f09460c4c83e8fd90352409c67f813c80d3017400d9077228e41e421c80411a423cec01e907b006e153c00bc1411fb2409c06d801680bb006c024d077007a41ec1e48096803700f401b816707a612b400d84890092112c24980fa80930f4c02c80370182373c3e582e108b100f60628049007a41d4247801a807b03dc01b814f1d8a033c79d803d01b2153c2b0855d204e41f40c980f920f201748098069017e0c9c0208dcf0fbe068c839832d20d61c2c05d406981b200f402e9013011a104c0c9805f0182373c398872f0e5a487492688dd0d9e0264124827720fe0354034906a81f300dc062804909d607e207bc0c1006e03146e783d91abe04e2067c0c1006e01046e780a30cb2359a062c04920ee00dc020814f0aba409c83e80c520ea051427584fd1fb212a407c80031369031601b90270aba41f40a78ec501be41dc1e3804300ee04dc375404989f600da020c04120ea012479d902702f2404c0c680370a56153c0608dcf018a3b1402180df03661cc490e807720fe0f0c1e5869f20f611642188138818b012479d81792026015401b80c11b9e053c83d80c507ba05047ec80cf014e009c22c40cf81ee153c6e78425086241e48a9907d0a1e128421d8328818b053c83d804120ea012479d8179202600dc6e79077078a03142128445086241e48a9814120fa12f424f848a818b012479d8055006e03046e780a7004e030406784588083012479d902702f2404c0c68055006e030421681210082025e8c68ec4808341dc2a78dcf01be06cc398921d20a21d7402083c920d641ec0e98138809304248099027018a3b14024907500b200dc29580c11b9e025c83d848f07ca158c09c842b071e288c22c4097811a03642a780c1012e048483b83c919ae1bb4378924d062606cc18b819120fa41cc30b862720d21d4c835412187a6059c25687cb0052116204bc03d01b2373c208842b012e454c37e907d06260c5a084c093006e14ac3214105a28e41e200bc18f0b86128c00b872c818b012483a80c1029e0fa40a081cc817b4204128906a8093012406d9026809300dc05e907b018a3f640a7804906ca153c7629027031e170c29987310e5e48749268cd7012e2b5483f84110a1605cc83540c5820a02f605e8fd9018a070406ed013006e153c1e58cd70de20c4c67f9026818b02f47ec80ff03420c7a05ec4c7017a12742519077006e01242a780dd012e031437e40dd8252104c83c81b502b902f601b84c70406012406e878b0dfa02f404b90770822104c8b4907881bb00dc2a780c58626170c81340bd86920f14024854f07560e9c2c280bd088242048138533043e1c348358225059641a2031ccd701b21c5201bc119006e030403184251acd018e03180c51d8a033e1f8907e818b3cec062907500c60f0c83f83db20ee0d2406780d900de030482885110c82116c208896503aa33ca067c06320fe0f0c79d8cd70de61d7c376924d0182414406e845b0822033a06ec6210c8218b4835908104a248f2067c96501ba087c0688c2f20d500de0678037020b051483d4037806e41fa070c24901a900de83c806307b641dc21c80c520ea033c0a08ec500860f0c813853f0dd6476c3e2872b006e41f2067d079018a41d403183c31fb241fc1f683db07e241ec83b8ec50946010c664878f0dea14fc81340c580c60f9c83f4017a3b647d41d380170259019e037815c80c7409c031814f019e019c0b18105018a2b54070907f0b6613c4107410580ce41d406084111ace04cc79d40c580c605147ec80cf09e230ac0339075093a03141a481ba818b0484031849d029e3b1403390750086037c03b86ed06221bac0b184c70ee204241b9846109021ea43d8817720ee07e483c817b202604140629077093a131c6e7907d09561ff40b886710b3616442b8417b881247d414888710cf612aa0bbc063029e3b1403390750086037c03b86eb019e05a4456907c82c7033c03180c11b9e053c76280df02c605dc0bf845d169a0e620bbc16300ce41d4031814f1d8a010c06780c11e76257c09980970df6487466b907f15aa03842d984570fba14c421b41639b9e05ec83f869f01c104ce060841108261d9419b885520f1033e031806720ea0484280849d029e05148138ec51fb2037c021813300ee1bac8fa8cfd057e04640678988826703840318121204e05147ec814f1d8a037c280849d00ce03046e78ad520fe12c4316864108ae058c83e908120d6110c12888df20262bbc08240fb8b9241fa031c12100c6234c83d406380c603ec0994063a0fa018c07dc9330d820386060845c80c71a1c83d806720ea409c2a980e100c6081c107907681c3019c83a855300c641dc10d8ec50796031203fc4030822115a033c0c100b2019c83b807f01f641ec0bb907d093e03820bbc0fb00fe04ce2a581a9106903ee09081b90852030403f85011b9e292422e407f818201fc0a7845700fe1274033907709e205147ec902701f33b142168f3b083e41e40bb907f08720d3c06c85d50822372c6e681d7075e16140f286cf031e1bac1d191f508121454099840501f203ec33c85690c220b720f2c5c703b7190428841d79d8a036401e8411061e) (ReplayFast.packedGroup 6 0x20147ec405381be000c7c2803f20fa06ac06086dd0a7e1bb492680531e76034404a40538dda46ec375874700063e1401f81ab01821b74834802b20f2022c2e98691043e420410c8015021500f601e907d013200ac83c92e320ee10e4032808900063e14060855d08ae1174208805315aa053483f86410c5a41ac84080e304a24ba4926842305063cea029d07d01321574060845708ba10a46e7869f20fd00f601e907c808b036c06f81cb1e7500f696a92e320ee00ac83c80031f0a12742598cc900b23f6201bc5b3025d00ae022802b07b2017468b907c8057014c79d902700063e1401590750096011401b8411007a3b1456a806280bb409c0c980531e76000c7c280db008a03041ec80bf093a12dc0518fd90e32054c926854f00ba115a049c05f1fb205247624053884a014a02cd161192501560e2802701c9014e8138045018200dc1ec86b703f1014604d84a90e421e3c36f402b808a014c79d802b015a029a022c045236a3cea022d07b00063e140498045204e036c06c907d00a2404c8a3907508fa01547ec88b10a9e0f8202ac1030ed20f82028d02701b241f483d80510352016420a805480b31cc402c40d980063e14022907b01b6064c2a986d7036610448a3873120ea48b43e2916920ed035e1ec83dd0189033e0018f85034205b481340c58006057a05fc3590d6241fa05dc0d700ed024604883c301260344828822b20d6097c10f803b0e650246828822b20d6000c7c28045012241fc1f3864107d61154762841100c50246828822b20d6024c06880c10122097c10f803b053d02461f48451043e024c0608091185e0342056c3d503f1028e0018f85093a12dc6928fd881233b14828906b0a22041a029c0c1084e1db40488357024500ae1f28357093a000c7c280a70146345c25b907d1fb20674015871922be49343788cd71d8a014c81384e703c6108a053c41f006e409a051c3c30fba07e400180c1083e355c22b88e709c20e3a04fc0031f0a01140608fd901e6063c034849d013e1054086847501461044211801d0dee153c264840920f60fbc280865719ee41dc10d9159041e1b0401283b914d9028e7ec809f082a01a40c780031f0a03cc05190750826183c00e907b0a9e0fbc0dc40a3893a3f64001816702b241dc65f8ca8813f000c7c280db01821bec39884230b861044209854f0da241d2034c0031f0a03cc0228619192500f620880031f0a0fd420f842500ba41d479d86fb0dfa493404180db24120c4c0349013007a05240da8fd9093a324a034c0031f0a131c07a8cff013e22a40ca80ee807b000c7c2803d034a077424e84b300cf324c7ec403da0ee01940018f85018241f40a88193002e4ba401582491fb2068442a4037a0ee03046e7803700ce3b141f78cbf08b2115c83e803d1e76013c05380270389019e06f80670de20c4c060806908ae02661f6907e80d3153c2ae81b3032641f2033c0df00063e1401f806f018201d403b83c308b2076c83f4037a0ee000c7c280371d8a00fc06f80670e62487403b914715a9019e83b80371d8a037c0018f85007e404c0c684c707ea03040d9854f08ae0f0c1f2807719b241d4375921d1152476c8fa8059032a1b7c7ec81a902a100de809800301820fbc65f845720fa158401b8f3b009e060c052405580063e1407a907b0c1e015202ec0031f0a104421284231e750166060885500063e1439380ad00b241ac370826305f501660c680c110aa0164840805d22ce41da02ec18d010a01942208d5480b30994138906b008641ca02ad14720e9014600184c702b1010e0718318807b153c01e902680832004828403d810610fc03280031f0a03040c980db0c2a06cc124873110aa48240d08fd9095200aa01bc0031f0a0114041843f00ca153c0cc902701b633fc29986150e5e087c12491e1015a0814205821720d1006e3e289910c1d005e24f84a901de41ea001c00300a23f6400b9075007a41ec0a08ec5079601248134003803641dc0288fd9002e41d401e907b006e153c378831500aa01048ac849d02823b141e584df006e006c83b9159095a000c225804d01f5010602a86ed0622006c83b80511fb2005c83a803d20f60104060834706ba0d641ad907902823b1483f80431ace14ec79d4043802e41d40288fd9006e00f40a08ec5008641ec1e5841108960dd42b984c301f6196c0d740558182010401b84451ace3cec378831300a23f642a7902719fe1d548094051825201547628051003641dc0608cf080ab00f40334049808614fa00dc017008200dc0608dcf0036012479d8055014601647ec80ff089614240b2844501f5016600d8037007a41ec00b9075078a128c02c84451855016601e81290036030402080491e76028c300839b006e373c8a984bc8093006c01e907b002e41d41e2839b008200dc2a7844500923f642518c2b097a150c3ef902700b2404a00dc0c10082359c79d839b007a41ec01b854f00923f64251801b02a2409c02c8101202501666c28cfe809300f483d801720ea0f1402081411d8a335c37591db0f8a41f408180dc803700f483d801720ea0f1401b854f09461b7c3c583150006137a00bc01b20ee012400b81048093012400dc037003614a424886bd00b20d541cb8c8307ae28ea00bc0410182006c2198f3b006e00f483d854f0872017400b8ec480bb)))) (q (q (ReplayFast.packedGroup 6 0x11d400d8007005641e400490750696000c7c2804b000210ec0c9803f1e76010483b8045033e00c4916921d2402100c1b5802f80ee33240178ec4808300ac83c843b00063e140608dcf007a127425b80a31fb21c6408e92010a9e01fa01fc34b0826108c5568402807b4564012803f008210bc01e4041807e115c22c87b5014900fe2188d5f0fb500f609c86bf08ba1b042804031800e00ac83c80010876064c0448065008a4ba200ac0031f0a002483a804b000200ac83c8031202603d4287801502190076209801c802f2b540a4801700cd00d606f81ca806300c400380031f0a002483a804b005641e4000843b03260224762805f01be043c918403182c2006c015907905063cec0a4809e803700ac83c800920ea00040018f8520f6006c80991a30085006e07a850f0c1e00560e38cc4800f00040608007093a0054762801b005e340483b402f802e000200dc3dd07de41dc24f907a802b001c000801501ae41dc24f809920f500560378007093a00246e7801515aa41fc10785930b2e4204495825d04ae41cc6cf9068802b00240378007093a092400190750002030400d907722b200c406a801502a9006e0018f85009602c403b86eb049200ac83c843b075205a42c28fd9007a41ac00d86350c39006e840860d20fe00bc61f4015805641e40d08cdd019d001e05880031f0a002483a804b005641e401a8fd9000e3b1400a80c5003641dc56a80ba8037092406084b722b2083c018870720fe41cc2c9825d210100560018f85001241d4025802b20f2000421d83c300ee1bac37891db062a1b7c83b83d920f6154c4054007805641e40049075069600040018f85000e0f0c1ee83ef20ee137483d4007806a3f640018f85000e03d400a9012800f00d47ec803d20d6414405c80b1001241d40008193005641e4003906904ae06f484082d7039e0c4c2a781b2800f00d47ec803d20d6092400490750002000c7c2808f000e420412e9073034e145c83b801b029241ea003c02b20f2000421d87c1039e06842a78007202500f6060824f0496094483990692102023c36c4035801241d40018f850002324c01a8ec500d23cec14180031f0a03cc015907908760f0c1ee805120ed00d68af86f124121cc4058824900063e140049075009600040c980c100ee01d41e1907f005e11742a781b7064e09e438d906a805f190431680bc8013000c004918d02a900268c680092346404a00ac1a1011a030407040099d8a037c0018f8500be00ac83c80010876064c044850f03a23314394802f05821cb412481b1064e09e4835871b1a890006015907900063e1483e803d001210e421e90772102005401a8ec5007e14fc37591f5000241d41e9874106aa3f640e18c92800341f401e802b20f2002421c9077087a420400a907b00063e1401a8ec5007e14fc37683110dd61d1c060847d06960dcc20983f907ee3cec66c808b2026069400087c120d201048354035a0fa00f40159079001210e483b83dd008606a425c9159006a1a1409f40438006056200ac003078641fc0b784b902b100260049081007a41ec00a81471d8a010c8c6907480870024840803d20f600540a38ec5078641f41e2907720fe01540b78f3b093a12e40348fd8802b0024840805320e6064401e907b20fa00ac83c808900063e14060804f1d8a00fc06f853f002a1bb4378824f04aa4934189906b0002010c0d28f3b202608dc38885d320e9013e004908100a641cc01e907d0006030402e8063009e095402c800080c700f483e806520ee01847ec84b920f6000c7c28cc707ba456483a847108fa229202ed07d007a000c06d80e31e7641ac04587c100b306a40ac404f801242040299073032200ac83c808925d24934207872d009e010e0c880031f0a13e402181b1043e41ac193870c802b017c02e4009802a3cec0018f8501b6002483a805320e609740c8803d20fa00ac83c808902b2331c83b806525d2493404884f8802b002483a907d0182373c02c83c30ba610b400a405980a641cc12e8191005641e404480031f0a0164762805f007e037c02ecaa50a7d0166004907520fa03046e785d3085a0fa400acd5f22a6115a004c05320e609740c8803d20f600ac83c808900063e141b2847d00923b1400a800900ca41dc02c8f3b00aa017420881c515420f74452405d805641e41a580031f0a012c1b9878303ce043202cc413079d00560159079011200f483d805320e6064412e80491d8a000c7c2801500aa3cec06d84131a464ba202ac3c3050500560159079011200f483d805320e6064412e80491d8a005406d804f9e76077c83f4015805641e4044819104ba0124762834b00063e1423e804b24624ba43b784150f02490c39683730822104c79d804f01ca087c021860f20d60054468821920d1012602f83cb01be2a940244053807a000c0af80031f0a00f483d805320ea11f483e802b20f2030402a908101e21a4479d808d08260f3c07a901280ab000c7c2805320ea012c83e81ab01821b74834802b20f2095c02a8627011a022c80981811e76203c20988c280ab00ac83c90690bae41d40018f850182373c835907f07e241440de880106761d4479d80790f66104422b805508b1014e04b907d0356030436e9069007a41ec01590790112000c7c280df00a60f240a390772102059c6638257093a) (q (ReplayFast.packedGroup 6 0xc0c474806c80130c740308005003600242d380650542030a004c021008100160258685007e0024011846f000a01443b8801b0016017418182f524be04640c1816102b6010a002c31d004e169c2288004804717ec011400980a2019c026800908de00c4029802b04f6010402e801b0042017c118404d80620174028877100360104029866f00d2061a010c51d0019006e00d80210099008e02d80228043179c019401b8036169c01f401b803600742f98030803700fc00d84470041013e4348cb6802300448c0803e8093002c02485f1009e0072024c5310099002e28c800d0a5e012c028800b0d46010402980310cde01240c3400b8016012624680608017012400686a30a5e1464005804100c6210a005c519001a1a8c297800b08de1af424680eb0085013e2fa85ed0062002c027404980960c0c028403d80ae0164143803c808b011429a804880ab146c28f805480530c0c2674021804200a2036c6a51af501a63428060803b0074670402b803a00aa00dc01d0035019e00e80e680cb00740884063803a360a030c01d1621017e00e8c4680bb007447c405b803a242202cc01d1785015e00e8c7680ab00746324053803a28f2028c01d1809013e00e8cea809b007463c404b803a2e82024c01d1975011600e8cd4808700745984041803a329201fc01d13b500f600e8a1c807300745134035803a328a019c01d19d100c600e8ac4805b435c869850f2031009614380cc8047008c012402b947a07546704025992a044c2be856d0071008617980208047190401185b90b7600a469082468047016c2b6814b140200e42db400f801e0122010c6c10b7200c200bc6c10eb1004617987bc801b004400689c080230074665400f8d0a003c00887ef0c7221aa008c02111061d9c00b808502b60042010c8c9011202143dc877b11c9005e44f80170236003a00bc2e5113d005636184fd0029003e007882e80230e4c435400f920e008c00b800f091a220c42e889f0e020214435830b05fe1d9c3b988cf1095003e012802110be020c04480871e8e003c7ac868f0c2d003e0448021010600940088f6d0056217c8d18f1d005a3dac69f8d41001e02dc05980b5010a00d424e822d113e220c47288bd1076232401e830b0606118c09a8d8f0466049a008c02b004a008442f91a3005a022404185d91eb2004433f8033097a131427684730eca0c7a019c49d0112020c42f91a31e3a021c7a382cb015602dc04480830b0a167c0cd8f408023009404180890042217c2ec8f5923463c740168f6b11b212a42508f631ed2004427f820e8023020c0448011001e02cc05a85850b3e3d04163873703dd00ae0128089010600846a18a4b120605ac0168f6b1a8200d4116889f1106239447a8771060600cc09840218056020c0128087005a3d245388d311a6600d4476889f1106239401083030a3600cc0b58a4b11ea04c4481402b8cfa1e840158025010a020c792889f11060c2c43582e91e4500d646c88ed0a6a2392016c02522ae152406381a50352217c24a81850a8a0d7c27680fc804b00941e68035005a1b0439d87710142220c44f88bd119200f4181866f05ea17c400588f4804b02844818085011223b447288bd004a13a4116879f0bb6232201ec8e50067497c3db80850112021c2538883113e19446214025810a0224041890311ca236420d879104e500868d191690cfe0bb40ab4017804602140448087002e00943e68021047600cc80a803582f2313a019c0250d8634bc8f540218d860094697802123d6365a010c4fd0d8614ac2b28083011200cc42f80250f9a3cdc11c8f4f043e00d47ac885f034a020c044854f007a3d04798802104ce08040768e66807b153c044808303f60084798403580e209a43ce868100ad00ce295802b030900960448083010e00b40128d330056350a012c02d00660284947809d169d005e0448083010e005c01692912421005e01187cd0232009400b84310ed100be10a82b30575005e27e87cd0bc201b40178035007a0394295824d040e005c6a58c66807b04643b44035806a0e3a012c445023214ac0c480810fb600941798122806b1b0c2bc82f3006334b434b402f8106021c69d888910a2285445388a3060e09ec03d817480571a2c0654023920e007e0a182f0803b1a1409d401b822a31cc0b5886c802f1a7c03e400b80161eba002c005185100561798698801b0bcc2ee4009809a0022005c5b91665002600485b91666276a004c5f70afa002432e85f7027100262fb8009004a007c0118039129215f2004c4510d8e00242b28527089617dc1224009889647ac2fb86c708a2114c2ad800b0c5a19040049152801717dc4e7865d22a500262fb86450b721974006800b005206b40d587e9015201cc36e8240800f07fc7714003822e00068138001032600ac83c80031f0a002483a804b000e006c00a83c307de0f64762907701be01dc90e819e802b006c003800920ea00040c9802b20f2000c7c28031002a3cec06d84130846007437d86f70a6a48246358c930125005600d8007001200040c9802b20f2000c7c2801520ee01140cf802f2412005a00ac01508ea006c003802b20f2000421d8193011203046e7803d096e028c7ec915f00c200d4160402f800e000c7c2800920ea012c0008193005641e4022819f245a48740174031802a) (ReplayFast.packedGroup 4 0xc2c281f70002006c0088cb9002645f40114025800a161401284ff000a000c34e861c804b0094001858503ee000400d801122fa32e41ed90cc804b00440128027196a00a401583db21e100ae2a983db21d900a61ed903a804f13fc0024025800a000c2c281f7000200444578cb509fe00040358553206e162c81e4023800201ac45784a11b29000e00685dd0006034c010801b0022152486580250046009c8194003804a000a013c0050036004400584f12192154c67a4025800a032400881d9006e1172005c00b03c2013a011c005004645ec06980110a92006c18e90cb000a13c400d90c9002240cc2a98b268047034c0088549003600748658021863a007e00f80048037001400f801a803b20f4593401b8d0a17746bf4015881a28ca008c0150009002e51585351461002600480ed015d00261798005807e00143c280050046003400480550036007401f88c5009600cc1b28303145d002601f8021004a00340058005002201142a28009024a1a14017831d00be426a012c62b0009008e01f802189ee001200dc00900a1002e0348009839200fa002c03f039200fc246804b00a2010c004800b0ee20c0c0308005023228e40b0815b0ece1dcc198803d0a4a00d4014803880170184002804902320c0c00d800b0cde00d401280388017))) (q (ReplayFast.packedGroup 3 0x142c28c250c39003600d85850c5e4332005c005001645ec18e80050b0a002c006869b000607dc000801b07b632e2006c0050446000c30e400b800a161400180270d3a18740138025000616140fb8001003600440118019001645f42a590cf2192431c2ef818b2066096c21e90c3001e43341f18ee2801700142c28025004e008c00c82f10006006c00587ff0026405c86390cb0a1e0032005c025004e008c2c2801b0052002c8648feb0942432a005c005000607dc000825b00320bc400883230bbe062c0d1800d005a002c87590f121ce40e41f1843d001e05f2005c00b003900a67fb90f3094243ba011c00505e2) (q (ReplayFast.packedGroup 2 0x140ec80018006346c00381bf0016000c0028001006e00ec008861308ba03a400d8f532146011c82e4007800607dc00081bf0036002401d800b219a1c6c0038a328017000c00d858503ee000400581bf001e083c0068cb8801f002c0df8009000616140fb801b001e433c009811f0029004e6128004801f) (ReplayFast.packedGroup 1 0xa0bcc39180210016000c00d800703ee000400f85dd123604ac129811e8003001400b8000800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37583 : (runProg 6 (evenMask 217) (s37583,get4 s37583 0) p37583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h103 h104 h109 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s37583 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,Z7269,(R u1 Z4 1)⟩,⟨Z982,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z982,Z982⟩,⟨Z1888,Z5650,Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6520,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z194,(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7596 u28 28),Z194⟩,⟨Z1197,(R Z5254 u117 117),Z1197,Z1197⟩,⟨Z2159,Z5758,Z2159,Z2159⟩,⟨(R u121 Z3048 121),Z6747,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4726 u63 63) u127 127),(R Z7796 u52 52),(R u65 Z418 65)⟩,⟨Z1472,Z5461,Z1472,Z1472⟩,⟨Z2289,Z5960,Z2289,Z2289⟩,⟨Z3380,Z6865,Z3380,Z3380⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4994 u14 14) u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1750,(R (R Z5559 u93 93) u109 109),Z1750,Z1750⟩,⟨(R (R Z2611 u82 82) u122 122),Z6248,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3635,(R Z7079 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4082 u14 14),(R (R Z7398 u80 80) u82 82),(R u65 Z21 65)⟩,⟨Z1077,(R Z5150 u84 84),Z1077,Z1077⟩,⟨(R u104 Z1952 104),(R (R Z5671 u63 63) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2878,Z6588,Z2878,Z2878⟩⟩,⟨⟨Z293,Z4470,Z7663,Z293⟩,⟨(R Z1230 u84 84),Z5278,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2196,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6780 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4924 u14 14),(R Z7849 u52 52),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5489,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2360 62),Z6028,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,Z6920,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R Z5014 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1770,Z1770⟩,⟨Z2660,(R Z6316 u80 80),Z2660,Z2660⟩,⟨Z3672,(R Z7133 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4166 u84 84),(R (R Z7459 u52 52) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5209,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2923 104),Z6664,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u7 Z317 7),Z4566,(R Z7728 u52 52),(R u7 Z317 7)⟩,⟨Z1352,Z5310,Z1352,Z1352⟩,⟨Z2239,(R (R Z5828 u109 109) u117 117),Z2239,Z2239⟩,⟨(R u126 Z3301 126),(R (R Z6804 u52 52) u82 82),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4957 u14 14),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5517 u93 93) u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2427 u63 63),Z6079,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3503,Z6965,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R (R Z5035 u14 14) u63 63) u109 109) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1817 u103 103),Z5605,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2713,(R Z6392 u82 82),Z2713,Z2713⟩,⟨Z3756,(R Z7168 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4316 u93 93),(R (R (R Z7529 u28 28) u52 52) u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5233 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z5734 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),(R Z6721 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4642 u109 109),(R Z7751 u28 28),(R u7 Z340 7)⟩,⟨Z1391,Z5436,Z1391,Z1391⟩,⟨Z2269,(R (R Z5862 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3326,(R Z6837 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z599,(R (R Z4976 u14 14) u93 93),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5537 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2491 104),(R Z6176 u80 80),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3572,(R Z7014 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z926,(R Z5063 u84 84),Z926,Z926⟩,⟨Z1853,(R Z5625 u109 109),Z1853,Z1853⟩,⟨Z2772,Z6452,Z2772,Z2772⟩,⟨Z3829,(R Z7225 u52 52),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,Z7275,(R u1 Z9 1)⟩,⟨Z1032,(R Z5120 u84 84),Z1032,Z1032⟩,⟨Z1897,Z5654,Z1897,Z1897⟩,⟨Z2829,(R Z6536 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4423,(R Z7610 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1201,Z5261,Z1201,Z1201⟩,⟨Z2171,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2171,Z2171⟩,⟨(R (R Z3092 u52 52) u64 64),Z6751,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4732 u63 63) u127 127),Z7802,Z440⟩,⟨Z1553,Z5466,Z1553,Z1553⟩,⟨Z2304,(R Z5976 u82 82),Z2304,Z2304⟩,⟨Z3386,(R Z6872 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5000 u14 14),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1756,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1756,Z1756⟩,⟨Z2631,Z6264,Z2631,Z2631⟩,⟨Z3645,Z7100,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4102 u14 14),(R Z7415 u80 80),(R u65 Z25 65)⟩,⟨Z1082,(R Z5158 u84 84),Z1082,Z1082⟩,⟨(R u104 Z1961 104),Z5678,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z6604,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z297,Z4478,(R Z7693 u28 28),Z297⟩,⟨(R Z1234 u84 84),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2207,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2207,Z2207⟩,⟨(R u62 Z3182 62),(R Z6786 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z493,(R Z4928 u14 14),Z493,Z493⟩,⟨Z1608,(R (R Z5498 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u126 Z2388 126),(R Z6048 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,(R (R Z6932 u80 80) u82 82),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5020 u14 14) u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z5591,Z1788,Z1788⟩,⟨Z2664,(R Z6336 u80 80),Z2664,Z2664⟩,⟨Z3707,Z7145,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7466 u52 52) u80 80),(R u1 Z42 1)⟩,⟨Z1129,Z5219,Z1129,Z1129⟩,⟨(R u104 Z2069 104),Z5712,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z2940 57),(R Z6696 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4587 u63 63) u127 127),(R Z7737 u28 28),(R u71 Z321 71)⟩,⟨Z1359,(R Z5420 u93 93),Z1359,Z1359⟩,⟨Z2243,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2243,Z2243⟩,⟨(R u126 Z3305 126),Z6811,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4961 u14 14),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1663 1),(R Z5521 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6100,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3519,Z6979,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),(R Z5039 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z5610,Z1827,Z1827⟩,⟨(R Z2718 u84 84),Z6408,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3762,Z7180,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4366 u63 63) u127 127),(R Z7568 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),Z5237,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R Z5739 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6727,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4666,(R (R Z7757 u28 28) u52 52),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u90 Z1424 90),Z5444,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2274,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2274,Z2274⟩,⟨Z3339,(R Z6844 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z621 u14 14),(R Z4981 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1718,(R Z5542 u93 93),Z1718,Z1718⟩,⟨(R u57 Z2518 57),Z6192,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z7023,Z3596,Z3596⟩⟩,⟨⟨Z940,(R (R (R Z5072 u63 63) u84 84) u127 127),Z940,Z940⟩,⟨(R u104 Z1857 104),Z5632,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2781 62),Z6468,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3839,Z7244,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3899 u14 14),(R Z7292 u52 52),(R u1 Z13 1)⟩,⟨Z1046,(R Z5128 u84 84),Z1046,Z1046⟩,⟨Z1924,(R Z5659 u117 117),Z1924,Z1924⟩,⟨Z2838,(R Z6548 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4431,(R Z7616 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1207,Z5265,Z1207,Z1207⟩,⟨Z2180,Z5771,Z2180,Z2180⟩,⟨Z3116,Z6758,Z3116,Z3116⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4908 u14 14) u84 84),(R Z7815 u52 52),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1564,Z5471,Z1564,Z1564⟩,⟨Z2313,(R Z5992 u28 28),Z2313,Z2313⟩,⟨Z3413,(R Z6883 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5004 u14 14) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1760,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1760,Z1760⟩,⟨Z2642,Z6284,Z2642,Z2642⟩,⟨Z3656,Z7110,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4120 u14 14) u63 63) u127 127),(R Z7437 u80 80),(R u65 Z30 65)⟩,⟨Z1098,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1098,Z1098⟩,⟨(R u104 Z1966 104),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2912 104),(R Z6624 u52 52),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4510 u63 63) u127 127),Z7706,(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5297 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2220,Z5799,Z2220,Z2220⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z6791 u52 52) u80 80),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4933 u14 14) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5508 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6055,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,(R Z6940 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5024 u14 14),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1793,(R (R Z5597 u63 63) u127 127),Z1793,Z1793⟩,⟨Z2695,(R Z6352 u82 82),Z2695,Z2695⟩,⟨Z3716,Z7151,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4207,(R (R Z7491 u28 28) u82 82),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),(R Z5224 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2073 104),Z5718,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2947 57),(R Z6712 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4603,(R Z7741 u28 28),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R Z5425 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,(R Z5847 u117 117),Z2248,Z2248⟩,⟨Z3318,Z6818,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4967 u14 14) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1674 1),(R Z5526 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2458,Z6120,Z2458,Z2458⟩,⟨Z3525,Z6989,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5046 u14 14) u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5614,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2729,Z6416,Z2729,Z2729⟩,⟨Z3778,(R Z7198 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4392 u93 93) u109 109),(R Z7586 u52 52),Z157⟩,⟨(R u71 Z1175 71),Z5241,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5747 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,(R Z6733 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z387,Z4682,(R (R Z7766 u28 28) u52 52),Z387⟩,⟨(R u90 Z1433 90),Z5448,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2278 76),Z5890,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3355,Z6849,Z3355,Z3355⟩⟩,⟨⟨(R Z647 u109 109),(R Z4985 u14 14),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1729,(R (R Z5547 u93 93) u117 117),Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6208,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7034 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1863 104),Z5636,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u62 Z2789 62),(R Z6488 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3860,(R Z7253 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3967,(R Z7354 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5141 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1945 u40 40),(R Z5664 u109 109),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6568 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z270,(R Z4453 u117 117),(R (R Z7650 u28 28) u52 52),Z270⟩,⟨Z1223,Z5271,Z1223,Z1223⟩,⟨(R Z2187 u122 122),Z5776,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3120 u122 122),(R Z6764 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4914 u14 14) u84 84),Z7827,(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1579 u63 63),(R (R Z5480 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2348,Z6008,Z2348,Z2348⟩,⟨Z3424,(R Z6899 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),(R Z5010 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1764,Z1764⟩,⟨Z2649,(R Z6300 u80 80),Z2649,Z2649⟩,⟨Z3666,Z7121,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4146 u84 84),(R (R Z7450 u28 28) u80 80),(R u65 Z34 65)⟩,⟨Z1106,(R Z5190 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1990 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2917,Z6644,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z312 7),Z4542,Z7714,(R u7 Z312 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5303 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2233,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2233,Z2233⟩,⟨(R u126 Z3201 126),(R Z6798 u82 82),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4953 u14 14),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1641,(R Z5512 u93 93),Z1641,Z1641⟩,⟨Z2408,Z6072,Z2408,Z2408⟩,⟨Z3489,Z6959,Z3489,Z3489⟩⟩,⟨⟨Z811,(R (R Z5029 u14 14) u109 109),Z811,Z811⟩,⟨(R Z1813 u103 103),Z5601,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2703,(R Z6368 u82 82),Z2703,Z2703⟩,⟨Z3735,Z7157,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4242,(R Z7518 u82 82),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z5228 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R Z2079 u103 103) 104),(R (R Z5728 u109 109) u117 117),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u121 Z2956 121),(R Z6717 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4619 u63 63) u127 127),(R (R Z7746 u28 28) u52 52),(R u7 Z335 7)⟩,⟨Z1375,Z5431,Z1375,Z1375⟩,⟨Z2256,(R Z5858 u117 117),Z2256,Z2256⟩,⟨Z3322,Z6832,Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z4971 u14 14) u93 93) u109 109),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u65 Z1698 65),(R Z5533 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6148,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3546,Z7003,Z3546,Z3546⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5055 u14 14) u63 63) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1849 104),Z5618,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2738,Z6436,Z2738,Z2738⟩,⟨Z3805,(R Z7217 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4406 u93 93) u117 117),(R Z7591 u28 28),Z164⟩,⟨Z1187,Z5245,Z1187,Z1187⟩,⟨Z2145,(R (R Z5752 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z6741,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4706 u63 63) u127 127),Z7773,(R u1 Z401 1)⟩,⟨Z1459,(R Z5456 u109 109),Z1459,Z1459⟩,⟨(R u76 Z2284 76),Z5918,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3373,Z6859,Z3373,Z3373⟩⟩,⟨⟨Z683,(R (R (R Z4990 u14 14) u63 63) u127 127),Z683,Z683⟩,⟨Z1743,(R Z5553 u93 93),Z1743,Z1743⟩,⟨Z2598,Z6232,Z2598,Z2598⟩,⟨Z3619,(R Z7051 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z969,(R (R (R Z5107 u84 84) u93 93) u109 109),Z969,Z969⟩,⟨Z1874,(R Z5643 u117 117),Z1874,Z1874⟩,⟨(R u126 Z2812 126),Z6500,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3864,(R Z7263 u52 52),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R Z7270 u52 52),(R u1 Z5 1)⟩,⟨Z1023,(R Z5116 u84 84),Z1023,Z1023⟩,⟨Z1893,(R (R Z5651 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2825,Z6524,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4419 u63 63) u93 93) u127 127),Z7605,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1198,(R (R Z5257 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2160,Z5759,Z2160,Z2160⟩,⟨(R u121 Z3058 121),Z6748,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4727 u63 63) u127 127),Z7797,(R u65 Z424 65)⟩,⟨(R u62 Z1504 62),(R (R Z5463 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2297,Z5964,Z2297,Z2297⟩,⟨Z3382,Z6866,Z3382,Z3382⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4995 u14 14),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1752,(R (R Z5560 u93 93) u109 109),Z1752,Z1752⟩,⟨(R (R Z2612 u82 82) u122 122),Z6252,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3637,(R (R Z7080 u52 52) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4086 u14 14),(R (R Z7400 u80 80) u82 82),(R u65 Z22 65)⟩,⟨Z1078,(R Z5151 u84 84),Z1078,Z1078⟩,⟨(R u104 Z1953 104),(R Z5672 u109 109),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2882,Z6592,Z2882,Z2882⟩⟩,⟨⟨Z294,Z4471,(R Z7688 u28 28),Z294⟩,⟨(R Z1231 u84 84),(R Z5281 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2198,Z5786,Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6782 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4925 u14 14),(R Z7851 u52 52),(R u90 Z483 90)⟩,⟨(R Z1604 u127 127),Z5491,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2362 62),Z6036,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3441,(R Z6922 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R Z5015 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,Z5587,Z1771,Z1771⟩,⟨Z2661,(R Z6320 u80 80),Z2661,Z2661⟩,⟨Z3675,(R (R Z7135 u28 28) u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4171 u84 84),(R Z7461 u80 80),(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),Z5211,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5709 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u104 Z2924 104),(R Z6668 u52 52),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z318 71),Z4570,(R Z7733 u28 28),(R u71 Z318 71)⟩,⟨Z1353,(R (R Z5311 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2240,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2240,Z2240⟩,⟨(R u126 Z3302 126),Z6806,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4958 u14 14) u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5518 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2434,Z6080,Z2434,Z2434⟩,⟨Z3505,Z6968,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),(R Z5036 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R Z2715 u84 84),(R (R Z6396 u52 52) u82 82),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3757,Z7169,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4319,(R Z7542 u82 82),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z5735,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6723,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4646 u63 63) u109 109) u127 127),(R (R Z7752 u28 28) u52 52),(R u7 Z342 7)⟩,⟨Z1393,Z5437,Z1393,Z1393⟩,⟨Z2270,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2270,Z2270⟩,⟨Z3327,(R Z6839 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z615,(R (R (R (R Z4978 u14 14) u63 63) u93 93) u127 127),Z615,Z615⟩,⟨Z1706,(R (R Z5538 u93 93) u117 117),Z1706,Z1706⟩,⟨(R u104 Z2497 104),(R Z6180 u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3579,Z7016,Z3579,Z3579⟩⟩,⟨⟨Z928,(R Z5068 u84 84),Z928,Z928⟩,⟨Z1854,(R Z5626 u109 109),Z1854,Z1854⟩,⟨(R u62 Z2774 62),(R Z6456 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3830,(R Z7238 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R Z7276 u52 52),(R u1 Z10 1)⟩,⟨Z1034,(R Z5125 u84 84),Z1034,Z1034⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5655 u109 109),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2831,(R Z6537 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4425,Z7611,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,Z5262,Z1203,Z1203⟩,⟨Z2173,Z5768,Z2173,Z2173⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6754 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R (R Z4904 u14 14) u84 84),Z7804,(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨Z1554,Z5467,Z1554,Z1554⟩,⟨Z2306,Z5980,Z2306,Z2306⟩,⟨Z3388,Z6878,Z3388,Z3388⟩⟩,⟨⟨Z705,(R (R (R Z5001 u14 14) u63 63) u127 127),Z705,Z705⟩,⟨Z1757,(R Z5566 u93 93),Z1757,Z1757⟩,⟨Z2632,Z6268,Z2632,Z2632⟩,⟨Z3647,Z7104,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4114 u14 14),(R Z7416 u80 80),(R u65 Z26 65)⟩,⟨Z1088,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1088,Z1088⟩,⟨(R u104 Z1962 104),(R (R Z5679 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),Z6608,(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4486,(R Z7694 u28 28),(R u7 Z302 7)⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨Z2210,Z5796,Z2210,Z2210⟩,⟨(R u62 Z3191 62),(R Z6787 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4929 u14 14) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1609,(R (R Z5502 u63 63) u127 127),Z1609,Z1609⟩,⟨(R u126 Z2390 126),Z6049,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,(R Z6933 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5021 u14 14) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1789,Z5592,Z1789,Z1789⟩,⟨Z2665,(R Z6340 u80 80),Z2665,Z2665⟩,⟨Z3708,Z7146,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7470 u80 80),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2070 104),(R Z5713 u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2942 57),Z6700,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4590 u109 109),(R Z7738 u28 28),(R u71 Z324 71)⟩,⟨Z1360,(R Z5421 u93 93),Z1360,Z1360⟩,⟨Z2244,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2244,Z2244⟩,⟨(R u126 Z3306 126),Z6812,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4962 u14 14) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1666 1),(R Z5522 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6104,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3521,Z6984,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5041 u14 14) u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z5611,Z1833,Z1833⟩,⟨Z2722,(R Z6409 u28 28),Z2722,Z2722⟩,⟨Z3763,Z7181,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4367 u63 63) u127 127),(R Z7578 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),Z5238,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2105,Z5740,Z2105,Z2105⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6728,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4670 u63 63) u127 127),(R Z7763 u28 28),(R u71 Z366 71)⟩,⟨(R u76 Z1426 76),Z5445,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2275 76),(R (R Z5872 u63 63) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3351,(R Z6845 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z623 u14 14),(R Z4982 u14 14),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1723,(R Z5544 u93 93),Z1723,Z1723⟩,⟨(R u121 Z2535 121),(R Z6196 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z7024,Z3609,Z3609⟩⟩,⟨⟨Z941,(R Z5089 u84 84),Z941,Z941⟩,⟨Z1860,Z5633,Z1860,Z1860⟩,⟨(R u62 Z2783 62),Z6472,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3854,(R Z7248 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3903 u84 84),(R Z7322 u28 28),(R u1 Z14 1)⟩,⟨Z1047,(R Z5132 u84 84),Z1047,Z1047⟩,⟨Z1931,Z5660,Z1931,Z1931⟩,⟨Z2848,(R Z6556 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z247,Z4432,Z7627,Z247⟩,⟨Z1210,(R (R Z5267 u63 63) u127 127),Z1210,Z1210⟩,⟨(R Z2183 u122 122),Z5772,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3117,Z6760,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4910 u14 14) u84 84),(R Z7817 u52 52),(R u76 Z470 76)⟩,⟨Z1574,(R (R Z5472 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2316,Z5996,Z2316,Z2316⟩,⟨Z3415,Z6893,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z714 7),(R Z5005 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1761,(R (R Z5573 u93 93) u117 117),Z1761,Z1761⟩,⟨Z2645,(R Z6288 u52 52),Z2645,Z2645⟩,⟨Z3658,Z7114,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4122 u84 84),(R (R Z7444 u28 28) u80 80),(R u65 Z31 65)⟩,⟨Z1100,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1100,Z1100⟩,⟨Z1968,Z5691,Z1968,Z1968⟩,⟨Z2913,Z6628,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z308 7),Z4514,Z7708,(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5299 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2222,Z5800,Z2222,Z2222⟩,⟨(R u126 Z3195 126),(R Z6792 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4934 u14 14),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5509 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2401,Z6056,Z2401,Z2401⟩,⟨Z3472,(R Z6946 u82 82),Z3472,Z3472⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5026 u14 14),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1794,Z5598,Z1794,Z1794⟩,⟨Z2697,(R Z6356 u82 82),Z2697,Z2697⟩,⟨Z3725,Z7152,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4218,(R Z7497 u82 82),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z5225 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2076 104),Z5719,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2948 57),Z6713,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4610,(R Z7742 u28 28),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5426 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2250,Z2250⟩,⟨Z3319,Z6822,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4968 u14 14) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1675 1),(R Z5529 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2461,Z6124,Z2461,Z2461⟩,⟨Z3528,(R Z6992 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z5047 u14 14) u117 117),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u104 Z1845 104),Z5615,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2731,Z6420,Z2731,Z2731⟩,⟨Z3782,(R (R Z7200 u52 52) u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z160,(R Z4398 u93 93),(R Z7588 u28 28),Z160⟩,⟨Z1177,Z5242,Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R Z5748 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z6735,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4686,(R Z7767 u28 28),(R u1 Z389 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5452,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2279,Z5902,Z2279,Z2279⟩,⟨Z3357,(R Z6854 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4986 u14 14),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1734,(R Z5548 u93 93),Z1734,Z1734⟩,⟨Z2560,Z6212,Z2560,Z2560⟩,⟨Z3615,Z7045,Z3615,Z3615⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5102 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1864,(R (R Z5637 u63 63) u127 127),Z1864,Z1864⟩,⟨(R u62 Z2790 62),Z6492,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3861,(R Z7254 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4050 u14 14) u84 84),Z7370,(R u1 Z18 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5142 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1948 u40 40),Z5665,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6572,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R Z271 u14 14),Z4462,Z7657,(R Z271 u14 14)⟩,⟨Z1224,(R Z5273 u117 117),Z1224,Z1224⟩,⟨(R Z2188 u122 122),Z5777,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3121 u122 122),(R Z6769 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4916 u14 14) u84 84),(R Z7828 u52 52),(R u76 Z479 76)⟩,⟨(R Z1600 u93 93),(R Z5481 u109 109),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2351 62),Z6016,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,Z6909,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5011 u14 14) u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R (R Z5581 u93 93) u117 117),Z1765,Z1765⟩,⟨Z2651,(R Z6304 u80 80),Z2651,Z2651⟩,⟨Z3668,(R Z7126 u52 52),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,(R Z4150 u84 84),(R (R (R Z7451 u28 28) u52 52) u80 80),Z35⟩,⟨Z1112,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u104 Z2920 104),(R Z6648 u52 52),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z314 7),Z4546,Z7715,(R u7 Z314 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5307 u117 117),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2236,(R (R Z5816 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u126 Z3202 126),(R Z6799 u82 82),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4954 u14 14),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1650,(R (R Z5513 u93 93) u109 109),Z1650,Z1650⟩,⟨Z2423,Z6075,Z2423,Z2423⟩,⟨Z3498,(R Z6961 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5030 u14 14) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u103 103),Z5602,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2704,(R Z6372 u82 82),Z2704,Z2704⟩,⟨Z3738,Z7160,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4248,(R (R Z7520 u52 52) u82 82),(R Z87 u82 82)⟩,⟨(R u7 Z1148 7),(R Z5230 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z2957 121),Z6718,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4632 u109 109),(R Z7747 u28 28),(R u7 Z336 7)⟩,⟨Z1384,Z5432,Z1384,Z1384⟩,⟨Z2259,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2259,Z2259⟩,⟨Z3323,Z6833,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4972 u14 14) u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1700 65),(R (R Z5534 u93 93) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2482 104),Z6160,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3547,Z7006,Z3547,Z3547⟩⟩,⟨⟨Z917,(R (R (R Z5056 u14 14) u63 63) u127 127),Z917,Z917⟩,⟨(R u104 Z1850 104),Z5619,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2740,Z6440,Z2740,Z2740⟩,⟨Z3823,Z7219,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4408 u93 93) u117 117),(R Z7593 u28 28),(R Z166 u12 12)⟩,⟨Z1193,(R (R Z5246 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2147,Z5754,Z2147,Z2147⟩,⟨(R u57 Z3034 57),Z6742,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4707 u63 63) u127 127),Z7778,(R u1 Z402 1)⟩,⟨Z1461,Z5457,Z1461,Z1461⟩,⟨(R u76 Z2286 76),Z5930,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3375,Z6860,Z3375,Z3375⟩⟩,⟨⟨Z685,(R Z4991 u14 14),Z685,Z685⟩,⟨Z1744,(R (R Z5555 u93 93) u117 117),Z1744,Z1744⟩,⟨(R Z2607 u122 122),(R Z6236 u80 80),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3620,Z7060,Z3620,Z3620⟩⟩,⟨⟨Z971,(R (R Z5110 u84 84) u93 93),Z971,Z971⟩,⟨Z1876,(R (R Z5646 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u126 Z2813 126),Z6504,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3866,Z7265,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,Z7272,(R u1 Z6 1)⟩,⟨Z1025,(R Z5117 u84 84),Z1025,Z1025⟩,⟨Z1894,(R (R Z5652 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2826,(R Z6528 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4420 u63 63) u93 93) u127 127),Z7608,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,Z5258,Z1199,Z1199⟩,⟨Z2161,(R (R Z5760 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u121 Z3060 121),(R Z6749 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4730 u63 63) u127 127),Z7800,(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),Z5464,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2299,Z5968,Z2299,Z2299⟩,⟨Z3384,(R Z6867 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4996 u14 14),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1754,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1754,Z1754⟩,⟨Z2613,(R Z6256 u28 28),Z2613,Z2613⟩,⟨Z3642,(R Z7097 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4090 u14 14) u109 109),(R Z7412 u80 80),(R u65 Z23 65)⟩,⟨Z1079,(R (R Z5153 u84 84) u117 117),Z1079,Z1079⟩,⟨(R u104 Z1954 104),Z5673,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R Z6596 u52 52),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z295,Z4473,(R Z7689 u28 28),Z295⟩,⟨Z1232,(R (R Z5288 u109 109) u117 117),Z1232,Z1232⟩,⟨Z2200,(R (R Z5788 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6783 u28 28) u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4926 u14 14),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5492,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2365 62),Z6040,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,Z6923,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),(R Z5016 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,Z5588,Z1773,Z1773⟩,⟨Z2662,(R Z6324 u80 80),Z2662,Z2662⟩,⟨Z3677,Z7138,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4178 u84 84),(R Z7464 u80 80),(R u1 Z40 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5212,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u104 Z2067 104),Z5710,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2926,Z6672,Z2926,Z2926⟩⟩,⟨⟨(R u71 Z319 71),Z4582,(R Z7734 u28 28),(R u71 Z319 71)⟩,⟨Z1355,(R (R Z5312 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2241,(R (R Z5832 u109 109) u117 117),Z2241,Z2241⟩,⟨(R u126 Z3303 126),(R Z6808 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4959 u14 14),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5519 u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6092,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3506,(R Z6969 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z825 1),(R Z5037 u14 14),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1820,(R (R Z5607 u63 63) u127 127),Z1820,Z1820⟩,⟨(R Z2716 u84 84),(R Z6400 u82 82),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3759,(R Z7170 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4334,(R Z7548 u82 82),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),Z5235,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),Z5736,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2962 121),Z6724,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7753 u28 28),(R u71 Z361 71)⟩,⟨(R u90 Z1421 90),(R (R Z5442 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2271,(R Z5869 u117 117),Z2271,Z2271⟩,⟨Z3335,(R Z6840 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z618,(R Z4979 u14 14),Z618,Z618⟩,⟨Z1712,(R Z5539 u93 93),Z1712,Z1712⟩,⟨(R Z2503 u80 80),Z6184,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3589,Z7018,Z3589,Z3589⟩⟩,⟨⟨Z932,(R (R Z5069 u84 84) u117 117),Z932,Z932⟩,⟨(R u104 Z1855 104),(R (R Z5628 u109 109) u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 Z2777 62),Z6460,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,Z7240,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,Z7287,(R u1 Z11 1)⟩,⟨Z1041,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1041,Z1041⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5656,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2832,(R Z6539 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4427,Z7614,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1205,Z5263,Z1205,Z1205⟩,⟨Z2175,Z5769,Z2175,Z2175⟩,⟨(R (R Z3094 u28 28) u64 64),Z6756,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4906 u14 14) u84 84),Z7812,(R (R Z462 u12 12) u14 14)⟩,⟨Z1555,Z5468,Z1555,Z1555⟩,⟨Z2308,Z5984,Z2308,Z2308⟩,⟨Z3390,(R Z6879 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),(R Z5002 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R (R Z5568 u93 93) u117 117),Z1758,Z1758⟩,⟨(R Z2635 u52 52),Z6272,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3649,(R Z7105 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4118 u14 14) u63 63) u127 127),(R (R Z7421 u52 52) u80 80),(R u65 Z27 65)⟩,⟨Z1089,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1089,Z1089⟩,⟨(R u104 Z1963 104),(R Z5681 u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2910 104),Z6616,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u7 Z303 7),Z4490,(R (R Z7695 u28 28) u52 52),(R u7 Z303 7)⟩,⟨(R u57 Z1248 57),(R Z5294 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z5797,Z2213,Z2213⟩,⟨(R u62 Z3192 62),(R Z6789 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4930 u14 14),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1614,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1614,Z1614⟩,⟨(R u126 Z2391 126),Z6051,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,(R Z6935 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R Z754 u80 80),(R Z5022 u14 14),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1790,Z5595,Z1790,Z1790⟩,⟨Z2693,(R (R Z6344 u52 52) u80 80),Z2693,Z2693⟩,⟨Z3712,Z7149,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4201,(R (R Z7472 u52 52) u80 80),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R Z5222 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2071 104),Z5714,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2943 57),(R Z6704 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4594,(R (R Z7739 u28 28) u52 52),(R u71 Z325 71)⟩,⟨Z1361,(R (R Z5423 u93 93) u109 109),Z1361,Z1361⟩,⟨Z2245,(R Z5839 u117 117),Z2245,Z2245⟩,⟨(R Z3315 u127 127),Z6814,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4965 u14 14) u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1668 1),(R (R Z5524 u93 93) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6108,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3522,Z6985,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5043 u14 14) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5612,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2723,(R Z6411 u28 28),Z2723,Z2723⟩,⟨Z3775,(R Z7194 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4369 u93 93),Z7580,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5239 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R (R Z5742 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6729 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4671 u63 63) u127 127),(R (R Z7764 u28 28) u52 52),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u76 Z1430 76),(R Z5446 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2276,Z5878,Z2276,Z2276⟩,⟨Z3352,(R (R Z6846 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨Z625,(R (R Z4983 u14 14) u109 109),Z625,Z625⟩,⟨Z1724,(R Z5545 u93 93),Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z6200,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z7026,Z3610,Z3610⟩⟩,⟨⟨Z942,(R Z5092 u84 84),Z942,Z942⟩,⟨(R u104 Z1861 104),(R Z5634 u117 117),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u62 Z2786 62),Z6480,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3858,(R Z7249 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3907,Z7337,(R u1 Z15 1)⟩,⟨Z1049,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨Z1933,(R (R Z5662 u63 63) u127 127),Z1933,Z1933⟩,⟨(R Z2849 u63 63),(R Z6560 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z268 u14 14),Z4434,(R Z7628 u52 52),(R Z268 u14 14)⟩,⟨Z1212,Z5268,Z1212,Z1212⟩,⟨(R Z2185 u122 122),(R (R Z5773 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3118 u122 122),Z6761,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4911 u14 14) u84 84),Z7819,(R u90 Z472 90)⟩,⟨(R Z1577 u63 63),Z5474,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2318,Z6000,Z2318,Z2318⟩,⟨Z3417,Z6894,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z716 7),(R Z5006 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1762,Z1762⟩,⟨Z2646,Z6292,Z2646,Z2646⟩,⟨Z3661,(R Z7116 u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4134 u84 84) u93 93),(R (R Z7445 u28 28) u80 80),(R u65 Z32 65)⟩,⟨Z1102,(R (R Z5187 u84 84) u117 117),Z1102,Z1102⟩,⟨Z1969,(R (R Z5692 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u104 Z2914 104),Z6632,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z309 7),Z4518,Z7709,(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5300,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2223,(R (R Z5801 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u126 Z3197 126),(R Z6794 u82 82),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z519,(R (R (R Z4936 u14 14) u63 63) u127 127),Z519,Z519⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5510 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2402,Z6060,Z2402,Z2402⟩,⟨Z3473,(R Z6948 u82 82),Z3473,Z3473⟩⟩,⟨⟨(R Z782 u14 14),(R Z5027 u14 14),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1799,Z5599,Z1799,Z1799⟩,⟨Z2698,(R Z6360 u82 82),Z2698,Z2698⟩,⟨Z3729,Z7155,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4221 u109 109),(R (R Z7499 u52 52) u82 82),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5226 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5722,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u121 Z2954 121),Z6714,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4614,(R Z7744 u28 28),(R (R u71 Z333 71) u103 103)⟩,⟨Z1372,(R (R Z5427 u93 93) u117 117),Z1372,Z1372⟩,⟨Z2253,(R (R Z5852 u63 63) u127 127),Z2253,Z2253⟩,⟨Z3320,(R Z6829 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z4969 u14 14) u93 93),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,Z6128,Z2467,Z2467⟩,⟨Z3531,(R Z6994 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z877,(R (R (R Z5050 u14 14) u63 63) u127 127),Z877,Z877⟩,⟨Z1846,(R (R Z5616 u63 63) u127 127),Z1846,Z1846⟩,⟨Z2732,Z6424,Z2732,Z2732⟩,⟨Z3789,(R Z7208 u82 82),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4402 u93 93),(R Z7589 u28 28),(R Z162 u12 12)⟩,⟨Z1182,(R Z5243 u117 117),Z1182,Z1182⟩,⟨Z2136,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z6737,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4691 u63 63) u127 127),(R (R Z7768 u28 28) u52 52),(R u1 Z392 1)⟩,⟨(R u76 Z1439 76),(R (R Z5453 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2281 76),Z5906,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3359,Z6856,Z3359,Z3359⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4987 u14 14) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1735,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1735,Z1735⟩,⟨(R Z2581 u52 52),Z6224,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3616,Z7046,Z3616,Z3616⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5104 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z5639 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R Z6496 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3862,(R (R Z7255 u28 28) u52 52),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4069 u14 14),(R Z7375 u52 52),(R u65 Z19 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5146 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1950 u40 40),Z5666,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6576,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z287,(R (R Z4466 u63 63) u127 127),(R Z7658 u52 52),Z287⟩,⟨Z1228,Z5274,Z1228,Z1228⟩,⟨Z2189,(R (R Z5778 u63 63) u127 127),Z2189,Z2189⟩,⟨(R Z3123 u122 122),(R Z6777 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4922 u14 14),(R Z7830 u52 52),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2354 62),Z6020,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,Z6911,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),(R Z5012 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1767,Z1767⟩,⟨Z2656,(R Z6308 u80 80),Z2656,Z2656⟩,⟨Z3670,(R Z7129 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4154 u84 84),(R (R Z7452 u28 28) u80 80),(R u1 Z36 1)⟩,⟨Z1118,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u104 Z2921 104),Z6652,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4551 u63 63) u127 127),(R Z7716 u52 52),(R u7 Z315 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5308 u117 117),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2237,(R (R Z5819 u109 109) u117 117),Z2237,Z2237⟩,⟨(R u126 Z3207 126),(R Z6800 u82 82),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z538,(R Z4955 u14 14),Z538,Z538⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5514 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2425 u63 63),Z6076,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3500,Z6963,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5031 u14 14) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1815,Z5603,Z1815,Z1815⟩,⟨Z2706,(R Z6376 u82 82),Z2706,Z2706⟩,⟨Z3752,(R Z7161 u52 52),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4251 u63 63) u127 127),(R (R Z7522 u28 28) u82 82),Z88⟩,⟨(R u7 Z1149 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z5732,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u121 Z2958 121),Z6719,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4633 u109 109) u117 117),(R Z7748 u28 28),(R u7 Z337 7)⟩,⟨Z1389,Z5433,Z1389,Z1389⟩,⟨(R Z2264 u12 12),Z5860,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3324,Z6835,Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4973 u14 14) u93 93),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1701 65),(R Z5535 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2485 104),Z6168,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3548,Z7009,Z3548,Z3548⟩⟩,⟨⟨Z919,(R (R Z5059 u84 84) u93 93),Z919,Z919⟩,⟨(R u104 Z1851 104),Z5622,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2741,(R Z6444 u52 52),Z2741,Z2741⟩,⟨Z3824,Z7220,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4410 u93 93),(R Z7594 u28 28),(R u76 Z182 76)⟩,⟨Z1194,Z5247,Z1194,Z1194⟩,⟨Z2151,Z5755,Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z6745,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4716 u117 117),(R Z7785 u52 52),(R u1 Z405 1)⟩,⟨Z1469,Z5458,Z1469,Z1469⟩,⟨(R u76 Z2287 76),Z5942,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3376,(R Z6861 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z687,(R Z4992 u14 14),Z687,Z687⟩,⟨Z1746,(R Z5556 u93 93),Z1746,Z1746⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z6240 u82 82),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3632,Z7065,Z3632,Z3632⟩⟩,⟨⟨Z973,(R (R (R Z5111 u84 84) u93 93) u117 117),Z973,Z973⟩,⟨Z1879,(R Z5647 u117 117),Z1879,Z1879⟩,⟨(R u126 Z2815 126),Z6508,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3868,Z7266,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,Z7274,(R u1 Z7 1)⟩,⟨Z1027,(R (R Z5119 u84 84) u109 109),Z1027,Z1027⟩,⟨Z1895,Z5653,Z1895,Z1895⟩,⟨Z2828,Z6532,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4421,Z7609,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1200,Z5259,Z1200,Z1200⟩,⟨Z2162,(R Z5761 u109 109),Z2162,Z2162⟩,⟨Z3071,(R Z6750 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4731 u63 63) u127 127),(R Z7801 u52 52),(R u65 Z431 65)⟩,⟨(R u62 Z1515 62),(R Z5465 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2302,(R Z5972 u80 80),Z2302,Z2302⟩,⟨Z3385,Z6870,Z3385,Z3385⟩⟩,⟨⟨(R Z703 u94 94),(R Z4999 u14 14),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1755,(R (R Z5563 u93 93) u109 109),Z1755,Z1755⟩,⟨Z2626,Z6260,Z2626,Z2626⟩,⟨Z3644,Z7099,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4098 u14 14),(R (R Z7413 u28 28) u80 80),(R u65 Z24 65)⟩,⟨Z1080,(R Z5155 u84 84),Z1080,Z1080⟩,⟨Z1957,Z5674,Z1957,Z1957⟩,⟨(R (R Z2900 u52 52) u64 64),Z6600,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z296,Z4475,(R Z7690 u28 28),Z296⟩,⟨(R Z1233 u84 84),(R Z5289 u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2206,(R (R Z5792 u109 109) u117 117),Z2206,Z2206⟩,⟨(R u62 Z3181 62),(R Z6785 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4927 u14 14),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1606,(R (R Z5493 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u126 Z2386 126),(R Z6044 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,Z6926,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),(R Z5018 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,Z5589,Z1787,Z1787⟩,⟨Z2663,(R Z6328 u80 80),Z2663,Z2663⟩,⟨Z3706,(R Z7143 u52 52),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4182 u84 84),(R Z7465 u80 80),(R u1 Z41 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5215,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u104 Z2068 104),Z5711,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2939 57),Z6692,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4586 u63 63) u127 127),(R Z7735 u28 28),(R u71 Z320 71)⟩,⟨Z1358,(R Z5418 u93 93),Z1358,Z1358⟩,⟨Z2242,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3304 126),Z6810,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4960 u14 14),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1659,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1659,Z1659⟩,⟨(R (R Z2449 u103 103) u109 109),(R Z6096 u52 52),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3517,Z6976,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5038 u14 14) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,Z5608,Z1822,Z1822⟩,⟨(R Z2717 u84 84),Z6404,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3760,(R Z7172 u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4362,(R Z7561 u82 82),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),Z5236,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R (R Z5737 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7756 u28 28),(R u71 Z363 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5443,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2272 76),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3337,(R Z6841 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z620 u14 14),(R Z4980 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1714,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1714,Z1714⟩,⟨(R u57 Z2512 57),Z6188,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7020 u52 52),Z3591,Z3591⟩⟩,⟨⟨Z938,(R Z5071 u84 84),Z938,Z938⟩,⟨(R u104 Z1856 104),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u62 Z2780 62),Z6464,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3835,Z7241,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3898 u14 14),(R Z7288 u52 52),(R u1 Z12 1)⟩,⟨Z1044,(R Z5127 u84 84),Z1044,Z1044⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z5657,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨Z2837,(R Z6544 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4429,Z7615,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1206,(R Z5264 u117 117),Z1206,Z1206⟩,⟨Z2177,(R Z5770 u117 117),Z2177,Z2177⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6757,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z4907 u14 14) u84 84) u93 93),(R Z7813 u52 52),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨Z1558,Z5470,Z1558,Z1558⟩,⟨Z2310,Z5988,Z2310,Z2310⟩,⟨Z3412,(R Z6881 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z710 7),(R Z5003 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1759,(R Z5569 u93 93),Z1759,Z1759⟩,⟨(R Z2637 u52 52),Z6280,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3651,Z7106,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4119 u14 14) u63 63) u127 127),(R Z7436 u80 80),(R u65 Z29 65)⟩,⟨Z1090,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1090,Z1090⟩,⟨(R u104 Z1965 104),(R (R Z5683 u109 109) u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2911,Z6620,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z304 7),Z4494,Z7705,(R u7 Z304 7)⟩,⟨(R u57 Z1251 57),Z5295,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2217,(R Z5798 u117 117),Z2217,Z2217⟩,⟨(R u62 Z3193 62),(R Z6790 u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z516 u12 12),(R Z4931 u14 14),(R Z516 u12 12),(R Z516 u12 12)⟩,⟨Z1620,(R (R Z5507 u63 63) u127 127),Z1620,Z1620⟩,⟨(R u126 Z2393 126),Z6052,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,(R Z6939 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z778,(R Z5023 u14 14),Z778,Z778⟩,⟨Z1791,Z5596,Z1791,Z1791⟩,⟨Z2694,(R Z6348 u80 80),Z2694,Z2694⟩,⟨Z3713,(R Z7150 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4203,(R Z7483 u80 80),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R Z5223 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2072 104),(R (R Z5716 u63 63) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2945 57),Z6708,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4602,(R Z7740 u28 28),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R Z5424 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,(R (R Z5846 u63 63) u127 127),Z2247,Z2247⟩,⟨Z3317,(R Z6816 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4966 u14 14) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1672 1),(R Z5525 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z6112 u80 80),Z2454,Z2454⟩,⟨Z3524,Z6986,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z854 65),(R Z5044 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5613 u117 117),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2726,(R Z6412 u28 28),Z2726,Z2726⟩,⟨Z3776,(R Z7195 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,(R Z4384 u93 93),Z7584,Z141⟩,⟨(R u71 Z1174 71),Z5240,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5743 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6731,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4674,(R Z7765 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5447,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2277 76),Z5886,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3353,(R Z6847 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z646 u93 93),(R Z4984 u14 14),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1726,(R Z5546 u93 93),Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z6204,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z7031,Z3611,Z3611⟩⟩,⟨⟨Z943,(R Z5095 u84 84),Z943,Z943⟩,⟨(R u104 Z1862 104),Z5635,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 Z2787 62),Z6484,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3859,(R Z7250 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3939,(R Z7353 u28 28),(R u1 Z16 1)⟩,⟨(R Z1072 u117 117),(R Z5138 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1934,Z5663,Z1934,Z1934⟩,⟨(R Z2850 u63 63),(R (R Z6564 u28 28) u52 52),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z269 u14 14),Z4435,(R Z7645 u28 28),(R Z269 u14 14)⟩,⟨Z1217,Z5270,Z1217,Z1217⟩,⟨(R Z2186 u122 122),(R Z5775 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3119 u122 122),(R Z6762 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4912 u14 14) u84 84),(R Z7821 u52 52),(R u90 Z476 90)⟩,⟨(R Z1578 u63 63),Z5475,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2320,Z6004,Z2320,Z2320⟩,⟨Z3422,Z6898,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5008 u14 14) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R (R Z5577 u93 93) u117 117),Z1763,Z1763⟩,⟨Z2647,(R (R Z6296 u80 80) u82 82),Z2647,Z2647⟩,⟨Z3663,Z7120,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4138 u84 84),(R (R Z7446 u28 28) u80 80),(R u65 Z33 65)⟩,⟨Z1105,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1105,Z1105⟩,⟨Z1975,Z5695,Z1975,Z1975⟩,⟨(R u104 Z2916 104),Z6640,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u7 Z310 7),Z4530,(R Z7710 u52 52),(R u7 Z310 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5302 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2224,(R (R Z5810 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u126 Z3198 126),(R (R Z6796 u28 28) u82 82),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4952 u14 14) u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1637,(R Z5511 u93 93),Z1637,Z1637⟩,⟨Z2406,Z6068,Z2406,Z2406⟩,⟨Z3488,(R Z6953 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5028 u14 14) u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1805,(R Z5600 u109 109),Z1805,Z1805⟩,⟨Z2700,(R (R Z6364 u28 28) u82 82),Z2700,Z2700⟩,⟨Z3733,(R Z7156 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4234,(R (R Z7512 u28 28) u82 82),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R (R Z5227 u93 93) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z5725 u109 109),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u121 Z2955 121),(R Z6716 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R (R Z4618 u63 63) u127 127),(R Z7745 u28 28),Z334⟩,⟨Z1373,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1373,Z1373⟩,⟨Z2254,(R Z5857 u117 117),Z2254,Z2254⟩,⟨Z3321,Z6831,Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4970 u14 14) u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1692 65),(R Z5532 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6136,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3545,(R (R Z6999 u28 28) u52 52),Z3545,Z3545⟩⟩,⟨⟨Z880,(R (R (R (R Z5053 u14 14) u63 63) u117 117) u127 127),Z880,Z880⟩,⟨Z1847,(R Z5617 u109 109),Z1847,Z1847⟩,⟨Z2735,Z6428,Z2735,Z2735⟩,⟨Z3803,(R Z7211 u82 82),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4405 u93 93) u117 117),(R Z7590 u28 28),(R Z163 u12 12)⟩,⟨Z1183,Z5244,Z1183,Z1183⟩,⟨Z2141,Z5750,Z2141,Z2141⟩,⟨(R u57 Z3022 57),(R Z6738 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4702,Z7769,(R u1 Z398 1)⟩,⟨Z1450,Z5454,Z1450,Z1450⟩,⟨(R u76 Z2283 76),Z5910,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3372,Z6857,Z3372,Z3372⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4988 u14 14),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1741,(R Z5552 u93 93),Z1741,Z1741⟩,⟨(R Z2582 u52 52),(R Z6228 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3617,Z7050,Z3617,Z3617⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5105 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1873,(R (R Z5642 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u126 Z2809 126),Z6497,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3863,(R Z7256 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4081 u14 14),Z7379,(R u65 Z20 65)⟩,⟨Z1076,(R Z5148 u84 84),Z1076,Z1076⟩,⟨(R u104 Z1951 104),Z5670,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6580,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4467 u63 63) u127 127),Z7660,Z290⟩,⟨(R Z1229 u84 84),(R (R Z5276 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2194,(R Z5783 u117 117),Z2194,Z2194⟩,⟨Z3124,(R (R Z6779 u80 80) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4923 u14 14) u93 93),(R Z7832 u52 52),(R u76 Z481 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5488,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2356 62),(R Z6024 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3428,Z6913,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5013 u14 14) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1768,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1768,Z1768⟩,⟨Z2658,(R (R Z6312 u28 28) u80 80),Z2658,Z2658⟩,⟨Z3671,(R Z7130 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4162 u84 84),(R Z7454 u80 80),(R u1 Z37 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5208 u93 93),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5706 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2922,Z6660,Z2922,Z2922⟩⟩,⟨⟨(R u7 Z316 7),Z4554,Z7727,(R u7 Z316 7)⟩,⟨Z1341,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1341,Z1341⟩,⟨Z2238,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2238,Z2238⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6802 u82 82),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z545,(R Z4956 u14 14),Z545,Z545⟩,⟨(R Z1654 u94 94),(R Z5516 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2426 u63 63),Z6077,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3501,Z6964,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1816 u103 103),(R Z5604 u117 117),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2709,(R Z6380 u82 82),Z2709,Z2709⟩,⟨Z3754,Z7167,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4313 u93 93),(R (R Z7528 u28 28) u82 82),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5232 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨(R u121 Z2959 121),Z6720,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4636 u109 109) u117 117),(R Z7750 u28 28),(R u7 Z339 7)⟩,⟨Z1390,Z5434,Z1390,Z1390⟩,⟨(R Z2267 u12 12),(R (R Z5861 u63 63) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3325,Z6836,Z3325,Z3325⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z4975 u14 14) u93 93) u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1703 65),(R Z5536 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2488 104),Z6172,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3550,Z7012,Z3550,Z3550⟩⟩,⟨⟨Z922,(R Z5060 u84 84),Z922,Z922⟩,⟨Z1852,(R (R Z5624 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2744,Z6448,Z2744,Z2744⟩,⟨Z3825,Z7223,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4416 u93 93),(R (R Z7595 u28 28) u52 52),(R Z190 u84 84)⟩,⟨Z1195,Z5252,Z1195,Z1195⟩,⟨Z2157,Z5756,Z2157,Z2157⟩,⟨(R u121 Z3047 121),(R Z6746 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4722,(R Z7792 u52 52),(R u65 Z415 65)⟩,⟨Z1470,Z5459,Z1470,Z1470⟩,⟨(R u76 Z2288 76),Z5956,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3378,Z6863,Z3378,Z3378⟩⟩,⟨⟨Z696,(R Z4993 u14 14),Z696,Z696⟩,⟨Z1749,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1749,Z1749⟩,⟨(R (R Z2610 u82 82) u122 122),Z6244,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3633,(R Z7075 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z976,(R (R Z5112 u84 84) u93 93),Z976,Z976⟩,⟨Z1885,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1885,Z1885⟩,⟨(R u126 Z2816 126),Z6512,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3873,Z7268,Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37583 ok37583)
