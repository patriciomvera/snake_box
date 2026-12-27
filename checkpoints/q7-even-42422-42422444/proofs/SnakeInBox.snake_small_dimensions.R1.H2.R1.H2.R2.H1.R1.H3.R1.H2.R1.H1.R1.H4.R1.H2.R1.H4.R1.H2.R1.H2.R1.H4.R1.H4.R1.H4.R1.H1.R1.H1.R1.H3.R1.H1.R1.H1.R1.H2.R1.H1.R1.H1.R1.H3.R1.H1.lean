import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s35904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 130854232637544) (lf 57349)) (node (lf 10625756950164884652048) (lf 7084360458003596869660) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 122610177917086) (lf 882790193923571720) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1269899) (lf 864790093830291508) (lf 1269899) (lf 1269899)) (node (lf 10847144912193109417990) (lf 810742496698466348) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111478853827) (lf 1117004871196672076) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 7453178237092054122508) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5570207763) (lf 1116998268757737483) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 9150666019036560490540) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 8634112166567665778764) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 855785094336987158) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 125353654517846) (lf 50031738740763) (lf 50031738740763)) (node (lf 828761849185206420) (lf 9150639001836842729524) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 117112082825364) (lf 123159932829786) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162391) (lf 8781650068370359042084) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335429) (lf 774704907143184412) (lf 999906875724660804) (lf 1335429)) (node (lf 12953329809) (lf 9150422815860589019164) (lf 12953329809) (lf 12953329809)) (node (lf 105015911309471) (lf 9150539925943575281722) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 792726996127137800) (lf 1859683) (lf 1859683))) (node (node (lf 7526974222789667537028) (lf 12080701492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11812520100) (lf 9150404810258172526636) (lf 11812520100) (lf 11812520100)) (node (lf 8412670170696942895236) (lf 1638486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411962059) (lf 828755799320117260) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801187861) (lf 125357748478052) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622125) (lf 8043645206227906461748) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 8634058127770183745620) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 7453223280784909303834) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618172539877081226) (lf 1117012563684425818) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107859607) (lf 981894682144096310) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 9150666047623862812768) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326241) (lf 7453376409769309945894) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630585349) (lf 1053928081825431563) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 954848888681562140) (lf 12013887651) (lf 12013887651)) (node (lf 106115624272048) (lf 1035937878343729216) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876069) (lf 1071961172301299720) (lf 1876069) (lf 1876069))) (node (node (lf 1187975) (lf 1080963975456096310) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 13423181868) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035941177349128326) (lf 1053968770064531558) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929895) (lf 7305766414088694906892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295670933) (lf 1026932874555457612) (lf 14295670933) (lf 14295670933)) (node (lf 106114751766673) (lf 8633995059783214399540) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192783) (lf 126458065109076) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905708208312) (lf 999883785980477466) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 87971467575444) (lf 1080989262411497483) (lf 87971467575444) (lf 87971467575444)) (node (lf 12416639157) (lf 112162400469046) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 131957099724906) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 8191210146121038413866) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 94567328825388) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 8486529180390187106332) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 12885606464) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 7453151215494289850380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 1080966174479351866) (lf 2214731789) (lf 2214731789)) (node (lf 24741830492172) (lf 11543429164) (lf 24741830492172) (lf 24741830492172)) (node (lf 99739700883462732043010058) (lf 1026932871938097228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 6272613642368306118676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14563860629) (lf 1035944471856726100) (lf 14563860629) (lf 14563860629)) (node (lf 12148170915) (lf 1080962874132316212) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 15033172054) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 1071957877122252832) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 1117021359777448042) (lf 10805829783) (lf 10805829783)) (node (lf 2039993) (lf 119858981978166) (lf 2039993) (lf 2039993)) (node (lf 53332690034775) (lf 747678904554258440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162443) (lf 909834889216999492) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548869) (lf 3162479) (lf 7453376422963449479230) (lf 548869)) (node (lf 10625756967207516209168) (lf 9150395794262824747036) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356211759) (lf 105565599039546) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332689952801) (lf 101165807435784) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42334217707533) (lf 98965106901044) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282355879) (lf 8633886968994110799916) (lf 12282355879) (lf 12282355879)) (node (lf 117111747322053) (lf 1026937276695609428) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361843598311524) (lf 7010483400919983849484) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 12013707411) (lf 112163608911948) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 7822239241346715402292) (lf 7449600047) (lf 7449600047)) (node (lf 43985633099844) (lf 8855491109851092566092) (lf 43985633099844) (lf 43985633099844)) (node (lf 679987) (lf 999900282413105174) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897477251082) (lf 131950724382806) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638307680279) (lf 136351522422836) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232775720983) (lf 9150639022727563657306) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293463) (lf 828759099599880230) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 864776899690758172) (lf 8781560015069509140550) (lf 1335431)) (node (lf 8265006124671624773776) (lf 105563585773596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 864796144299262110) (lf 12482953274) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 104465953177608) (lf 7181492323) (lf 7181492323))) (node (node (lf 139275) (lf 109963377696822) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 864785692227010604) (lf 1400875) (lf 1400875)) (node (lf 12027664488512300269574) (lf 1080983770759037018) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974507) (lf 765688907835981836) (lf 1974507) (lf 1974507))) (node (node (lf 10182981059645083369476) (lf 128656283090955) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 62126769446929) (lf 954873084245606452) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731147) (lf 8486511196778003169364) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 828755800259641370) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 1053965465221333003) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841239) (lf 1053952276182155318) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549304248956297300) (lf 9150621013826612281444) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3211559) (lf 7010555475006696325162) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 1116978477548142603) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338083) (lf 8855392004271011168284) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115221553312) (lf 9150503900445091135552) (lf 106115221553312) (lf 106115221553312)) (node (lf 57181383442500) (lf 1071978764487606280) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1302667) (lf 12214255627) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 112161729380396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490503876) (lf 1080992566852059242) (lf 13490503876) (lf 13490503876)) (node (lf 13503521126143666995246) (lf 7453367388276404027404) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117110136283269) (lf 1080976070084001868) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686353) (lf 954862082821095476) (lf 16174686353) (lf 16174686353)) (node (lf 12396644407632502292496) (lf 9150666041026793046100) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 15301640199) (lf 1302559) (lf 1302559)) (node (lf 1515703) (lf 8486457137089800208438) (lf 1515703) (lf 1515703)) (node (lf 51683154083866) (lf 675616911396012040) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277119) (lf 8781541985277836836906) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1630343) (lf 1008900883859898412) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 8634112140179386712092) (lf 12148056197) (lf 12148056197)) (node (lf 15235375299) (lf 8634103152771341254720) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 666609717644263436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 109964048818240) (lf 3288473609) (lf 3288473609)) (node (lf 11611234445) (lf 8412724198492798189612) (lf 11611234445) (lf 11611234445)) (node (lf 120410416455883) (lf 8634058123372137234508) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 8781370836397368541204) (lf 1974385) (lf 1974385))) (node (node (lf 12416458901) (lf 1080980466318344203) (lf 12416458901) (lf 12416458901)) (node (lf 12282388627) (lf 8412697181293080428596) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 15301640278) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 8781559994178788212768) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 16107266160) (lf 12819095707) (lf 12819095707)) (node (lf 34088820293674) (lf 8855446061760190873654) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332690001951) (lf 765694402843820040) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178833) (lf 999907981276201030) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 999903577189777470) (lf 548875)) (node (lf 15100813471) (lf 7822239228152575868956) (lf 15100813471) (lf 15100813471)) (node (lf 11732417495893935505438) (lf 1008916280176803898) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332622835744) (lf 999889283538255880) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 81000833945388945089052676) (lf 1026919680415924276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875364007) (lf 7527091331768779194412) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 1117009269243183188) (lf 117111478853765) (lf 117111478853765)) (node (lf 58830516477995) (lf 720652913172807692) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161207443) (lf 116561655455828) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 8412535051706494795828) (lf 16040468655) (lf 16040468655)) (node (lf 13758980293) (lf 136353133035596) (lf 13758980293) (lf 13758980293)) (node (lf 2023603) (lf 8191327228716233981974) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 704523) (lf 102814874558611) (lf 102814874558611)) (node (lf 531458844581576726) (lf 102266795671606) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 65427317907527) (lf 8486529217773582450784) (lf 65427317907527) (lf 65427317907527)) (node (lf 3244315) (lf 909828290939273254) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 954848892238331932) (lf 8781650096957661364312) (lf 1335443)) (node (lf 2886000675) (lf 1035937875927810076) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 9150611983537613340730) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 118759604551688) (lf 15504023779) (lf 15504023779))) (node (node (lf 253963) (lf 954863182198259723) (lf 253963) (lf 253963)) (node (lf 32438747488291) (lf 918844286689706028) (lf 32438747488291) (lf 32438747488291)) (node (lf 113812943986883) (lf 1080987069293920352) (lf 113812943986883) (lf 113812943986883)) (node (lf 1974501) (lf 855785093665898508) (lf 1974501) (lf 1974501))) (node (node (lf 99516339626131) (lf 136352864723064) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678096) (lf 1035937877538422836) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 13893198023) (lf 123159530176596) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 828759098794573850) (lf 2039929) (lf 2039929))) (node (node (lf 17594132414476) (lf 1117015860944044043) (lf 17594132414476) (lf 17594132414476)) (node (lf 135801968320663) (lf 7822338321638029361206) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026697) (lf 9150666049822886068324) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326247) (lf 101166478917674) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 819749699509993516) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275589) (lf 1035913683047989276) (lf 55528894275589) (lf 55528894275589)) (node (lf 5570601027) (lf 8265096213702441074752) (lf 5570601027) (lf 5570601027)) (node (lf 125909316706469) (lf 6051198665889813790732) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433735) (lf 918836587893719098) (lf 1433735) (lf 1433735)) (node (lf 8633913991695749628042) (lf 8634031084182186917932) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 16644636792) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 972854491232206860) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256632915856606773254) (lf 116557561380948) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691421747) (lf 8634031088580233429044) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1026940568519524438) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 765699902952259616) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 1080990363466727526) (lf 6375612447) (lf 6375612447)) (node (lf 12953526453) (lf 116560447045686) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066907) (lf 747674506507681800) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195205) (lf 8781650071668893925418) (lf 3195205) (lf 3195205)))) (node (node (node (lf 145136138895364) (lf 1053936880133685292) (lf 145136138895364) (lf 145136138895364)) (node (lf 125905692565637) (lf 9150638988642703196188) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042021443) (lf 131954281152576) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805189808295) (lf 7453160222693544607756) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 981890281211904064) (lf 5436219409) (lf 5436219409)) (node (lf 11611185293) (lf 8634103141776224976940) (lf 11611185293) (lf 11611185293)) (node (lf 129206509461699) (lf 8634085144969901506636) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454063665) (lf 909808493958610964) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101165808402580) (lf 14227767303) (lf 101165808402580) (lf 101165808402580)) (node (lf 29140480991253) (lf 8634085131775761973300) (lf 29140480991253) (lf 29140480991253)) (node (lf 48384216547396) (lf 1080992560946430038) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244303) (lf 828753601907441700) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 6641602571436743295004) (lf 14966841503) (lf 14966841503)) (node (lf 105015911276699) (lf 8855464076158700388406) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393488019486) (lf 891795194289242120) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293521) (lf 999910180299456586) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 999903577860980798) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 8633895967397272535068) (lf 15100813469) (lf 15100813469)) (node (lf 106115691405471) (lf 1117002671233892410) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709958062240) (lf 891803990382395400) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 95118293049477) (lf 1080962875944468532) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589991) (lf 8264961094718503436332) (lf 12416589991) (lf 12416589991)) (node (lf 125908377182341) (lf 126457259802710) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830449360938) (lf 738667311682322444) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1220629) (lf 119860190339162) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 7084387492795500675124) (lf 12819226791) (lf 12819226791)) (node (lf 112713499443340) (lf 1080980466318360660) (lf 112713499443340) (lf 112713499443340)) (node (lf 135255098540210) (lf 7453205266386399789082) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 6862900449933387776138) (lf 1035947770391609434) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 101717107957911) (lf 105565330604086) (lf 101717107957911) (lf 101717107957911)) (node (lf 4353827965996922093590) (lf 125359358771296) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3178785) (lf 101166210678822) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 85771235803164) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 7822338307344378200092) (lf 11476967587) (lf 11476967587)) (node (lf 4362469408) (lf 131953878499386) (lf 4362469408) (lf 4362469408)) (node (lf 15504007363) (lf 882809985133166600) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 981884783653765174) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 1035937877001551916) (lf 102816082665643) (lf 102816082665643)) (node (lf 927851487757353094) (lf 1053967670552903780) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1876141) (lf 972878683977744396) (lf 1876141) (lf 1876141))) (node (node (lf 12147990677) (lf 954875280517398604) (lf 12147990677) (lf 12147990677)) (node (lf 16174686383) (lf 7822338320538517733428) (lf 16174686383) (lf 16174686383)) (node (lf 16040714439) (lf 125358553464916) (lf 16040714439) (lf 16040714439)) (node (lf 8121139288) (lf 999900282681540634) (lf 8121139288) (lf 8121139288))) (node (node (lf 88521223397517) (lf 15033524320) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076626847213796245654) (lf 8412634131997808754742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 9150666050922397696102) (lf 15101272265) (lf 15101272265)) (node (lf 3309867) (lf 7231979454286396899370) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 109962706640940) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 8412724189696705167388) (lf 12148056227) (lf 12148056227)) (node (lf 13356277955) (lf 116561118134336) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 828743704692031500) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695919) (lf 1008908580441292858) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 1026915279752052780) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829040083011) (lf 8855392030659290234956) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407411994831) (lf 7010456383720266088468) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12282224791) (lf 1008922871206674443) (lf 12282224791) (lf 12282224791)) (node (lf 3959873587) (lf 981883680853770292) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 14630469718) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 909828290536620064) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 15435874315) (lf 4228112407) (lf 4228112407)) (node (lf 16711622837) (lf 1053942375477067830) (lf 16711622837) (lf 16711622837)) (node (lf 122060489179290) (lf 855760899175186440) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227975) (lf 972881985465417790) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 1116987274916986924) (lf 221195) (lf 221195)) (node (lf 56628540203047) (lf 136349911810076) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953868503918561476612) (lf 981896882375311436) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1108012517094375590) (lf 6272586616372495335436) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 96767761850508) (lf 1035933476740448320) (lf 96767761850508) (lf 96767761850508)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478226456714) (lf 8634103159368411021388) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129386946608) (lf 7305631311597431685142) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 118759605141654) (lf 119856096297046) (lf 118759605141654) (lf 118759605141654)) (node (lf 3557064724) (lf 8634103146174271488052) (lf 3557064724) (lf 3557064724)) (node (lf 117112149942421) (lf 16107044950) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178773) (lf 8191120070829955956772) (lf 3178773) (lf 3178773))) (node (node (lf 35736342732817) (lf 8486276978811053899804) (lf 35736342732817) (lf 35736342732817)) (node (lf 104466155454618) (lf 126456051843126) (lf 104466155454618) (lf 104466155454618)) (node (lf 1008928926708908190) (lf 720660604922314760) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162463) (lf 999917876880851032) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 8191237178713918963774) (lf 90117)) (node (lf 10625756967207516225564) (lf 7527082315773431414812) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356244535) (lf 136351656640566) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 909811792090447880) (lf 1843297) (lf 1843297))) (node (node (lf 1400971) (lf 109963243511860) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 8043591158634331406380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571876035) (lf 13691846732) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642343) (lf 8781343810401557757964) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812127763) (lf 1116998270033264704) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 131952938975276) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921869) (lf 8855473095452583051340) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 909828289865531414) (lf 974899) (lf 974899))) (node (node (lf 50031738707987) (lf 126452897726550) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517749035156) (lf 128654940913716) (lf 99517749035156) (lf 99517749035156)) (node (lf 118761551593620) (lf 8486529214475047567450) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211543) (lf 828755801064947750) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597573) (lf 810733704162213916) (lf 909835981749305414) (lf 1597573)) (node (lf 15100813457) (lf 102265050841116) (lf 15100813457) (lf 15100813457)) (node (lf 7084410014100092207262) (lf 116560715481146) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 882798990016725000) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046280383705464964) (lf 12080021515) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12349391012) (lf 100067101294636) (lf 12349391012) (lf 12349391012)) (node (lf 8412670172895966150788) (lf 1008926176720978010) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407411962027) (lf 7010528436916257636364) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801122309) (lf 126457260073062) (lf 46732801122309) (lf 46732801122309)) (node (lf 62126769446959) (lf 9150449850652492824628) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 8855419056655101018196) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 828753601236353050) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 14630871130) (lf 1286173) (lf 1286173)) (node (lf 135802102669479) (lf 1008916279908368438) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 131956428636256) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 909818391173873702) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 1053928084040663068) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 8265096193911231774748) (lf 15235113123) (lf 15235113123)) (node (lf 106115624272032) (lf 1080973874617516096) (lf 106115624272032) (lf 106115624272032)) (node (lf 57731139264581) (lf 1071965570347876360) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1302673) (lf 1116992772206690358) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 918828887755554860) (lf 102816082649251) (lf 102816082649251)) (node (lf 119310502125765) (lf 1080990367828803686) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856929871) (lf 7453340366678639755276) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516339626117) (lf 1035940073810214988) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833297) (lf 8855355988668131672116) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 8855491114249139077204) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905708208312) (lf 8191327230915257237530) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 87971467575436) (lf 1080989264223535204) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953526455) (lf 954863182332723254) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 136355146301546) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 855777394668585002) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 981879282806915083) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 8634103132980131954716) (lf 12148121765) (lf 12148121765)) (node (lf 14161600707) (lf 119859653066816) (lf 14161600707) (lf 14161600707)) (node (lf 4353927054535982596134) (lf 666609716033650700) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 3288473613) (lf 1116994971229945914) (lf 3288473613) (lf 3288473613)) (node (lf 26391299260428) (lf 8265123224305089069100) (lf 26391299260428) (lf 26391299260428)) (node (lf 99740291179273090748661770) (lf 1080976068271849548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913600174) (lf 7010483405318030360596) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12416458903) (lf 1053958868151468043) (lf 12416458903) (lf 12416458903)) (node (lf 12148170899) (lf 1116991671688151092) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1035953265466703958) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 8191210140623480274976) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 15704342535) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 8412724203990356328502) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 999880487445102600) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195211) (lf 999906881764573252) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155655) (lf 3211631) (lf 8191246185913173721150) (lf 155655)) (node (lf 10805829789) (lf 98966515908636) (lf 10805829789) (lf 10805829789)) (node (lf 35738356211743) (lf 918844287629230138) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332287299617) (lf 999887084514967560) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 42333143932933) (lf 98965375336500) (lf 42333143932933) (lf 42333143932933)) (node (lf 15503581351) (lf 9150395803058917769260) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 1035944475950366804) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621361844068098150) (lf 7305631306099873546252) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 14161191059) (lf 112163608944716) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 819754093999734836) (lf 11879702699) (lf 11879702699)) (node (lf 43985633099788) (lf 9150639015030982262860) (lf 43985633099788) (lf 43985633099788)) (node (lf 64877763379250) (lf 101165136936982) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 85232590957989897410068490) (lf 136348502523990) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307581975) (lf 900822192269770806) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254343) (lf 128657491050586) (lf 65426915254343) (lf 65426915254343)) (node (lf 3326231) (lf 855785095410728998) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 109961632866332) (lf 999910174259544138) (lf 1204363)) (node (lf 1335331) (lf 954873082634993692) (lf 1335331) (lf 1335331)) (node (lf 864796144030826654) (lf 8412724206189379584058) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024035) (lf 108863999754248) (lf 6913024035) (lf 6913024035))) (node (node (lf 253969) (lf 109963377729590) (lf 253969) (lf 253969)) (node (lf 58827026571307) (lf 8265006130714777223212) (lf 58827026571307) (lf 58827026571307)) (node (lf 12027736546106338197510) (lf 14631370842) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925349) (lf 7969759128750899150860) (lf 1925349) (lf 1925349))) (node (node (lf 10537312403) (lf 128656283361386) (lf 10537312403) (lf 10537312403)) (node (lf 11215908654132681342992) (lf 109963243077684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 8634085149367948017748) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7305676349792728727578) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 1053965467436007520) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642742935) (lf 1080973873946427446) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622493385) (lf 126459138850916) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227943) (lf 7453277332776530870314) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 1116978478823964700) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275619) (lf 116558702215196) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 112163071557696) (lf 1597507) (lf 1597507)) (node (lf 57181383442468) (lf 5534689831825006821388) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1433739) (lf 12214951990) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 954857684774584364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118760746303684) (lf 15705112682) (lf 118760746303684) (lf 118760746303684)) (node (lf 110620845065368920025317422) (lf 7453376395475658784780) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 13690830859) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607889) (lf 8043735278220454035508) (lf 132504104607889) (lf 132504104607889)) (node (lf 12396716465226540220432) (lf 131955623329876) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3195139) (lf 747685504442744864) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 15301640203) (lf 2214846491) (lf 2214846491)) (node (lf 16711622839) (lf 8634031089679745056822) (lf 16711622839) (lf 16711622839)) (node (lf 51683154018330) (lf 693631310173929480) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309887) (lf 909820588586516522) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1188959098322862084) (lf 1026915279751708683) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369412773) (lf 8855473069064303984668) (lf 15369412773) (lf 15369412773)) (node (lf 8338874188302428700867) (lf 125357211287616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 8781316788803793485836) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 918839886428602432) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 8634085127377715462188) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410282221763) (lf 9150566957436944203852) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913489) (lf 828753600833699860) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563942549) (lf 1080980468130512980) (lf 14563942549) (lf 14563942549)) (node (lf 12550824099) (lf 9150566944242804670516) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 1053968763756265558) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326221) (lf 999887084515360800) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 16643981319) (lf 14966579355) (lf 14966579355)) (node (lf 34088820293658) (lf 9150593966940080570422) (lf 34088820293658) (lf 34088820293658)) (node (lf 52232909938767) (lf 101165136265224) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211601) (lf 108864000032838) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 104460584615998) (lf 286739)) (node (lf 123708011454623) (lf 819740899860201500) (lf 123708011454623) (lf 123708011454623)) (node (lf 11732412989545260630046) (lf 1026930678686318650) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332220182560) (lf 765703198936973320) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 81000834017446539126980612) (lf 1035926879670681652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 7822239236948668891180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 14228717652) (lf 125907571875973) (lf 125907571875973)) (node (lf 60480320979018) (lf 8781370831999322030092) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 12013756563) (lf 13422878806) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 8633895980591412068404) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 1008922871206690900) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 6272613645666841002010) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 1138774) (lf 120407060603027) (lf 120407060603027)) (node (lf 531454995955236886) (lf 900825490804703286) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 52232641372183) (lf 8634103170363527299168) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 101166210482214) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 85767678558215) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 1080973872201596956) (lf 3422871587) (lf 3422871587)) (node (lf 4362584112) (lf 125356808634426) (lf 4362584112) (lf 4362584112)) (node (lf 15369789635) (lf 122058139484168) (lf 15369789635) (lf 15369789635))) (node (node (lf 385035) (lf 954863185889493046) (lf 385035) (lf 385035)) (node (lf 90067113590792198824411146) (lf 954873083708735532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007083520195) (lf 1117015866312949856) (lf 127007083520195) (lf 127007083520195)) (node (lf 1974477) (lf 882806691430170636) (lf 1974477) (lf 1974477))) (node (node (lf 117108525670547) (lf 136352864600075) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 1080973873812209716) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 8486529211176512684116) (lf 14966972619) (lf 14966972619)) (node (lf 66528440295513) (lf 882806692369694746) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15944663597068) (lf 1117015862219309152) (lf 15944663597068) (lf 15944663597068)) (node (lf 7010591510958326464662) (lf 918834385313693750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 131956697071716) (lf 14564368585) (lf 14564368585)) (node (lf 3162411) (lf 972878685991010346) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 1053928081825906716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033746499) (lf 8634031095177303195712) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 6124985642184786214924) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695879) (lf 954865384912748602) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 8855392013067104190508) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 954875276960628812) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192090855) (lf 999876089399083020) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10256777031044682629126) (lf 981901276328181844) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959857203) (lf 8855392017465150701620) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1053962166686400598) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 792721500716531744) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 1117019160485757030) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184565) (lf 1008906378532274230) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245001371) (lf 765688905285599240) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342661) (lf 972874282441506864) (lf 3342661) (lf 3342661)))) (node (node (node (lf 145136608681990) (lf 1080958476085461003) (lf 145136608681990) (lf 145136608681990)) (node (lf 125906229436549) (lf 128653330300956) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 136352327729216) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 675616916899020812) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10805715085) (lf 1008911876090232843) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 9150611975841031946284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129207314768067) (lf 9150593979034708475980) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129789796432) (lf 828747003898052630) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 118757994446996) (lf 14228185172) (lf 118757994446996) (lf 118757994446996)) (node (lf 3557179428) (lf 8855446060660679245876) (lf 3557179428) (lf 3557179428)) (node (lf 48384216547348) (lf 1117021358502264918) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260687) (lf 828755800930730020) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 6715389547731715719196) (lf 1318945) (lf 1318945)) (node (lf 105015911211163) (lf 9150611981338590085174) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 909809593067159560) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342673) (lf 111063023288394) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 85771235328007) (lf 8781650082664010203198) (lf 1106053)) (node (lf 106113677893777) (lf 8855256896282189807644) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691372719) (lf 13423296570) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101313184) (lf 909818389160312840) (lf 15101313184) (lf 15101313184))) (node (node (lf 112710479093893) (lf 1116991672695062580) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589989) (lf 8412535047308448284716) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172896167502018) (lf 128656283091030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943819) (lf 828753600296828940) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465171) (lf 123158725189728) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 9150422829054728552500) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 1117009263874195540) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 720660608143589402) (lf 2023543) (lf 2023543))) (node (node (lf 8043492070650799079562) (lf 1053962166686400523) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015777091751) (lf 918844287360794678) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 8855473106447699329120) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 1071957877524906022) (lf 3211553) (lf 3211553)))) (node (node (node (lf 872488965) (lf 981870490002604060) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 8633995046589074866204) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389105) (lf 136351925076026) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 909831583300042760) (lf 15504007331) (lf 15504007331))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 1053952275511066668) (lf 129204361732267) (lf 129204361732267)) (node (lf 8486430125394151096454) (lf 1080989268317175908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1679533) (lf 999900281742016524) (lf 1679533) (lf 1679533))) (node (node (lf 14295474325) (lf 112159514869836) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607919) (lf 918833285802065972) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040845519) (lf 8634112170965712289876) (lf 16040845519) (lf 16040845519)) (node (lf 8121024600) (lf 7305766421785276301338) (lf 8121024600) (lf 8121024600))) (node (node (lf 86322065875085) (lf 1035953267681312868) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651826838) (lf 8486421108292781178934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 131956831289446) (lf 16711950553) (lf 16711950553)) (node (lf 3326251) (lf 7305766430581369323562) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 918828887084204043) (lf 1105927) (lf 1105927)) (node (lf 15369281699) (lf 8486511165991677591580) (lf 15369281699) (lf 15369281699)) (node (lf 13624713411) (lf 1008911876090413120) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 7010429357724455305228) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7600842271574581133446) (lf 1026922978950807610) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 1053936877918928940) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979623499) (lf 9150539935839179931724) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 7453178241490100633620) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 819742003734659206) (lf 1008922874092453972) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691405331) (lf 1008905279020646452) (lf 3691405331) (lf 3691405331)) (node (lf 6107586627) (lf 1026943867054456918) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 101165807829024) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 15436177510) (lf 6375596055) (lf 6375596055)) (node (lf 1581241) (lf 1080963973643943990) (lf 1581241) (lf 1581241)) (node (lf 120410617757850) (lf 909804095508938760) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260743) (lf 999903583229689918) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 11543085067) (lf 352267) (lf 352267)) (node (lf 10846928735012479320070) (lf 6715425585324827770924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940561512599404548) (lf 1008918480139583564) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108016365720617126) (lf 828747003226963980) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1204243) (lf 1053947873035026443) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 8855491092258906521644) (lf 4228259887) (lf 4228259887)) (node (lf 8634058123378647646346) (lf 8855464088253328293964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194289) (lf 720658409120333846) (lf 16175194289) (lf 16175194289))) (node (node (lf 118759605141652) (lf 123154362794070) (lf 118759605141652) (lf 118759605141652)) (node (lf 99517816152213) (lf 9150611980239078457396) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 16643981398) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195157) (lf 909828290805055524) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293661) (lf 8633850931400998748188) (lf 53330676293661) (lf 53330676293661)) (node (lf 104466155389082) (lf 8855491097756464660534) (lf 104466155389082) (lf 104466155389082)) (node (lf 123160269373598) (lf 747682203089190920) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244383) (lf 118759604682840) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 882809987549134910) (lf 155653)) (node (lf 87046201075363972919820304) (lf 8486313007608072929308) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244527) (lf 900825491073138746) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690018385) (lf 999883785980035080) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1663115) (lf 918833289358835764) (lf 1663115) (lf 1663115)) (node (lf 12282290339) (lf 8264952087519248678956) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289283) (lf 116561655021652) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642341) (lf 6272613637970259607564) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 136350985551916) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 9150621000632472748108) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 101165136740374) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 128652189450326) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101167217803412) (lf 9150666023434607001652) (lf 101167217803412) (lf 101167217803412)) (node (lf 48934106587207) (lf 125358956118106) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227927) (lf 7305676356389798494246) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138823) (lf 819740903416971292) (lf 8191264204709729747014) (lf 1138823)) (node (lf 15101075617) (lf 864776896133988380) (lf 15101075617) (lf 15101075617)) (node (lf 864796144299327662) (lf 1026922976333447226) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7181475939) (lf 909820588183601160) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046286980976582794) (lf 12080734260) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12349472934) (lf 837764094462738476) (lf 12349472934) (lf 12349472934)) (node (lf 8412670172896167501956) (lf 1026940575230492762) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407411765419) (lf 7305676342096147333132) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10182836931262867980292) (lf 126457260105830) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737416605713) (lf 105565196386356) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214727) (lf 9150566961834990714964) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 7010510430214329516058) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236565) (lf 1026943867054456843) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802102669463) (lf 1026930678417883190) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549291054346977364) (lf 136354475212896) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3227941) (lf 8781559997477323096102) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 1080949681804935196) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 8412670146501176623132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115624206496) (lf 1117002671636545600) (lf 106115624206496) (lf 106115624206496)) (node (lf 57731139264549) (lf 999910174259494920) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1433745) (lf 1116992772475125814) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 8633995055385167888428) (lf 129205167055019) (lf 129205167055019)) (node (lf 118760746303684) (lf 1117019164847833190) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129856929839) (lf 7969849200743446724620) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108525670533) (lf 1053954470104891403) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460881) (lf 9150503893848021368884) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395921) (lf 9150639019429028773972) (lf 53331750395921) (lf 53331750395921)) (node (lf 16711876792) (lf 8781650062872800903194) (lf 16711876792) (lf 16711876792))) (node (node (lf 86321998758028) (lf 1117018060974129252) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953526455) (lf 8265096208204882935862) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 136355548954736) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326257) (lf 8781505956480817807402) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1237127) (lf 981879286095626284) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 8855464061865049227292) (lf 11611185285) (lf 11611185285)) (node (lf 15235342531) (lf 9150593972437638709312) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 7969660049559096819724) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 12483387450) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 9150566939844758159404) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385788735498) (lf 1117004865827684428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 7453205263087864905748) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14563942551) (lf 1053958870366240852) (lf 14563942551) (lf 14563942551)) (node (lf 12550856883) (lf 12080300084) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1053967664244621398) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 891800692518862880) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 15704612970) (lf 14966595743) (lf 14966595743)) (node (lf 34638576115739) (lf 8486511180285328752694) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690034719) (lf 693636807732150280) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244363) (lf 909835988728627270) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155659) (lf 3244399) (lf 8191264200311683235902) (lf 155659)) (node (lf 123705863954589) (lf 900819991501651996) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638576148527) (lf 954873084648259642) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332622901328) (lf 765702099425329160) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 42334217805837) (lf 981883684142137396) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503646887) (lf 98967589650476) (lf 15503646887) (lf 15503646887)) (node (lf 112713432342661) (lf 1053958874459881556) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925227) (lf 7453205258689818394636) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 116561655423060) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 8043600170231632674868) (lf 11879702695) (lf 11879702695)) (node (lf 42336164282380) (lf 128656551526476) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023651) (lf 1071957876451164182) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 136348770959446) (lf 102815008792731) (lf 102815008792731)) (node (lf 65425170161687) (lf 8855274924974350483510) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106488855) (lf 131956025983066) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 882806693175001126) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 109961632899100) (lf 1071967769371410506) (lf 1335435)) (node (lf 2617548835) (lf 1008916278163537948) (lf 2617548835) (lf 2617548835)) (node (lf 860289795624386718) (lf 9150593969139103825978) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181459523) (lf 111063023042568) (lf 7181459523) (lf 7181459523))) (node (node (lf 385041) (lf 918834388870463542) (lf 385041) (lf 385041)) (node (lf 58826892337187) (lf 9150449846254446313516) (lf 58826892337187) (lf 58826892337187)) (node (lf 12027736550504854511622) (lf 1035951073020133472) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1925325) (lf 8191120057635816423436) (lf 1925325) (lf 1925325))) (node (node (lf 12147925139) (lf 131954818211952) (lf 12147925139) (lf 12147925139)) (node (lf 11216124826914795126800) (lf 1008916279774150708) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731143) (lf 8855446078252865290324) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 7453250302382673575962) (lf 16577781943) (lf 16577781943))) (node (node (lf 144131132739452940) (lf 1080987065200279648) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 135802505322663) (lf 1117002670965456950) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930389) (lf 9150639028225121796196) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260711) (lf 855785095679164458) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 10470121500) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338053) (lf 1008892084881113116) (lf 29140078338053) (lf 29140078338053)) (node (lf 4765294659) (lf 954868679890862144) (lf 4765294659) (lf 4765294659)) (node (lf 55531914428452) (lf 5682263784414951669772) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695883) (lf 864793392365174842) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 8043735273822407524396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14497161414) (lf 1117024662405972080) (lf 14497161414) (lf 14497161414)) (node (lf 13503521126143666798638) (lf 909804097522712588) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1237015) (lf 13691347020) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 8265096207105371308084) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12396716473473078771728) (lf 136353669906516) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3227907) (lf 828755800662294560) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 15301959780) (lf 2214846487) (lf 2214846487)) (node (lf 16711622839) (lf 8855392018564662329398) (lf 16711622839) (lf 16711622839)) (node (lf 50033282596890) (lf 720652908340805640) (lf 50033282596890) (lf 50033282596890)) (node (lf 3350935) (lf 8191264189316566958122) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188959098322862084) (lf 1035922481624170540) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281669) (lf 9150620974244193681436) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 126456722931776) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 6272568601973985820684) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 954868683447631936) (lf 3288604689) (lf 3288604689)) (node (lf 11879686309) (lf 9150593961442522431532) (lf 11879686309) (lf 11879686309)) (node (lf 129206375243971) (lf 119860458373196) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856913457) (lf 8191210134026410508308) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14564139157) (lf 1117009264881107028) (lf 14564139157) (lf 14564139157)) (node (lf 12550824083) (lf 119858847760436) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 1080990361923141718) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162383) (lf 87967910199328) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 16644104312) (lf 12819095703) (lf 12819095703)) (node (lf 32438948806682) (lf 123157516910646) (lf 32438948806682) (lf 32438948806682)) (node (lf 105784551419033653416149022) (lf 855766396733407240) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244369) (lf 1071965575314260038) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 1071961172301447230) (lf 548883)) (node (lf 10805813393) (lf 8412535038512355262492) (lf 10805813393) (lf 10805813393)) (node (lf 106115691405495) (lf 1035937877941076026) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025179297) (lf 101166210138120) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95118293082253) (lf 1053941278180196404) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879637157) (lf 819749695953223724) (lf 11879637157) (lf 11879637157)) (node (lf 125908377247941) (lf 123158724870230) (lf 125908377247941) (lf 125908377247941)) (node (lf 60480320978986) (lf 6272631652368769122316) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 14161240211) (lf 13422477323) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 8855256909476329340980) (lf 12819226795) (lf 12819226795)) (node (lf 13758980237) (lf 1035944469373567060) (lf 13758980237) (lf 13758980237)) (node (lf 1859763) (lf 828750302701420570) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 1008926172627337306) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091763) (lf 7822284278442500816950) (lf 105015777091763) (lf 105015777091763)) (node (lf 4353854988144777773126) (lf 8855464099248444571744) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3293467) (lf 972878685722574886) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 85770967367708) (lf 1597603) (lf 1597603)) (node (lf 6644097059) (lf 1117002669220626460) (lf 6644097059) (lf 6644097059)) (node (lf 4362584096) (lf 126456320278586) (lf 4362584096) (lf 4362584096)) (node (lf 15369789603) (lf 12348882952) (lf 15369789603) (lf 15369789603))) (node (node (lf 647179) (lf 100064618528822) (lf 647179) (lf 647179)) (node (lf 90068884478223274941366282) (lf 109962706206764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007486189767) (lf 15034024032) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974445) (lf 909828289194442764) (lf 1974445) (lf 1974445))) (node (node (lf 117110136283283) (lf 1638535) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 1117002670831239220) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 8634103163766457532500) (lf 16040714443) (lf 16040714443)) (node (lf 66528373178456) (lf 891813891624452122) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 17594132365324) (lf 15033171975) (lf 17594132365324) (lf 17594132365324)) (node (lf 9076653869361651925158) (lf 8043699250522946633782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 136354743648356) (lf 16711885013) (lf 16711885013)) (node (lf 3195179) (lf 101166479114282) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 864785695783780396) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1080949679992782876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6644392003) (lf 8855392024062220468288) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 6272559594774731063308) (lf 1892455) (lf 1892455))) (node (node (lf 1433759) (lf 102263910219834) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 9150539918246993887276) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829174317131) (lf 8265096220299510841420) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192058063) (lf 8191327223218675843084) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517546408279781031942) (lf 1008922871206674439) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187619) (lf 9150539922645040398388) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 1080983764853276758) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 8781442900588476366880) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 4228112411) (lf 4228112411)) (node (lf 1515701) (lf 1026920777310191670) (lf 1515701) (lf 1515701)) (node (lf 122060489244874) (lf 792710503452475400) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162439) (lf 891817192172601406) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 1080958477897957420) (lf 1138699) (lf 1138699)) (node (lf 8412526040113556504708) (lf 9150666010240467468316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505150469) (lf 954875284611039308) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108016365720846502) (lf 8781325796003048243212) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456909) (lf 1026926274868150283) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 123158993305676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129789796400) (lf 7010456384819777716246) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 972878685320429716) (lf 14227767307) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 3557179412) (lf 9150593965840568942644) (lf 3557179412) (lf 3557179412)) (node (lf 46734747664404) (lf 15704342614) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293455) (lf 7453250307880231714852) (lf 3293455) (lf 3293455))) (node (node (lf 35736342749213) (lf 7822194192156302082076) (lf 35736342749213) (lf 35736342749213)) (node (lf 102816351084699) (lf 125356540198966) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 82468740972552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178841) (lf 1071967774337515594) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 94567328481287) (lf 1071961172301643838) (lf 1138821)) (node (lf 123705863938193) (lf 9150404801462079504412) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691372703) (lf 9150503897146556252218) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958062240) (lf 999890383049900040) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 112711552966797) (lf 1116991672963498036) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882275492) (lf 8633895976193365557292) (lf 101166882275492) (lf 101166882275492)) (node (lf 7822338331541218279556) (lf 131954818023510) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943787) (lf 7453232280287582666764) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801122323) (lf 125357748445284) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 14227783764) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 6272631660065350516762) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618172539944263818) (lf 1053962168901124186) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015777091735) (lf 954873084379824182) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 126458870415456) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244321) (lf 8191210143922015158310) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409359877) (lf 1026906486276390940) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 8855355975473992138780) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389089) (lf 954873085050912832) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442819) (lf 972881979022753800) (lf 15772442819) (lf 15772442819))) (node (node (lf 81605370723245044590002182) (lf 1035927979182309430) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 1080973873275338796) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035937878814244998) (lf 1117018065336205412) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992568731861164) (lf 101164465848332) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 12147925125) (lf 981896878281670732) (lf 12147925125) (lf 12147925125)) (node (lf 12953460909) (lf 8265060178308352278580) (lf 12953460909) (lf 12953460909)) (node (lf 1071978770998051014) (lf 8855473099850629562452) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712122584) (lf 7969849208440028119066) (lf 16712122584) (lf 16712122584))) (node (node (lf 88521223348365) (lf 1053967664244621323) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288719541) (lf 8855355989767643299894) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885001) (lf 136354877866086) (lf 16711885001) (lf 16711885001)) (node (lf 3178801) (lf 7453340383171314171946) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 954857684640038923) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 8634085118581622439964) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 1026926274868330560) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 7231790286609372577804) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 1035930178205564986) (lf 1187857) (lf 1187857)) (node (lf 26391299309604) (lf 1080958476085805100) (lf 26391299309604) (lf 26391299309604)) (node (lf 58829979639883) (lf 116561923440716) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317913796814) (lf 693635711844433940) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10805764245) (lf 1026937269984591883) (lf 10805764245) (lf 10805764245)) (node (lf 12282405043) (lf 1026919677798563892) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 1053965465221333078) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 999900283084193824) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 1080992560946429963) (lf 6375858207) (lf 6375858207)) (node (lf 16711688377) (lf 1116992771199778870) (lf 16711688377) (lf 16711688377)) (node (lf 999919527894007962) (lf 999876089398525960) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293511) (lf 104465953521726) (lf 3293511) (lf 3293511)))) (node (node (node (lf 614411) (lf 11543863340) (lf 614411) (lf 614411)) (node (lf 10847144907794593103878) (lf 7084360466799689891884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940565910645915652) (lf 1035940077903855692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870067985174806694) (lf 7010456379322219577356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 1053947875249963072) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 9150638997438796218412) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 9150611993433217990732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175186096) (lf 828753600967917590) (lf 16175186096) (lf 16175186096))) (node (node (lf 1269787) (lf 123154631229526) (lf 1269787) (lf 1269787)) (node (lf 101167217918116) (lf 125356405981236) (lf 101167217918116) (lf 101167217918116)) (node (lf 118761551708356) (lf 8412724223781565628506) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227925) (lf 7969849213937586257956) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293649) (lf 9150359765465805717532) (lf 53330676293649) (lf 53330676293649)) (node (lf 102816283967642) (lf 9150639002936354357302) (lf 102816283967642) (lf 102816283967642)) (node (lf 1008928926708908190) (lf 765696601867108360) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3318163) (lf 122058139566174) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 8781532989073698357310) (lf 286725)) (node (lf 10625756967207516225552) (lf 8633886960198017777692) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244511) (lf 9150449853951027707962) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690018337) (lf 765699900402040840) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155085) (lf 954862086377865268) (lf 1155085) (lf 1155085)) (node (lf 15503515811) (lf 8412526040109193527340) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182403) (lf 1008922878186094676) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621357445551800420) (lf 828750301761896460) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10403094675) (lf 12886040640) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 7527091336166825705524) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 126457528238156) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 972878684648833046) (lf 811059) (lf 811059))) (node (node (lf 85232590831888008332066826) (lf 131948912230411) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 126458467762266) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277079) (lf 8781415882289246978086) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 837755301926486044) (lf 909835983359918150) (lf 1204359)) (node (lf 123708011454609) (lf 9150449837458353291292) (lf 123708011454609) (lf 123708011454609)) (node (lf 864796144299327646) (lf 1080966172667199546) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778806307) (lf 999892582073188360) (lf 6778806307) (lf 6778806307))) (node (node (lf 7527046286980775231620) (lf 864791193341919286) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12349472932) (lf 9150422824656682041388) (lf 12349472932) (lf 12349472932)) (node (lf 1630279) (lf 1035947774485250138) (lf 1630279) (lf 1630279)) (node (lf 1071985919098699946) (lf 7453250294686092181516) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10182981046450943836164) (lf 128656283328618) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62126769446957) (lf 918844287226576948) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 119860995244116) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 6494019610548032061466) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 1026943869671735392) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642841255) (lf 1035937877672640566) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248956297302) (lf 8634112179761805312100) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3162407) (lf 828759099868315690) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 1116978478555529244) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 8634031075386093895708) (lf 1351717) (lf 1351717)) (node (lf 869299194036617376) (lf 13423345728) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731139018789) (lf 999917870841004040) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695889) (lf 12214255623) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 9150503889449974857772) (lf 129205167022243) (lf 129205167022243)) (node (lf 118760746303684) (lf 15436677222) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129856897071) (lf 8191210129628363997196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136348821) (lf 1053954472319729740) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174817457) (lf 112162266251316) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418129) (lf 128657088397396) (lf 62127843418129) (lf 62127843418129)) (node (lf 3162371) (lf 6272631663363885400096) (lf 3162371) (lf 3162371))) (node (node (lf 87971467526284) (lf 1117018061242564708) (lf 87971467526284) (lf 87971467526284)) (node (lf 136902151184567) (lf 8412670160794827784246) (lf 136902151184567) (lf 136902151184567)) (node (lf 51683154083914) (lf 666609712007053320) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162431) (lf 7453367404769078444074) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1368199) (lf 1008900880973791243) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 125354795368476) (lf 15369347237) (lf 15369347237)) (node (lf 14161633475) (lf 123158187999296) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 8191020978444014092300) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 109964048203787) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 119858310889516) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813212455107) (lf 13690912844) (lf 113813212455107) (lf 113813212455107)) (node (lf 1076488969238724782) (lf 720657309608706068) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14564139159) (lf 1080980466318344199) (lf 14564139159) (lf 14564139159)) (node (lf 12282388643) (lf 8265123228703135580212) (lf 12282388643) (lf 12282388643)) (node (lf 981901281160872082) (lf 1080989262411497558) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244301) (lf 909815091028377632) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1117024658043895920) (lf 10671579287) (lf 10671579287)) (node (lf 34638576050203) (lf 8634085132875273601078) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001999) (lf 747680004065902600) (lf 53332690001999) (lf 53332690001999)) (node (lf 3342667) (lf 972886383511928902) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 909831585313407038) (lf 286731)) (node (lf 12953329823) (lf 7527091322972686172188) (lf 12953329823) (lf 12953329823)) (node (lf 96111964126363120197550110) (lf 981894682412531770) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332622901280) (lf 792723697592205320) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 80999653353768227677749252) (lf 1008905281906409524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875298467) (lf 900819992575393836) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377215173) (lf 1080980472224153684) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 720652911562194956) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 116561655005195) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 8264961099116549947444) (lf 12819243183) (lf 12819243183)) (node (lf 43985633050636) (lf 9150666036628746534988) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023635) (lf 8191210135125922136086) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 1106006) (lf 120407194837147) (lf 120407194837147)) (node (lf 531458844581576742) (lf 9150422830154240180278) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 47834326425623) (lf 136354072559706) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 891813892429758502) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 918820095219302428) (lf 1071975465952673872) (lf 1597579)) (node (lf 2885984291) (lf 1026930676673052700) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 123157785346106) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 12348686344) (lf 7181459491) (lf 7181459491))) (node (node (lf 647185) (lf 954863182198259719) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 105564659515436) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821735768159698950) (lf 1053965471529648224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925293) (lf 7453277316283856453644) (lf 1925293) (lf 1925293))) (node (node (lf 14295408787) (lf 131954818244720) (lf 14295408787) (lf 14295408787)) (node (lf 91882494649641645491191824) (lf 1026930678283665460) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449862223) (lf 9150593983432754987092) (lf 7449862223) (lf 7449862223)) (node (lf 136356019617974) (lf 8191120065332397817882) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 17594132414484) (lf 1117015861950873696) (lf 17594132414484) (lf 17594132414484)) (node (lf 135802505322647) (lf 13423263798) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272277) (lf 128658162139236) (lf 15101272277) (lf 15101272277)) (node (lf 3309863) (lf 891813892698193962) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 810742500255236140) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 1026906483659030556) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 8043735284817523802176) (lf 5033730115) (lf 5033730115)) (node (lf 57181383196708) (lf 5903624713299868942348) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1302663) (lf 109963646165050) (lf 1302663) (lf 1302663)) (node (lf 8633913990596238000266) (lf 8265096202707324796972) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14497161412) (lf 16107765872) (lf 14497161412) (lf 14497161412)) (node (lf 13503521126143398363182) (lf 8781559983183671934988) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 47832447049751) (lf 116557292945492) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 8412670159695316156468) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078755344) (lf 1008926169741606998) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3252619) (lf 7453250305681208459296) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 1053968765970890854) (lf 4228128799) (lf 4228128799)) (node (lf 12953526453) (lf 9150539923744552026166) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066955) (lf 738667307118723080) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178821) (lf 909820590197129258) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188959098322862084) (lf 1053936877918584843) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 99517413499013) (lf 8855491083462813499420) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505150531) (lf 128655746220096) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 7305586270103599759372) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 105562445103168) (lf 5436088337) (lf 5436088337)) (node (lf 11879686285) (lf 123156845821996) (lf 11879686285) (lf 11879686285)) (node (lf 120410416439491) (lf 8412724216084984234060) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856716849) (lf 7969876226739257507860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14564139169) (lf 1117009265149542484) (lf 14564139169) (lf 14564139169)) (node (lf 1482805) (lf 8412724202890844700724) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 15435874390) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 1071944679627030560) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 16644137080) (lf 14966579351) (lf 14966579351)) (node (lf 105015911276715) (lf 8486529194683838267446) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 882787994900283400) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260753) (lf 111063023091786) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 8191327250706466537534) (lf 548899)) (node (lf 12953329821) (lf 8486322014807327686684) (lf 12953329821) (lf 12953329821)) (node (lf 106115691405487) (lf 1080973874214862906) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101313240) (lf 855775192826560520) (lf 15101313240) (lf 15101313240))) (node (node (lf 112710479126669) (lf 1080962875676033076) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416508069) (lf 8043600165833586163756) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289221) (lf 125357748158550) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320782378) (lf 7453223273088327909388) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 7748434236364146507923) (lf 119860190306394) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 100067638165556) (lf 16040452267) (lf 16040452267)) (node (lf 13758931085) (lf 1053958868151484500) (lf 13758931085) (lf 13758931085)) (node (lf 1728691) (lf 7010483408616565243930) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 1026940571136852058) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957927) (lf 8412580088802280210486) (lf 101717107957927) (lf 101717107957927)) (node (lf 4353854988144777773078) (lf 9150612004428334268512) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3326235) (lf 999900283486847014) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 85767678558219) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 13423050780) (lf 11208532131) (lf 11208532131)) (node (lf 35738289045536) (lf 9150639005135377612858) (lf 35738289045536) (lf 35738289045536)) (node (lf 15772475619) (lf 130854232637448) (lf 15772475619) (lf 15772475619))) (node (node (lf 385055) (lf 100064886964278) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 1008916279237279788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127007486173379) (lf 1035953272043389028) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876173) (lf 101164465651724) (lf 1876173) (lf 1876173))) (node (node (lf 10537312389) (lf 1638539) (lf 10537312389) (lf 10537312389)) (node (lf 12953460911) (lf 13423247412) (lf 12953460911) (lf 12953460911)) (node (lf 14966972615) (lf 8855464092651374805076) (lf 14966972615) (lf 14966972615)) (node (lf 8121139304) (lf 909828290133966874) (lf 8121139304) (lf 8121139304))) (node (node (lf 88521223397525) (lf 15033491552) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651925142) (lf 8265060179407863906358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 128658296356966) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244331) (lf 1071957877793341482) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 109962705862667) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 10469687324) (lf 11611185315) (lf 11611185315)) (node (lf 3615931174303144902723) (lf 9150539929242110165056) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 61029942616163) (lf 6493920523659648335884) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1695903) (lf 981886982677020730) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 116559775957036) (lf 26941055131661) (lf 26941055131661)) (node (lf 50032947060803) (lf 8634031101774372962380) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192058031) (lf 6272586620770541846548) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282159251) (lf 1008922873824018516) (lf 12282159251) (lf 12282159251)) (node (lf 3557187603) (lf 116560312827956) (lf 3557187603) (lf 3557187603)) (node (lf 5704933395) (lf 1117012562409111638) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 891813892027105312) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 15436144742) (lf 6375596059) (lf 6375596059)) (node (lf 16711622837) (lf 1035927976699150390) (lf 16711622837) (lf 16711622837)) (node (lf 122060489244826) (lf 101164465094664) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211591) (lf 909831590682116158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 1116987274648551468) (lf 106507) (lf 106507)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 55531042021381) (lf 112163608510540) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071983720075411622) (lf 6125012663782550487052) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879587985) (lf 1026926277485690944) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 8634004080183119200394) (lf 8486529206778466173004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129789599792) (lf 8191048005539336503318) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 118759605059732) (lf 14228217940) (lf 118759605059732) (lf 118759605059732)) (node (lf 29140413874196) (lf 123157382692916) (lf 29140413874196) (lf 29140413874196)) (node (lf 48384216432660) (lf 1117024657037197398) (lf 48384216432660) (lf 48384216432660)) (node (lf 3326223) (lf 765702101975515172) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293663) (lf 774704903586414620) (lf 53330676293663) (lf 53330676293663)) (node (lf 104466155454634) (lf 8855473083357955145782) (lf 104466155454634) (lf 104466155454634)) (node (lf 123160269373646) (lf 999881586956746760) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277145) (lf 130854232637520) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 136348502523915) (lf 972885277557784644) (lf 1204357)) (node (lf 123708011454621) (lf 100066027552796) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911309487) (lf 8855392020763685584954) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101264032) (lf 1071947978161569800) (lf 15101264032) (lf 15101264032))) (node (node (lf 6346382602072256233604) (lf 12080021511) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101166882275492) (lf 8855256905078282829868) (lf 101166882275492) (lf 101166882275492)) (node (lf 8412634141899923931268) (lf 136352864600150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772246187) (lf 6494019602851450667020) (lf 15772246187) (lf 15772246187))) (node (node (lf 29139004465157) (lf 125357748158475) (lf 29139004465157) (lf 29139004465157)) (node (lf 1450033) (lf 7527136372163099492404) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 8265123246295321624660) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 828752501724708890) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618171440365453450) (lf 1080983766665396314) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135802505339063) (lf 109963377295414) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882133) (lf 128657893703776) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277089) (lf 8781505954281794551846) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483101701) (lf 1035913685531148316) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 112160655638556) (lf 11476983971) (lf 11476983971)) (node (lf 106115691323553) (lf 1008916280579457088) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442787) (lf 999903577189629960) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187979) (lf 1053942377691824182) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 1117002670294368300) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035941177416278150) (lf 15302459492) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1957999) (lf 1071957875780075532) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 1008918476045942860) (lf 14295408773) (lf 14295408773)) (node (lf 16174686381) (lf 8412634130898297126964) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412365) (lf 9150621005030519259220) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712122552) (lf 8191210137324945391642) (lf 16712122552) (lf 16712122552))) (node (node (lf 720662262378037388) (lf 1080989263955099748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416639157) (lf 9150503894947532996662) (lf 12416639157) (lf 12416639157)) (node (lf 1117015867454554312) (lf 9150666053121420951658) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211569) (lf 7969849217236121141290) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 954857688331354156) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 9150593952646429409308) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235326147) (lf 1080969471202082880) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780423) (lf 7305577262904345001996) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1140957193) (lf 1053944576715079738) (lf 1140957193) (lf 1140957193)) (node (lf 26391299309580) (lf 1116987273641639980) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829979607107) (lf 1008918473160179788) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317913796782) (lf 8781343814799604269076) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12416376981) (lf 1026937272601968724) (lf 12416376981) (lf 12416376981)) (node (lf 12550840499) (lf 1053941275965440052) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 1080987063388209238) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 101165808025632) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 1080992562758418538) (lf 10805829787) (lf 10805829787)) (node (lf 16711688377) (lf 12214517814) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1071933684510195720) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 1071961177267748926) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155211) (lf 837768496066019380) (lf 1155211) (lf 1155211)) (node (lf 10847144912192639614982) (lf 7527082324569524437036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342723) (lf 1053954476413370444) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243941) (lf 7305604284502109274124) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812111379) (lf 1080969473014235200) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 128654404042796) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 125358016593996) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 6494019608349008805910) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 125353386082390) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217918100) (lf 126455917625396) (lf 101167217918100) (lf 101167217918100)) (node (lf 118761551708308) (lf 8855446081551400173658) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326229) (lf 8781505953182282924068) (lf 3326229) (lf 3326229))) (node (node (lf 10625612834976808796176) (lf 94568469331996) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 855786745484361882) (lf 128655075131446) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123160269275294) (lf 855768595756695560) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342687) (lf 1071978769453793374) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p35904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3604182cca0bb020c82e42cf81060b3a82fc08320bd12ee03484ba82b701940ad40a180fe028204fc07f013d029603f80a4a0970204825419b8102066a0ccc0810331067e040819e897b01a425e44bf80d212fa8c5c7290e7941e62309078a077019c81d47b38f660ad2035d13b00d5462603c80ff034a0612772cee5034e06947304ee59d1a06a4772518785f603b4218832a898301a4260518583ca18028c1c6150f9707942ff47af8ffa1f2a3cac7950f5d46067c8838b1e051f9e3e687e68f1b205c3c651278032449c3d7517f820e00da8bec1e101b51ed601a84a28ee71ed415b45c58b8a1c2a13ec06104f902f63b980bca2f716e430f51798ab241828bbc33701b545d619c80daa2e71bbc2a551718faa1d5a8b7c78f0fad45b602e806aa2d71d5c039512da25a081a8a9c45322a527e64fc80bca19b0bfc86650f98fae1f8e40c87e28edb020c18580da89f3021427c406f80ba02f43b688170eae01bc00390ce86870d0c06d406d80ba01b23ecc0bd21f2054a3b8c0bd0eda1dc440b88150eae1f64036c06d095145a61d5842c89fb021427e516383aa01e48b151678c0615328b2c38b21bd458e081838b22114586393870aa2bf00ec049515d81d214941c6515b8a3a017422984aaa2b3017425551578fd2152a036c00900d91dde3bb80bca2ab01740a951538d1e1392833c60920cd1d3e3ad87ec871b01743a74389871a0e2438551518eda02f2867d0cf04f944fe1c5913ea28f01748a3514f8eb61f028a6c0e700e70174039514b8c0617da8a4c16d0c3d451e01f806aa28b0174876511f80ba447a8a1c43106614506304854ca27f0c1486fc05d21fa1ff43d7827b0026001c86f50fd80ba1d7c3c490fc93f327e414047c9901e1f2289ec7850f21439600c80bd21ca1d2a3dcc7fd0f711f7e3e687de8f2b1ff43ca476f8ede02f2873c3e7017a439c0c25067817a1534833876ca277442c0ff513980ba037c047806d226f1d6c3b351358ab217842e451338bc23662898c1e9225f0c3c2144cf79b06136c67b42b380f60aca896c7850f3944ae3f987cd0ed51da63dc87fd0ed143de03f80f505d643da894c2250c3d449e3fe87528eeb1dd405e508986a60dd23d9c7b321120caa892c3c90769448e0f4842ca2430f6c220511f808201ba88ec6810e6d446e22490c781e6431a3bdc77b10321d6288cc35307d5445e2aa870aa22b10b40f18448a22714ec2fe511186a60dca887c2b50f6b02f487287b4a21b205c3d947ab902a1eaa885c79d0eb720543ad510980be02f487c8154a203035c21650fb8f6a43ec196476590321d923dec7bd065943de028809ea1e701ec030823122020ad43d48a0590321ed24fcd0f70f551e9e03091008ec7072c0d380bd01221db440b87628eab27e4502824f14c11d263d387af0e921d543ab87dd21e5441e3b880bc8e9f02f43b687710e921d3c3ab87d921e743cc0375105817a12ac3b89103902a1f62880c23104f943fe2298593095d43f6035800502a143ee40c87bea1eb43d405e4785902a1e1287cc78521ef20543b850f58ee642040a847c38eaa1f0a879c0090955431e03f81bd218d1e0640b8780a1e3017c01f90ef81ce43b603590c9817a43243ab4793901e1e4a86dd0db0f4d43ae0e98150a1d3205c3d3478f90321e3a3eac8170fa9439e3c790e590321dba871c43f085143863cc8200833b02040ce47878f0e203c3d650df82a201ac86ec78121b7205c3ab50d98f36435e40c877aa0ef021483b50d58eaa1eba869c6250d25434607781fea19f1ebc05e87550ee94336118827aa1970cac3dec0bd0f7a432640b876ca18f013c04f50c584d6340a0d0c0810341109e29b8600884b109c06a8424a18712242be50c18b621cf285fc31f086542f62d08738a177154c2b950b986ba0dfa85bc3cd0e8542d683d8036a16704e485750b181b217fa857c35f215b0f641bf50a9842a42a2855c1f3215304ec0e050a78ab21722852c5a115b1428e0fd8434a1430f5484fc35f02820dfa84ec21f0c3d0d2e1fc83fb06d60b2a19dc34b0676036a84dc097043a070a84cc21b012e070a84bc3150591425618982caa127154c2b8509187f20ff4847c08304720c54165508d8a6e41ca2fdc4610bf5422e042853108c213f2681c3cf06f933ee67d8d030cfe1a146824d039a1e1a046814cfb99fa33ec3418cf6a113205c3de50878186031c2fc50858a6e07bc2fc47c7902e1f1a25cc0690971000600480050002147c2c684a902a6420e3ed9081901e1e1a83fc35f06f941f606680d3006d41ee11d823d0e3141e60348531097141de29984fca0eb14ec06d507383ca17e2838c7290e851fe640b87f8a0df03040678228a0db16dc3a2506b81ee0d32834c5490faa419e40b87e8a0cb0c4437245fb810a14c427a45f78bf6035c2fb506384e6098401b506189b6171a82fc69d062e0b3282ec23f0591416e26d8696a0b31c5c38783c9051a0ee21dbc7170e1e079c0f483b6a0af136c2e650558cde40ea829c10b022a0702828c70f209f0f34826c5bb0e81412e08a819aa0934124696859f1abd41262d085a31a31411e3908738a08b157c2b08036a0871ce4820c70306e540fe2d98b32a07b0d6420183e89f3b406c80586611f3940ee11f8313052540e62f090378ab2171a81acb9f0b422e8a819c32705b9) (ReplayFast.packedGroup 6 0x78c06d52e381ee4b860f280daa5bf14e425f52dd86160b9411c82c8a5b71a146614cbb8d061a0465d52d98aaa172296bc6850c9d4b56312864ca5a74af406d808107f94b4628185011cb94b3e1938432a417482c25452cd81e6398a965c51f241612b287dc68f21f54b2601d92c78a0602423ddc7cd0f754b163378292a5871a3c27152c183a6040c0c252bf8e9e152a8d5c04b23554af6041831501b51dee2b7877b22d94aee07e81031c991dee3bd8126a5731d2c3ac47d980be1f6289ec1d3030a44f40a952b780b200da95ac22f05b20aca959c6390e5a1c62958c0c7018a1b8a957c2f7045e0b5415a52ad8a5a196425552ab83ce04340ad527f8a6249fa954c1e907e60c5421152a787e6425a952c08d0a1d0bbe17792a381ea028a950c41506ca0fda94fc53b20c94a762dd8744a53713cc2ee52998aa616742b952978c461c2a94ac6230c954a4e19e8448a5230f743a2528f87b24a3609c837ea517098c1be528982820f441bf5287820e0662942c55d21854a0e18a842aa50315742be527f88c212ea93ec07700f649ee12782e0a4f31c1c32644a580fa01dc286449b8936008c25252778aba15fa93ac35f07f949ce2ae8580a4e301dc03d9244a4df168c39c526d84d60a9a935c48f0b0549a61358384a4cf0d741c0526585820ff2931c6850e6d49862cf8572a4bf06542eb525d868e112292dc315085149662b992578e021ce292ac6ff0c910d0e2ae85d4866b0cd41a152538b3e411a928c71f0e71087610e820d01b5493e2d78616a49b166c39c524b828e0e0a924c59b248f04ec2bf5245864e0b7a921c121036549062cf8738a47f09ac1be523d8d7e1a5a91dc3db089148e62008434a46f0b041fb523586a60fb2919c239059548c603e8077244d48be03e807b244148b61e78384a4571c6c39c5229867a1102913c5430a15489603c8077244707ec0d852218c4a1a6290fc5550b99448e18a83f32245487603087dd22064354883800f04f9486e03e85291011486603f80f301b53c3e22c84c309713bde02980a09deb3bd40e98f0e9deb3bdc77a81db1e7d3bde0ec81d503ba3bda787c1d703aa3c3a90bc4532419482629b81df2412174410e85f8a42b017c2c990f321060552207c2fb0862103a909c041242303a48b6520f80824836255920ba2e245b2904c5d1209546a606380c52352481e31b86e2a40b16e430e52038862073c03552018792056a8ffc1d9071605428fec10703be06dc0cc51c981ca011c2838092a1f70b5411790faa24f449c13e50258dca47243715023a04a14842959022a04b40ac28f90248cd700cc084810b09821996332866b0e3147ee23284630e31439e03d830121cd1dce03d830107ce1dca8fcc65d00e2436e86d827ca30346047eb51f7845a451c86d827aa3eb0d741be51f38a4220228f8c06503da036a8f7c03b0a0e47b68b691eba26e02428bec06522f947a61819106a3cf148c40451e587ce0c043c6910d23ca004c15b51e587ce07540c251e38852478621591df86ca0ff28eec78f0f3607fa8edc41901b541d60f89074a3b3182c2a451d7889a12a28eac10502b5474e8b184a0a3a314ec8d451cf8a6e13028e6c2f90cb61bb43655075863a41d28e5c537097d472631b8678a38f01cc3a78548a38b182c8e1c073221608028e0c459237f14dc25c51bd8f1a061a8ddc507012146e632e8ecca36f1adc25051b5a1021d428d9c35307d146c606280c3085146be1ac83eaa35b164c0aa50e1901243828abc80922ad46ae2b78126a3530c7437251a788b213028d2c2d30145468e1f18184a0f741ec13a51a1a1b643328acc0e922b1467e22684aaa33b0c748cdc53901b543ee17b90fb0569466618e8428a32f0f8c2178422a32b46443b351938eb601ca8c8c75b22d9463e22c84a08f6701ec16a822f0f65458e22f845d0e310bc602882f10a2e028a8afc1d7101145768b690dd21d5456637785230a95455618e842a8f4b0d441b943bb84a61e943db43b387661c441dd47b385ee1eca867c061219d27e603089f88ec703843b1515380fa45723a4c0630e9143c60e690f0a2a303ac2a451418a4245028a1c2fb228544e603e9152a1ff0c148b150f38a4e43fa40cc0772271205e0e69154902b147c8ac481380ee457a408c2ff21e501c602e8070830b01e40c2427b80c209ea049c07701250ad603d82b4830f01e40c3418b80f2062a255c0630955023e03b808e89c701f427144a980c612a2257c063095d12b603184ac831301e40c4427f80c209fa141c06105050a06030828082ab017c0aa415380be054a0a8c05f02a1138603e84e0812301dc048480f8a86142215bc07b056d139603e84e48e9b20543a647a5902a1e923bec8150ef9202640b91508e8f205c3a34807902e20223f0c8170fc11f363e68812900b1f3440347ff8f9a1ffa3f9c7cd0fe51f4e3e687d28ffb1ff440847f78ffa20123e8c80f0fed1e7e407879e8e9720643a547a390321f423a9c8190f4500663a980188ea31d4400c474d8e9a00623a5c74b00311d1e3a3801880d7039c02e806aa19b018486650eb8206017c87551898396462284ac0832129425e0419096a31b185484644f5810a13d2053c07f014d028e03f80a2a0ab019c82a44f7810a13da27dc08509f50a4e033829285a3020c16842c981060b22165c0830595)) (q (ReplayFast.packedGroup 6 0xb548c34749a41a1d22197c7ed0dde0bf4883854d0a9607dc27f91a5065d0a0e1188282a81301540a54ff39fe640043478fb4a80f1a143418da6a80b11cc96a45998b3e154c2cc4d01a52a192c3128d00a80703d4175834ca803331c3608ccaa7ff18c433953fd87fa0b948484d059a7e11cc6824cc58cfe1a146624cbb997a32ec65b4819807620622e8c1150ba14fee305854ca7f315742eb53f78c7600da9fac44f0a0213829f9c3fd0859425611f9094a7e306dc825404d809a191c23d45fd8a6617f21ecc3d90e7d1b7e11b82928dbb1b7406c86de92f71c7439b495792f6255c2d0894e92f7168c2cf897aa7df0d4438553918cc24e429f6c1b901414fae3d4827ca7d3174c0cd53e7870e4aa274ec07700fa3a729f2c1db27c7164c0a953e183b605429efc327087146468c8879ca7b706ac9ed53dd80f608c43a553db81c202429ecc2db01254f5e0b781c6a7ab0abc81e45f18f161ffc2f853d383f6184a11ac0e704694f463ab916ca79f08c486753cd849e0de23d3c2ff0f4d4f2e01d915ca3db1c0c1ba4235834e47b2119c23504661c2a3b1c0790ec519ee33d870d0ced4f2601d90eca78f004425753c5807a45b28f6c03b23d917f62e985fca78708b49cc53c188a6138297ac1d325e937e62aa85709b9b4f046e681a91bf14f060d581a51b954efe127864ea77b1acc35484f6a5734ae48b6520d802e001c90653bb86a24d029dcc5bd275d4ede020916d08f64ed63d18758a7671cac1e3873ea763451c3ab827910114ebe1f08744a75b01a4266520f889a483a9d5c7a308f1481e33c92070cf54ea61f093a5274e019403480671ff23fa47848f970b1a1d0c39489830cba3ff29d3c0d3019e17fa9d2c5bd12694e8e395873ea7430d442a99160a73f019c032835d07714e760348067273718c433c406d8eba1f6c036440f839e103a9ccc2f9219d1d263a4827ca72f1c4c38b8244a72b0b441b283f894b3293c2d08a58a72708b49c8c30704f94e3e2a4938da3221fb29c5c6d90c6e19ca8b4c31922d14e2606380c50dcd4e1e289938588b613d22e8c5d103414e0e2e1818a88270c24209538180be076c3ba537f818202fc22d8057006d4df62e985fa85070bfc141537b8222056a9bcc1bb250d4dde1e28442a6eb02340da53738e3a1cd29b8c72b216d4dbe3128648a6db1c042b9536b878242e29b4c64b0dfe1cda9b3c1e325794d960e181c1009e028a9b1c363026a0e0a9b0c6c10c521a4a9afc483092600da9aec3d502ed4d6e2d79276a6b3014c05353578aa21c2a9aacf831f221a3c7cd535382320dda9a8c3ed00fe020c19e826305e54d3e13183848e8316d43a0534d80fe020410b81be9e53123c265493fa1b645b21f6c3ed11c922de2dd929087db24fc1f6887d263a21341ed88b702fe16ec3a093471e524d2e15789e49e53020c0408f28a693021403f802f003a46dc28c48b787b622da9a3c0cd01960214041870d0e524ce245bc9a3010a020445b5345849e0b729a0c7250c521c2a49fc93f07d94cb618f82dc87db0fb44f74ea185b63a8249fc93f1325413604280810bb124fe49f83db01960324216930c9e9b1ca439f493f87b603340648081127e17e47988f39134605fc4264f31934617844dc4f1f87b61cfa49fc3db127e1cfa759c5430c1924fe06680c9010a020438785ff0bb922de2ed870f20990fb6465932d260e0f6c99b884d06b201fc04088b702fe0fb473d8ef305ae0b641f58f311e3e0e2c14a8f22916f22dc49f9313132a08941ed93070b5e05e24d5c225089124fe99688b707b64cdc9a0893f12ee0abc1ac807f01060fb44d58ea1034e08947a649ab8e4249044be493fa65a22dc1ed933726824d144d58eb30d5a24fa759c95b13561aac4d3807f005e007427f808d1d654d161ed80cb019210b49a1c22508854d064188721248220e299fc4730c913ace25184731d654cce2398570916f01fc0409333116e213299ec4db20714cde03f80812667085c0e148b7a6664cdc4599313117205fc89a88b6a66f4ccc99b90470b42254299dc5a112f14cde98993372626268c89a8992a6731a9c35486e4a66f05fc4d15335811a0c7c16f53338b46411c2d187390e3e22da996c85107b64c1c996533182760712996c7210e72166c9968869265f08940bc532d8b422182995c11926354ca62d5857ca64f1c8439b532586a20dd298ec07f01024c72991c11903894c86294931f8d9e1ff43ba44d789a6135c8724ee18c4a192a76bc0831dae4c7c0d381a91dc14c7e76b807f010639540d28e84a63b087c0e1531b8b464962989c08501024c4a98cc11906e94c5e31282af262b136c34c53138aba176a789c5df0b913b5e03f8083010239e478981ab1dad4c064658403120d485e20188ac9e2f149490b4e8986b24c4a73ec07f01023a2473e4ee38e420e42744d3011dc606a47444e7d9cfa3c5a989c17f07d544de01d916d226e204a988c5a30ae54c3e4a985a313294c3610b8442a61701fc04093098432070a983c02b0192056a982c5a3208d4c0e2d18ed98aaa15ca73eced9035639f2980c1a5034e396a97fd11f25fb43740a852fb80a6028a97cc2af07d14bde12082430e314bd608187d8a5e701f42938808a5e30c140ee9106a5df08b412952ed827a0e12975c0f505ce028a974c1e907e60662973c0f725cb) (q (ReplayFast.packedGroup 6 0x204a2e8c35f07ed172e0f585d0894b04e49b5444586264172209c6b50d521acc0598413018e02940518929004613ea209c6b50d521acc05984f909ee24a401180a68167219c4cd80a2815302a435485cb0d56270445186af10e6093c05940b580a209d2059c07700f60b8443940a98b96228c42d84ff0c3202a443786b9108102a6252807700fa19dc03d8ea711461ad435880a901b20b2c11c8e971396093c43d40a9894a19dc0548077094a01ec03e86771d4e1ad484a8914815301dc03e80a91d961ad403d8ea7114602cc74b823905960c5c18586fc816701a403b807b00fa3a9c35a90951d3a01e474080b101663b3c76686fd0cb60c2c3b69393059a079c0f487ad07c639c476187c90716104a054c07700f601f475386b5212a3a7403e80770152376a059c6b10d6a01e403b807d1d0201ec75380750df6417c18b83f301b6077c22240a9815202d4059807d00ee46e43a446779146172c30c885b09fe23ec33b886e923f13e427b855d08b6160242bc4f909ee00d4233925f059d19de49988a3094a172c33b807700f63ab442d84ff1d52215c011891f09ed215e252807700f63aa445185cb0cee23ec756885b09fe215c48fc5311d4a374c0548003134a45b242bc07700f61ac445184f7006a116c23082751d2a132448f824f10ad26960548011016a01dc03d87570ec21f543f984a92282164c2c38e851cda0594755499b8042008c4b1c2cb01b213da499c8a30b9623ec84a861910b613fc4b180d9062e13dc230893292c7425442d84ff059600d427b85350a6224ce03e807b0cf6243c4ec48638cc21d22252c8a30b9619dc30c885b09fe1294431886f126603cc30d80f50c32218c03e807b0d62258c7e68fcb1e9e182491789a492c7031484a82cb04720a824aec7050b9924ce30c886310b613fc05281a30152000c058807900fa01dc03d89331f9a3cb471281b91e9e45b43ae879f04021824285493389fe028c010909505960c2c27f80a300a20a8247ac1950bb1129645185cb0cee186442d84ff11ea031c27c84f7006a008c22d846708c2175c4318867014e06ec2c0886f1146216c27f80a70d6209d425248f58c32216c27f88fb25f6029405180210046014447a84f701b214c416584a510dd24a60ca885d8bae1c5c1fe44a590b601e403d86b1094a217478e8f791eee06e430d8f470c122694239895890bb132448f824f10b923ee431861980ee01ec30c48f58046013c93984fa90cf031406382cb006a13da33bc5cb114601dc03d86770c33277430c86b124f626f233bc8a30b9601dc03d88f511f619dc494824705c2219a494c07900fa01ec79681eb00ee3a9c358885b10c613fc03a8f75125203d41778fcf25f6006c7e38647123e132419c853701b524a603d807d247a1bf233bc8a30b9623d443190950cee245606282cb04720d2415046779146172c431909511f623d4358800f016601f403b89151d3a19dc75782a1047209d41658ecd00b20c5c6ed8ec91d9e484c32d90da8cef01e403b807d1d0207ac84a8e9d0df60c2c7668ecf0596196c014824313b21db429b867690a714ec18b80da888b01f403b8ec31d5e3a3422284311266214a48ad09510b613fc051802100a20b2c18582a091f7228c2e5885b10c613fc0548011000602d403c807d00f614cc27b84f9006a008c23484610ba623ec7958dfd22da1d5c3ea84ab121f18a434c48fb80f201dc84a82cf0596031418a831701460fe47418e7f1cee1c44330867d13b123d642d886309fe21be43986bd00fa01dc03d82e10a1a1a64123846d0c42194a435c5371e1d219e43188730d6248bc43548638d721ad4420d22f13811a5e09d85808c33277435a886e8b97228c30c88630d2e01e42e5885b00ee48c443389290c3e07cc10f81b110812176239885c90c7228c42d86190b961aac03b807d0a1a1a5c918886710c6089430f895d0b72243a431c07d00ee216c286846d0d2e48c443386af00f201ec48a861f0b0615f40f290c70aba4fc4740869f1cf1172e34b85df10b601e403e807710c61abc4d492310a1a172c433846d08e6266c494928112c5218e47a86970bbe216c03c807d00ee49c4a0d92310a1a172c433846d08e6218c42e8915250123d634b88f48c33228c30c8697283e23d647d86af0d5623d2a0fc69710b648c4433861712521abc355869710b601f403b92310a1a219c30b891512ba49c442e48f580ee01ec429927b11e924a634b892892bb11cca0f4933849e23d230cc8a30d2e216c30c923110cd18664518933044a1862499c697122a24cc4ae941f0d5624a62dc8928a83f16e448f541b935221ac355886e92bb216c03e807708e61432499c07700f6258c35786ab10ba49ec4ae49158b361a5c2d585ad12521aac48f941b1266245438f8734a8371a1449949a98d721abc4de486780ee01ec4d486af0d56219c93d89a4a4fb16ac30b494b843e186a4a2c19527f11a5e42d8697245e21ec35c89ca8d2f01f403d869700fa01dc03d941b05bd216e42d86b71295216e4e5927d10b61abc35d894490b7216c356941ea8430d941da541fa45e21baa0ec1f3063e11224a2d22f1289506e377850aa8330f8439f54178e523c7a3b8c77100060044905520da41a09faa0ac7150cf1504e0748748a8231c5c1dc540fa1ba45b2a06c35f07f1502e8ea817aa34b) (ReplayFast.packedGroup 6 0x190e321870aa4f349e41b951e197062bfc6e191e11b3d490e6c58daf1b86367c68685550b464cca487c90f0552487c0be91e307f548ee0be82a907f9202e14694748bc7168c2aa90d324420c0ca3285730b8e487c08e85e30bca1b3c0c2878f101547862d18d35849e410a629c4f901b213ec01a82cb01ae02142688c53243e05f48f1834a99af36d4582947d1a21314e6768d8528fa2b9a5bcd4b115192b6e2cf8d609513361467f855520c229a62f08d6894c706a42864a478242291c99293cd17ea3614a1a9476948f2b9c9818aee947f093c7704a3ba07235ea487d221121e36aa503c5a316ed266e38887150ce5104e0cd91e107f5022e04586b30d621ad4a5a84131336335c5238ad1011a34d412782e105c60aa418f885d02fa06c40f9861b1a56488c91d8c5293371ad435994b50116266c52549fb8b26399a4cdc41301161acc35884d11a72266c1278cdd011a4f624cdc6b515ad104e5ab808b8d661ac435a84d1296a022c2098a63140e27ec5348a3a88271acc35886b508262a2409093cd02422b6a209ccf916f22bc40468121036a35940f992990c36364a045c4d128c228fca3e86b10d6a1acca5a8a67147e022ca3086b50d6652d420980a9011a0484a2d84d1248605f428581b50bae21740e580ef08ce0aa484a899b09ee243c16f82e10296146c9e18e52947f1ad435994b528f21acc51f54798116518435986b128f11c263848376a8f30484a3c54618d6a1acca5a89ff296652dca30808a878f0d9495084150e560f1c84a83b4a96f1acc35a8ac8a9671ac435a8af494ff0d1c37e49f18b7a4a42045d4b30d6a1acca5a86b509a20f8c35886b313e22a1c0458a7ea96b258c49454b389a21acc35894b1968e51f45be54ab887252ac17154af86e61c1c1a786990d260aa435f83f70dfa52b620090bea95706ac1bc54a9868e1102a53c5a1169152960fd8438a947168c51654a18e5a0ee2a4fc59d194132562cf8c94a93b18c4a31c72d28c550a61a486fc812f025ca14549b849e431aa4cc37906ea1c2438185750c8e1cdaa4bc1f3087145d61a49174a9231cb4a485495878a5082a49c72b29230f2c39f548f849e0dca88ec725223952362b68374a91716dc39e54898b3e2f52a43c051014d5216046824f27b3434c17186bf23170c7c37e4a69849e11cc9ec8a710c9a1c14311857114d2166c8c553d98c9a1c149ec8570a907093c3d254818ade4b52a3fc7111e3d51f623992210a1a0b64a024adb958a2bc423985750aa62b6aa3dc67b052a1bf2a3cd3cd19fd0eee5be8b470117488423990d306061434a02808d011608bc1dd92b492c7258c4cd80b3212a021442b81950386036406b84ef20fa175c0e2834b04821c3c0ae8169042e0ee4215547786ca10541fc54758e5a5082a39c24f280951c608c85510ae551be1278b41811a0b824b1c0310066258a544ca8916f22d04239946d811a1432a35c051014151a61a88ee8a8cf1c7439c54658d024dcaa31c28d0cf15186239945f82423cb2a2ec17d24853ba612383729dbf3b7c77481a71cd5516e2b281970bad516626892209e5b3cb42ba4a4fa4a2293aa2bc12124b151562a99332a8a7118429884f6a8a304dc0e251e183364782a27c3510ab21c2a526c59f149951361b2842107ed49a6268926916ed2c368238b0ca8971ca433e54498e6a511e38f872117bd51163428b32a887035c215517f810a15f42bf845b22fd4b6e96d8d8aa88316d42bf543f8b42411aa1ec5b321854b9e6c584d125cd50ee08c9088a85f50bc5c0543980620682a1bc59f0b46356aa1ac17d243d50ce3848372a8632c449828b6ea85f48845bd542d8416036aa15c28d0cf550a610a81c2a84f154c6aa542582fe48d2a11c1212111507e29a8317283d25764ae8698a83f0b4401a84fca837167c64d540b8b4632ba9fac59f1ab94fc63419372a7bb168c65853db83ce04340cd53d98b3e294a9c7c6850e754e0e8f68736a6d718c496252f183f606d2977c6230cfe1922973cd9f25b740e46ba52cb8aaa4fba962c7290ce532162d08c84a4e340e468e526996da40e45b2523d824206d2918c0f122ad45562a99154a45f154c9305215a81605e2909c71f217947be38f8b64a38b16dc30b51bb82424c6a8dcc59f24a145a69108db4a2ab04849304bd9a5324c945ec5143a08e28528a0c121264944f66da8d99260a2fd289cc1210ae543ce53a81211a91439e0ef80daa1b704841ba50c782420de282fca3520bb1a145194fcf8e0a1a627e6c3db05493f2e0fd81ae9f8f08fc18982d09ef3041c0a54f778b46167464f4f75880644627a7c1df04513d1e2b98f2d8e120dd2795c3170dc53c763908b169d9f411c58b4ecd8b462e22765c5a316693b262a993409d8703ac9c74ead83de056a755c1d521cd3a9607591c48ee707543b94e9d81d64fea74ac68112f501b6075806c9d1b01849784e8581ce0802741c0eb259539fe0ed92148cd714e433545998e3e166273bc04527b139c603093dc9cdb075c9c14ddb807e4bba4eec68125b5270607291ba937b0c3c97349a9820644f24d2c0e523dd24ce0779140922b03b48a148fb8a4a44e243dc06321e521ce28e93f48bfb07ac2fe486f83d64fa242dc04327b51d061ef8740908307b48b448138cfe4a523e4c31b25891eb60f891548cef0f3c934461981be)))) (q (q (ReplayFast.packedGroup 6 0x19d4a55c5390971521606a81f106952a2e1548a8aa2ff1cac1b283f7212a45fa678c5b519e151e620093c383e610da991c32729554b9e1bb82e1010e4c8a96dc11925a707cc0e04bd98ade1cea045cd9f01164f0c233925f25b524a66d784731a19022e6cf808b1a8e4b9c0ca892909d2175c38b83f924860c54014809726ce4b4c0e0842102322f629e1d4b509f54efe19394a4a5af091c3294d098a8602342854cf9864e1bda65cc24715f718c43294a5d92521adc4b1451194120702045c08b15f6297428886bc95f72974562c48f19952976973855d14ba15f42da8dc2950f0b6c1bc4a5d81164b9c4a2855d0bae05f42688a5d1b3e2a1c2368cb915f6203c67c92d715892bee6848afb278629ba65cc46d091232e46d793bf15fd297604592e7128a15742eb817d09a251e452e948508da123c664880f1a195216973855d150d51e62ae8495150d51d62f08d74997333243428cb8a8c31c845ff52db89a24b6aa2dc5a11ae950f62cd8cf0a86b096c82252d7849e4b5aa17c59b0e754ad638f8736a49f06dc0cd4497809e027a045c08b249e125a5f3d48317cd125e24b8c9b25cd33c609d858299af16d49484c9b8116125c359894514e615742eb817d0d6a15742688d0d27862bfa52eccf114ba4f0c5754a4f8b42326a24bca4f0116125c35984f909f6008c233845b0afa16c401a85350d621ad413a80d908d2422c962890f0526335c27c80d909f600d4165846701ae10ac1fb834f256a2cdc3128a8515814ad66c28d691b564ad45fa4a4f8116125c35994530d6250bc2da8a4ea85f16c4266517f879a508224bd17f17121ad424b86b3011650bc27d846708b61a5a542c24f150950be359917f0d6213446da8d11160a521453c523ba47648829ecc72d0c761c629ddc04f01ea027a95ac559268149a684a83f6967b1c4c3878b3ca4870ff41fc8315059545fe8bf84970116493c93451eda08e2fd28bfc4970d66022c27d845b08ce2a1a679c71f1ab12dee38e871f1add2cf6147867c963f166c39a4a8b88020fea543c57d0b02166c4fec11913f92a161bb93bb0c9929f6236936e892f125c0458a7d0d6225145428a6694fb125c045855d0bae1acc35886b502fa134453e8a8589a2434c35f8a7e94fb33fc9e18af4949f15742be927708b6015c24f4a0982324c924fed1ed0e71125e35884968ed3312c0468aae8eab1c7468344978116251435a855d0bae125c5048a4f13fa50f451a8c7309a215742eb924f09fe05f41f1876915da093c2ae87548ed3434c910830324463f2c08c811f0afe16042cd846d27a64b54072824f256a1da404949fd949e022c4a286b50aba175c24b8a0914fa27f412792d508da15f42d98a3494fb022c2ae86b5092e134453e8c49155a0234286846d0afa16cc6224a7d8116157492786b5092e134453e8aed19e60234286846d0afa16cc6594a7d8aba175c0be9242949f125c6da4a0982fa1344545924f14122dec5918b75285e07ec0d781b102320b642c08a2f88da4b52415c08d24451eee1e4880a8eab4b549dd8378892f1ad404587bb149e29f404589450aba175ca1e84d1105628bc54292211d2a166c154857d08da125c96a917f048e1d541b582870c76091253ec55d287a311c2ae85d702fa134453e8a870b3615f493b846d02324b547e581af049e07cc30e8ab6950f410c1278ac094fb493c2ae85d702fa2a1c08c857f0b3629f2543c1b31f960de41ba8ae90e0e0b6434c4a7d8e722bd46cc86ff03f6488c34c82d70871293e04589450d6a1eec9278a7d149e2a142cd8b3c950b410c12789fe949f29645274a7d8d6a1eec045855d249e29f4a298b1f0b66311a53ec08b09a229f486986bf150a2cf42cd8a86967b514c2ae8b1f8afa49dc22d8057099a127a543d043049e2bba542c1fb231610e253ec55d0bae05f42688a7d19de4f0c5744a7d8aba175c0be81fb24463f2c21c81190afe166c82182db15e91eee045894514161ad4045855d0bae0f8c3dd8b2514fa493c5bb4a7d8aba175c0be8fcb023216042448b368f7705f437484d1249e2a1453e92231f962a1c08c90d3244215fc2c0891f0606166c236851b28ca4b5436787bb256929f658f93c314f92a165428b3d2787023428681b3277711b408c8580950f2cfc0468a86905750f441552439f9604642bf913d8b663342694c5b30afd346e99290470232345e2cd857e8777168468b408b8776022c6a34cd787ba0d1c14f4c539a7228fc56b490f86ca1cac38c408b8d66243c04584f90a6a29fa487c6b1121d291e66b8d28921f0eec62c83bb121e314c2688a4699af168468a4c53877634e2544c5591a35291ea5786b5049e2b5a487c3bb16ad104e2aa85531aad0eee04586b50d6613e429a84fb01b200d416583bb0c3600cc06b80850826252c0cd834b087e1bf2209c0330432104a1ddc08b0d6613ec358845b21160eec6c58daf1a1a332c2aa8473098a166c2b843bb81160eec35986b50d6213ec23484f90a6a422c96280d701b213445448a4714fe243a5bccbc12776341a544ca891b310eee04586b30d62490c04586b50d621acc37483ba8bc718949f78a98877713445bc84f901b2035c27d8033006a0b2c1dd83e318a64a8489e8a472786178c66b53c395de51f467a4a4795ce51f467643bb87c6068c20983bb148e335a981c47318fd) (ReplayFast.packedGroup 6 0x42c666e8d271a82352c764c4db26c1347e68980c303c64d92689c3fd25060fe25c2c3270de9124e2498652846702cc2858233078e34c46cf8bed06a23c7c3948d611d923672119c2330166142c35b8c6715de1ac46d1832716b62fb41b28ac507f2297420093c30a212d6e1a8885d08712b161b2872b248600d45624b598d823672119c19502fa142c35b8d9f046633d4a798d808467347c66a90570ab2344a059c50b0d6e0614358836d04662d145aa8b75170a150c76680b293732c24a1f8b48846708cc2858185032a0db452e85df16ae26e45ab8a3b8b46183a288cc9b26ca031c2ff42338a1608cc1b6c6b70a160614358836d1b4a35346e28d110a8628ec059436d830a2d6452e85df0d6e1ac41b6819528ee142c28885a30c1e26e60f9932b0381144666e89b90a8618445e881f30a2126e68248b5a86db06140ca86b716b251dca678bed136e26e41a8950906e60dac1b68247196a4d7c3294b5996b25234858485da5b60dd2059c1950c2618340f985df0386217405985d8a91b1adc0c286b1291a2972a5ec42b069552362858d4d0bbe3714688854314761832858cb591b493ba629984f696b7411c5e64b59830a0654a6786b70a1629743588b5b1dd210045ac8ad718b24b3c6a54ee9832a326c1fd808321620d2a5adc1950d6226e46338aef1b460c9c219840108720d2c0f980c526c92d662d194bd24b22d2e08c94f7038a014c7744a5d832a29742ec4185830a2d6c5b5850b169646e45ac4b5b8a1606145ad8b550d6e2d145ba85551702537c8305271a08e2c525adc1850a162d6c5ab85a324e20d9476752718a161adc0c294fb16ad2d6e2858233969a46e45ad41858d6e06141195257a91a4d02119c2331b1d353e1438678947716746bd49b5aa0a4b62119cdc31b4a28ec6884185830a08cc4da85a324ae168c2b8846d0e721c0c38e8d870c623ba25dbc239298526d62858d268467142c68f91b91a9d061635b9271030a168c1199047136a2ffc26d903917bd26d62d19047178108ce2d1823313530d942aa8573023253f40be913520ae35d2119c3650b4615542b9811929fa05f489a8ce6830b367ca858bb70aaa415c03c81a307c654342cf89a9136a2fb41a8872107260dcc1ba823300920612a86d04717d92ede5db8cdf208d542e1b28d9f0aaa33d426d905702fa0ff415486990e0e5426921802106ea541e08c94f699bf167c66f55058c0e10e2a80c3db02f549c6a8295010a16351c26d9270aa0b142c66e55038b42334aa80c50b1a610616830870b20ae075c31680ff030950cea1990569f9f411c583475189b61424286860505b23f3c2e34185830a1e4c3a854ffa08e2f42a7dc55529f615cc0be811929fb490c01094f6a9f7487c5a384db170553e6a6790912486008401a849d0ca553de0e081c501e6028aa7ad21f1a22136c6e154f38aaa415aa78c021006a12724aec4db12b953be39c87010ae153b6390871d179153561a88721071d533e38a863524854e9e38c93a7298d3b2e38e8b7e965b2cb47658b289eef19849cc4c9b81925212642d4dd19350096040802529a5249e4938f77190a3242562c0310ace2b1264ad4c707ed251601482450586036a493cc87192a32ca48dd4d5299d245e040802d2485242692890471169225e390871d17f1142e44b89450932123c24384950a160d7c0a394c507060984a678909124e246c48b84db2072244a4a2c55d128a06542ed853328e953ae2a18b268a17225c285848f166d53a609d90a925f60712a73cb350b422caaa72cb6b0b422d62a71c6290d821a52a70c7210e69537e2f08b62a9bb14cc2ff54db8cf219cc14586e2912f33c444b54d996da17845b248978276225aa6bc4b30cf5535606882caa86b490c0e081c50042086c05153f183c6070244bc6b10d6e160438994b90ac2157c2c1859b298a142c32994d51712157c389870f112e4e74a57823704da411244bd3f104da225a9f8d3f11661225e44b9434a9ab09cc84f906302de030405181c6a9a70fe41fd8083298d5346040808307f5533ea638037299b064492154cb818e4beaa64c4db101d531e1b5836d006d5316040807f0389530e18582caa98309b432950d9824e436410054bd8e061ce2285c50b296315749898945032a176c29994850bfd51d624a845b09ed2b161b586350e31142ea58850b091e32ac562848f092a11b435894750bc215648308c82a8eb530424a8ce68a17142c35b947519e2363aa3ad43d0d6251d4a5e90ab19ce136c6bd8d7926c2505c6b754bda156339c26d8d7b18c22b846bc83270a864d8437b8d6f0d7e18c439486530cea0a5c39f50ab8bc244d4307817d215551d66e08d0d0a8651d251dc4db1475142ea5e850b0d62123c655848f092a11b464194c189b6203c66754bf8b4232824fec17d0e721c042e6450ba97a1ac435b943d0a1633cc39c450ba87a494467384db1af2150c309850b03e6021c4fe81c6a97b2b146c586b71a1a1ac46e085432972293ca3ad4750c1952ee09d81c68b6316c494854b9827616cc2c154b79fe23f8c2828eba9ad751dc950817d212a44d4a10872d1ad552d6396828d0c6219d2a59c59b0b0552c6a58848f196952c66cf8d811ac215643588da30d6e33d426d85cd26c205f46ce86310ca6091c848834f06e5525620a94949dd33ba432954af8cf2)) (q (ReplayFast.packedGroup 6 0xf7a5f0d4171b0d0f7e1e383e3085e068c1ef8d8b1aea351c89a85e123b90f7e21781a30c4a2f8445183df042e112418f916125b205f48ee8ae1049e4e9a8eec59d2532183c3069189039603bc8ee51619a3a4d845e850b786a245825f0c625114617844f88ca0914735645f093a11a4d227e127881288ef022c1e390b316ca2c5c1ad8b6d226a085c85b847182fa07021adcb650e4e2e0c31288a3113e17040ca94510aa21c5c2ae83fd24862d5c154822b0b3a15c4910870b08e611c423b835b281a1d3429487e509c1430604594510e1e3c7a686c7410e1e42a2678c59d28a910de10b80c726c9022e04580b3086e33c46c28cff1b5e4cf46b44cf1886e022c859943f19e24b4c6868b83049e1e94a498bfe9a1b136ca3e90391a3a2d9412787a517be1cac8608ca099e32d1c6738d0d1592093c89a87a525aa05f45e0846d06ca1cac6788b5aa87f42cc21b808b1b162b9c5b68ced049e1e94a028be11a4e1cac8608caaa787136ca3e52e78232091c1c152d395fe4cf457052458a86184a592c3d70e852a2e268832705c6021c96a846d0a311d8e1f08742886f1d8c059808b086e05f46b491351b092726236864c8ec710dc0be808b0ec62176570913515cd1d8e859876316da44d45b24763849e1e943b1913517be1cac1e687430b7a32823b1cbe10e560f343a184dd8b7a32aa21bc85d011602cc85986b309fe31ac5be8db31b5e2bd44e48d691b0a0c9c2f085590b92171c26e876317ea0d94395917f16b6100409d92d3086d1d8e193872727de1e9496784390d22093420487632489217685986b301162a2c42e840122fe0fe41fd834f05522c9412792e6a15304eca204b2595462b8457385590e4e4fbc3128afe90bb1acc42e83650e560f348bf83fd21222d6c20f909521520d3414e485d964a4f0c1a8885d08694f0e6008aa3064e093c21b81f3274f0b8c04381c2964b2e646318c61278631ba545cb87164a2a345b28327216e07140e0808703e649145458436a16f046409d929916ad022e04584c7832a5144387871724860ff4010909529ee258c64d85ff1a26031c1e680a3077205740e1408b832a50fc387871707fa42540458c9b1a260f3485b83b902ca05840e0408b832a50fc38b92430aba42cc04b83f907fa0aa40148551098e02cc2ec84e926ce070408c808b28fe4e9c69c859d192d51fe0ca9459a8b217629d3c5731a71022e0458b82898f4e9c0ca80b328a21c5c2ae856324860ff401085bd0946258c64d85ff0a6e131a4b1c19512c61762a28c19524be176c64d94dca16f1c5c38790b728314e9e2de9371274d026e09b809b03894e9e0ca94190e2e1c4438a85db24be0214275851528a24e9aa0cc195122e344c1059485283150fe0ca85db24be13a464d85fea833176428a81c2a81b189434a415f82be058c0e0519b891252e2634c06923352bc6578832718d14f0e312936186a215648b04b5ba4860ff40188b5aa5b747ec2604b5b806a159c97b4a5d88e637e21b6c47326dd05d61af83d306d902ce35b92db02ea065452e8c9b01662d6c6898717265753742ed40b394ba02cc0ca8c9b0bfe033406c80c70a660d2c9b285db087a1c3c39f52db82ea06541af921a90cf065420c843d26ca031c43385ff11e94a0e20085d0a437424409c83829d9309ac0c2c3d520fd05d60ba87310a1606125a5c3bf06fd142e1af823387aa4a320bac2331b862d2c0ba8b82846708cc6c7817516962db2119c2331b4a05d45a58b768467142c119818506be43125bcc3d1251908ce28589f10465142e35b850b16f206146398b051a9a53d40be940d0d6210049678dc496f305d42858b7916962d5a5bcc1750aaa2d2c5a394d920c12d2e1af83d7247d26a6236891b84d6194a119c6b704650db6848837c8467142c649850b046606141af94f902fa32ac1b68c828a230d7c48b80371236034421585d086db53cc665423382ea42cc59b41758a160dbc1b685110d6e05d40ca947f13e253e20bac36f06da14440ba89f1199505d65bc850b06de0db42888233169605d478f83dd0e22424492183fd047e0a8a0bac6b702fa05d44d48d2682eb4ecc955817d29e6356494c81190b7a0f7c10b81749697142c35b8b4b0d623b22858c3dd24b93b260be850b06de0db428886b716f23b24a0b90b09d9353cc6554b798a160dbc1b685110d6e343435b941727663374676855516f137062a18c8e9697533ca7c834f16960dd2683d4f70caf014c0e245118166195c0ca8a5d19361adc5ad8d130e22144439f816f0e792d6e0ca80b314ba1adc1b2872b2486008428894f702d21cfa32bc0b30cae2b16394941893c71e945ef46578d62195c11980b30a161adc56290b113c615546e08dbb1a0e2be46368bf929e60c9c0be8b5a9b833b241a88dc09d934d046e0cc011d922f02562c50b158a05f44d489e399da36346c38ae718c6150c3608cf8935344d467394f31a391a26388873e8caf08cc05987310a16190435886570caa26a435b8d4718de2bfc4f18dc11a1a362c5ff83270a861be437b8b5b087210cc344817d03fa07dc20488012436487a4dac57325b6183a4d4d4910165195e358850b13521adc6a38c6f15fe37046868db71b162ffc19385430e4a155437c86f70cae4fba4d4c6b10a161adc562817d1a8e31bc57f8dc11a1a362c19389b51351) (q (ReplayFast.packedGroup 6 0x25c0598437a42635a20fbc1471695022e0598097011636d204bc75103ee0d7c04b8b7115d60d945f3409783ee1c5c04b924914f6251204bca851502025c3a881f706ca26d421b8acf15322b8c39085550bc510de2638436950b025c312875103ee0d941af834f161e2d3439089b5222e2d9a540c09714f71d440fb83652a191d460fb8717150249240fb875114f62a141b2834f153b0dcc1278a9c950b29ec3a8808b15fa2a040fb871723c129ee3a881f706be022c53d8b8095031d440fb836506be025c54085a316a22f2ca418ad0950307dc1b280970ea2486a53dc365162526e623685088ea31d444dc89450c4a07dc1b2834f0e2e2a148ee85a115c11d460fb835f06ca25143a88a810b4229ea3a8c9b9136a25140fb836506be022c93487511d9d26e64dc894503ee0d941a7948f25b247724dcc94503ee0d941af808b2642487c4dc4ab58b36411a4dad16903ed251604589450c4a07dc1b289b515422b7c3939169289e2b924dac945012e18940fb834f0e2e2a124a2c1f706be26d20fbc1f71b3e42ac55a94b103ee25146b0871f24c61acc6d152d38c724fda855c08b03ee369255ac1f71b3e07dc55a90ab012d353e31d8d4ea15734c48608aee96bf4f6401b45118abe144255ac1f704662dda42ec4850b0107de0fb885d28b642aa0fbc85d215616842cd8b5f25a607dc9988ab5297204ec8cd94e90afe2b0c0be855120ad4cc62cd824f06f24b5408c8d6a953b411c54e50ab96be217469a925115c12d7e42e8233215616845408b5f10ba42ac969823301164cc43a8c6250b42539ca1e919b08da2cec3a8864ca6632174855823301164c82855d2d3046607dc8558b6494f7411c53d532d878652a2990c5a11d9a2d2296cc5a10b462b2a969c1f7296221749098d58a4d3539458651e1849e45861bc837302321c1c4e4858098a72e248b08b0490bb022c42e82331712025c629817d011644d46bd4d6b88da160a629c3fd160a0aa493d8087266126d60458b8890bb025c04594b11b1d144612c8269077e14421e3c25904d200da14fc72d051a18e4259867883ef025c0fb83c70b46314c14f89b5082a21746c59465078a35aa42ec9b528ee05f442e89b528ee05f48f08a3f16da1554a6c85c8a3c34a8484a86810d0a52543968217231636ea4dad1e10b4647744da8a3f29c22c5a4dad1dd0d0a49a41279483280a26d2934cb6d170e297491dc6b3168d0a7e62983c703ee0654a3b83f907fa424414f91e195fe0d6e5ff948317050a7e0ca9477012e168c14f91dd147e0d6c58b51dda08e2a8a14fc19528ee025c342829f170e219e600948316050a7e84a86b3068e219c14f4c5396f207da1e3c1f7012e02cc56b8d4716f22d5c62994830d022f441e38d4087bf091c68141f7812e022c0fb83df0b4647748f0923b1b0229745a386b3271e2e1a91dcae721822db290fcecf208e430455151dd87be12942d191dd2437411c5ff51dd8b461cec3428c85208e26d65e086b3180125d6215831d063219ea1efcad707be2d5c127904312e3168468e43df9a4e486c0be91351a3907de04b8195212207dc2d183df12e22bfc8ee8d35170525c604b81f70b4606541fe82a9244213442ed88f50aa2177c4da43df832a0fe448b8d13290a078c92f9471038107de0ca83fd05520fe4200909118b225d456b89711a8e0f7c5e891dd16ae093c8198a3f244210d4219868103fa07dc190932128190f7e6a3819507fa0aa448b838707be344a04bc08b016636d4045809716090f1e20a83c50e5a0f1a8c5c3db24b9025e04b850b01162e2412782170f4a300c9508415078a0aa49968446812f022c582808b0a16025c1b28b8922c3520c60140978116370c04591610a16025c8c54b6ba80a093c5b5518b971231cc6c7824f278634448c5817d243e2a2c3598dc4a317093c1fe90910552425416e831f0541025e0459169012e2c128b4c71728a1025e0458dc3032a0ff4921802905520fe448b808b22c2142c0598195171231cc1279169280a134468888f520660b7404b9075231637128eec3bf20fd45860458d4ca183093c9e694812085426689585489b03168c8218df90c8e1cea54bd047152d2c3669a8b0c9a1b1bfc3254c8588e65014973857698f706ec28c4bc59dc21bd416a940c9627411c58944c7849e4b542b783788137026c2ed4477a8aa33aa0bac47318f5022e0ba808b016636620bac08b02ea367a1e3c36524d250820bac08b02ea0f1c263417582ea022c23b8bc506ca25166c08d6119ea156426d8944978b022c263d0b3098d11de04590b302ea11da59ec031299911de26383650d66319c6c08aef1ac211dc2ac8945a4761732263caef17da520c5bb447796ee368c1278a8a886f520c5e2409b832a13ac04d94c682eb065404580b308ee05d421b94510d7a1c4c38b9099122e0fe41fe92430832105c15490950052036c27488f50a7614dca258c8488ef06540459451098e1c4c38b86b3122e0fe41fe924321220aa484a8315012e11dca5e894509d223d429d8537167a3216a068b5996b2368a23bc19528a21c5c1fe82a9122e0f7ea429458811702cc04583c707be42cc86083e3034610bc6b48d851b5e2df45fa85590bc20d449a08dab226a1ca48ee87411a7110de0ca94510e2e0fe420c8c850d6623d421b85fe87bf11dc04590c11a1a) (ReplayFast.packedGroup 6 0x2baa57fcff70c123d82575d36307060d8401b4abb92e616744c74a97a08a00dc099857e8417071c0e2820b03412a4609c8384951b1c5c1da4a83988a30f42d18c3e8ee3018c3b84a7d8e5e1c6251fc10902161c624dad3d70afd142e10a942c88ef08c43b944178aca175a0fbcb7b0e6d034620b91da81670144051409b812e166c57586b3012e166c04580b3152e332c04b859b013602cc0458a970a16034423b8a3f199d03461b281f68167025c04580d10166370c5898a5c81a3025c04d84a50b36034428589b515ae167c57049b5936a167c2638b64936b022c10c859b14fa323c90289b50c0214dc2664a7d8d0a245e95a8d1c8a1702cc28540d186ca0342285cb3d19a103460ca83fd24862c3c16189168167025c2cd937101371acc04b859b0116034404d8a9701662aec23bca830b36142a059c0970b36034404d847701162a5c0598cca8a1704ec1adca7d0b0502ce045859b152e2cdc1278a911dc1026e06880970a1602cc04d8aff0c4a2b5c5468aa315ce1c84965409b8b36026a059c50b01a2025c1ad8b3d01662d2451fc685147e2cda5a4c4c7166502ce05986851a952cf60458b13843245ea52ed41b19190346285838918a5026e0ca8b0f1a261c5c52e8085297a034404d4b0f8116326c106861c952f4a1454b4389811608641c44b0da4661742575d09d01152b9639c8acb8e42300254ed2ab03812a5e24490c30b06157c30f8617037a41dc28c4a918d0a2a0ca418baa95071a1455e4a5d832a176a04bc08b012e086430f808a93fb176c30048a38432187a04bc08b0b5e025a288c459097911de1af8147070642440c6837f167a14442bf409788ee025c045821f2315025e23b88a311ea025a494c555284d228e045821f12c5215e1e7925c88ef025c42b835f06ca11dc1a78a9d162511de451885706ca0d7c04b89290d6611dc4fe9043049e2a5c6fc904708e62a424fecfcf08e627f46fc8a8293fb4f0c58644778d6611da494c85706ca0d7c04b89291a6a411c9c78a9e92534e3c93848a390ae0d941af809715d6411c69a8b0890af2b9404b88571a8e2b2c35988a31252362a42bcae513fa215c5878ae714ba1acc5644b0f812e2b944fe8b0f16922974860923a9693025c57289fd10ae2c3c69a8b6c961f1acc6428b038e721c7c67349fd95ca025c4fe8ad7012e34d45ab4857832a1acc42b49fd8d66228c69386b30c4a337426d8699055227f41fe48a3832a42441fc88a306f92bae8238a9295cb025c1198acd271e025a568cd0d0e692b365c38d3516052b2e5c18d3515fd2b0e1e3837c95331c7c6bc490f81ce45b247ac7390e761c7c390868517b5090e2398c80812f025c12188f481371c5c0ca809a91eb0d941af8c5288ef0d9438b808b032a497c2ed85f5010a52f4062821926c9090e04587110b761cf2059ca3f16ad025e04b824308ee243c47a80b3151735cca2a8d0a8167022c10f862516f202cc52e8b6b15c902ce6758ce5168a02cc85b8bbf12c710549bb48f58116025c1218477043e065447a490f812e090c23b8d4519b6243c0be81951a4a02cc82b490f8116087c47ad24307fa50d40e1802125d6452422444779a9a23d423b8a5d1a2123d60ca885787fa215c689808b032a490c01094f707fa425401a8963043217cc30f84f702c205b42ed870f0771215e04580d70bea215c47a48a3877e347a121c08b0d7a090c10f90b08487090c0ca88a3121e351c494c9291bf1243e6748d5328aa3482451c243032a05f404590b3121e228c54c8a5d15862cec12787a517662a2c63b4a9999a62b2c5a4824f28652a2e395948a91471564121817d114629745648b472906524c5e0490f99da2b9c693947316d9228e82b8cdc8487022c1fc924307fa347c1219051121d025e04b88a2936b063464d48a3936a228a542c5b9099d26d6045821f22f63342451cdc31af635342a986b3160a31cc6e283271146363c2b98119136a05f42e68a8b048e093c1c18b889147022c0ca83f907fa0aa418a89170bea51fa2dbc7e30fd5165e394948a812f025c045821f071316ec30f40979146025c0458d4707121cac2cb8cca8713022c6a385c116b605f42aa85c91532332a04bc08b0d66228c5428097159a1c6c39583888b2f15548e285b70bbe0794689817d0b910e262aa862518e235e46678c01238a16dc2ef81f30b2e0e2421a4acd81161acc45180972916333a04bc08b159a1ca404b8ac1043216da04bc097198e31b42db8327292d2b3654285c101162d6c0be948b158215545668f1323892b362aa8c470ae6173408c8a8b048e093c1c18b36950b1acc6a58a850e522b5c04b8d40950b17045ad817d15ae316468e85590b9a2a2c123824f16ae0f5c1be48a381161acc451821f150a16dc6c58acd195116de2db861e959b2b9c04b8be09513031c3004a85832a0fe420b8419122d228e35988a322fe100420f8421122e318c57392cf1b19228ea0c8d8b0c4a506454288a31512154c6ac4a998bbe4712544c573023242b45b64a858d662a148bf8401083e108448b8d23159a4b3c6274917922e022c0ca9243213600a406d84e90be623d2542d4191a4d2a062398c7888ef11dc6ab4a7b8c4a4fba4dac3f928f20702059c5551511025e33f86c11789022e04b80b3011636624a2c6290d291d468238bd48bc711b4265408b8116))))) (q (q (q (ReplayFast.packedGroup 6 0x2a42a6ec0330ac64fde2ed93f70ba9534ea6982bd1929534e01b819729a553661ab811b06e92d165a28b54a99f08942df4b4588e62d12a66c5d320e509fe116827ea9831c1c1b954bd80e245c68b88ff8a9630b04950549781d6447aa4ac5031d855246112918a9a5f297c0908d2ea91b32243408c8aa91732243428c8e9fbb085ca804d3d8d0234f2144c33905120a92785cf991e160e2c7ee5485879e52a2a40c4670b9e13f2a3fc24f26d151f615e83fca18314ec8604ced83d633b2a3cc51728e31ae497d5465894616ac24f42058c120812a2dc05d01d20bdc05e514fa29e451aa28c68514c1436607e81cd21b139ee29d943e913b514444e8e7aa8b30efc8fa5451835639eaa27c30505012a363878a8ca05b1a9416548638a5a218a607c2af1816136c607502981be45b2813c31705a13e962d6873c9f473e847d190270cc240b27d0d0291f4219647d250298cba196c8144f1591a6048443f4e7b9d0e069473d489d83523c5243cc9c710f2093c44e543f863a1b8a047c03b011d464601d9190a87b040c0a954398206061aa1aca8901b550ce97b82c8a85b14cc2e99384a84f14cc9c25421839a01aaa0fc5c10335506e97b9096a29f453c1955419a3e205e2a09c4530a4a12aaa05c03b22d92e7e390871f173d4fde0f581988ca319449ca47b39cae39443d98e54a25b07348968150a19701ec17b82d521954fbe7c7838b1fa91dae3e9876aa72714c423084c0900b196c9c987b1100a1a1a9f5c01127af005c86753cd88b63ba29e5c52f0da10e4e02f8061072539c673893eaa36b0e4c1c7805f23694ec669c85af1b314ea60a08384a74f0f0c1da83b9054a106c1a291f08f6b01643da8274a74b085c8c5539d8a3a152a9cac05904e94e3e1eb826b26ef1a241be5371969600dc096837ea6c70a2c2164ad18d0a2b429b0c7130bae176c2348ee8871f0e3c1c981d902a54cc629984f4a64341142be52f5841e107422352cb84d64a12959c4f30ba929365268a42a2430d1c89043bd877a42e2942c3bd23e949c602c8c10a4d3170c791526385f2504a92fc1df033145ce0789172a1c7078c871524997422e7c81c8ba28f8b03c4196854b0fe61f127d3c03d01fe069407381871f4e45b2915c1db0b1231e28d6c52b23ad41be28f858d23ad3fe6292845309513fa607f81cb030d3f9e30381d11d093f66086886e8ef700f43bd4ef983a6054a55dc1db2359260e7ca838b1fb11d06202843281a71d040694913848e0a8a069c9ed274a0194069891302ed25ce3ed908102a5244e3a083e113d91d064c79213136d034e069898f0e820f8492889ec8e8326dc03480650b4227b49d481690b12161c3038ef881a725cc4c785b1136e019406985a113da1d0409d906f02f1034e4c780d3019e17fc7f3891292e7263c08c89b7253225ca4abc0df2795244e03480651e123fe42c68fe88b631c3c48985b1215226dc55d922a8b6316c483789132456166c03283e102f1244e2d8895720de26dc91589ed0b42166c032888902e6244c08c932513061cb445a4957a45627b4387859b248e255a915d249245627b27f3c06900ca3f9c2c98f06a49301a4033872913ae24d42de83e11ff63f9c32e8f948b6326dc2d89213131d44d635284f69a5305fc89a497f827634a2489c91300d2166c4ab84cb1226123c74a897e914316cc93b45b1914216c491d898b12da26dc1ed929900ca04640908171042e211a91dd3a5252116c64f685b11269487e1ed8178a4371cb41df939ea417019c03287150e1a0ee28f0c35908060e3a4d7c95712da16744d751dd862e4bdc9ca4c718bbe31c28edc6a5283d39de0718e76a09f1cac827432f8f820cba87ac0612761135e03e84d6902f017c87a406d80da420440b8015000a482a8e2c07925e92a1e5438438a2ff10cc16b8eb0a2d32d2c947514980ae127288bc15b06c60dfa15cc2b907f5430e2d7857ea1830c4497150b786d20d9c396939d0c620a7c9af94c1161d42cea058c8ca163035406b86e29b3f020404285da9b1735d46cf85e11b1542b60ab83b8a1570ce436b86fc804b020404180c90196478c012509b8c624146396828d295d408e98381789f9f10a41da4fa78f1e1d6211ac50504693c4e06485fe9d5b167c6504ea18cda1c626b9c16d0549358639686788323531c0c84aeb89322baa6acc55d0ac206826abc13b298906468228191006d2f9e5f38c729aa70d749594d27869e0dfa692c13b26b5348e243855f0b013486040808307f9347e7d38ea11ee53436a1c82c8982302146084ced83e20fe2675c403162d105e0c9841699d30c2c1664ce58bfe176266ec30b0591270602389c099b70d7c1bf4ca9855e0b7264dc2af2469304622d8036981b30442d18c0c990b03641644c7981fa054a638c5272045318e34782b498a7119c27a4c4f8e26176a544c0c3151130fe0dc81bb02f530f618e86e6956f2adc5824bff8b264bd25f3cc3b0806300a5f0cee90bb5064654b81330322045c0b281c0973b2e745d185a317592f163968b0f0e312ece8238bae970315dc6a64b7988b22d2a5b8c403055e2ffa5b5cead02e12d9e493873896b70ee45a8c1110e312ade6e182af187504c6098803695672adc2d18ab296970d841b1803695d7121c5754b49912e1ce2587c367161d2cf60f78178961f0da401b4aeb828e) (ReplayFast.packedGroup 6 0x70a6eec5ab0c3d37560b489db0d0227326e4c07f01023b9c76e81a71cc5367e042807f01023b9476d4ce582d2226434286b7112127960b4899f0d0a265a4a0c16912921a144a049d58b5649aa462c01d005a23124e3c5ab0afd236e0b488db0d0a23824d0d2cb09c125ce0b486811249240e0b4883f93d21a144e6483d82d220fc340883c918b0cfc13a416982d227ba3b1c0cd019202140408ce482d305a4066802f098205a4066802f0ec612e245ec26306991d8e39485bd0ec50f5e0908e6085db032c06480830102367c38b93f312e505a66e482ed22de239417684e11bba05a448183d711f113868b7935082d33774065802d05260bb48b780c9010210bc211816907ae23141ac84031bc20f54462872501960324176916f085e108c6ee802d05264c1c04280810546460413589c70c4617144d0870b0aa2176a1ebc0cb019245bc211802d05260334042808301020f5c151930104c6378439f934709c218043738fa313ca3e742e18dcb10c905a606580c905da45bc21784231bba00b4149816913aa22f41eb840305463754131886d055e273c6f1d3470e7d377617689ef1bb30f5c7a64dd580fe020c751803b01be02140418fbd1e2e3eea5b8c6290d820abc34a4893848e0bca176c16913de0f846ea89071e9a375406580c9292610ac6ee8dd9019a0074041802d01020a4c15282a3048e224c176833f04ea1aac37389e51bc22dc44724de19e76197479242eda9263754065802d05260a9415180bf05da0d32449cde1112537666ea8dd9120d37863d288bc9bb337541f08dd91bbb032c064808301024e8c21583fa9bb30f846ea80cb019210a4a4988e500ba021403f807501064c1c46584031fae3f547808fad1d62149422981d30206037c01d92b9056245126eac0cb0192020c04093b31e3e25cc38893f29b9f4d2c4724dcb91ae0abc4ce49e593ca196c32c8f8493cb3f2432e8f8682d337240b443cb810602048ef416982d20f2c4f289ee989f3834562cac51b9e0b546ea4ac585ae0b6470749e58d560334065936b0d621b8a4b9c3db24511cf638894148b2f39443238e5c89c30214040870f0bb505a66e4816907972b141e58597019600b414980cd0192020c0408e131bf6138437388790e2a4fcc70b83ff07ce2392270c0cb005a0a4c0428e1b0a4a01fc6e880811bf6020c70980630192138470f865913aa273c35386af0d5a1c5439e886d12864fcc4b9808d01123aac70b4973810237ec07f81031bc205846f343cb8e1a1c4406580c9010602049f983cb13ca21e606680cb010a020c99c43cba60e032c0168293019a020c34686e7079613842cbc65d13b51386709868f1c3d0f2e065802d0526021471d8df31c363e841c588bc82d3032c0648083010205a41e587110e5a4fca1e5c169019603240418081189e372c1e586730e2a13821e5cc4f1b96165ca3283cb02d22b1406680cb01920074016943f0d5e25cc1d3897510f210b24b9c0cb0192020c4b94dcb819a032c9034c4f82d2032c06480830102313c38a93f31b93524c4f74c4f8b2e51941e58169158a032c064801d005a19e462783a712ea10b435a8879a2de505c43c8275131a164c7084c4f810619e40b480cb019225ce04084e08b2f05a406580c9010a020c04085db0e1e1c4c38b867909c30a349f943cb82d2195456280cd0192021403f802f003a02041e585971b9237cca3285c1262617fc2ed870f0e2619cc2708def0942128c72186ad1cf5138622985250a0a13822cbc59702d121ee0d382008b2f03340648085005602040ad86010756313c6b043cb82d202140418081079637f47128de91c4e170c43d43cb879605a4064802b0b2e056c042839d1c59165e0b4887b019200ac2cb84db02b61cb41ce83ab1ac218dc39f89e090f70324015815b010a0204396839d0756358438985dd0e7e26822cbcac508a614940b48655019200ac040859709561f7486a815b070e0eac1418dfb0b8638722cbc4530a4a13821e5c655158a02140408de51bee37cc2e1852b08a60f2c270c4e10fca440c25543cb810a37cc03f8dc90a0637d20b4c655158a021403f8075010602044f783cb260e21ec2cb8ef502d237246f48df71be60c0429584531bea018c07291048b2f0f2c983887b019a0324a3293131bb225cc2ff8083010a389403f8dd3005e00742cb84a11e26388a4b9d4652626021403f802f003a02041f38dcb1c0625cc2cb84a11e2638026ecd465019a03242ff8085010602042cb85db0e2e0ffc467416987963d34983887b03b21954031808500fe01d404180811bb239146ee8e051c4e14941f383011bda1f5c881878f220e4b0407081a91c1605a46f14ded810a504c7224dd98b26264a43dc655010a020471d8dff1bb237b443d8e3e9bb3021471d807f1bb21ca4017801d12e6165c7d284a11c723c4e28c8505121525ce0668f1290f7074c081859312e621ea5b8cb7110f90f2e39483cb29c948a6a68922907d9539614686790e2a0ed293ac35d019602fc146928b069a0a928b7c083010249d2710c87b22de39b270cc87513be0abc4704e0d9ba6383416d8e20958b386456289eea8cb033406486009c3353944f783e11c31390e017801d0d661334a3284c89c331cfc06680cb005a4d1c39586e70526390c32d8e18a9cb27541f08e2aa9c31c441be54df84c6)) (q (ReplayFast.packedGroup 6 0x13562ec86b9105a02242ec86b70d560bb4497832709a917662d9926a89ab242c495843909b607cc6cf42ed916621620dac0cb017e1ae40a08ded09a9022606580c9017e0bb48b781b52626050446b8ded11e2184c2ec89e5133e1aac35c88d9133a21941a68423260e0222309c2ed22de06d4989814102d21acc49e86b510ca0f5435889970d0224644cc85b30d524d746e59307094a0a3441d9335054906d630986b510fa23b417688fd0c260b840da831f109a241c1ea81690d522344412808d117120968b7887f1062209c4219047195220941239267023248bc41c48d1a2de24e44a388d11bd232a481e8247115a499c08c922f127522e68b786a91b9e0b7a426c2ed11fa45bc30982e1036a0c7c49e883b011a1aa46e582de85c304e4a6241b591da241c43e884d0c2623b447e82ed22de032c064808501021aa445c84290bb61c5c4a6808d1b9e01fc0418ea31d3e10c417092e7036922e647e893d011a22e2477c3c124cd22e6176916f11ae184c03f80830d52372c81e82e11172091c1e08d1e91db23f417683d109c237b4252811911da11240f9822511de21349ba894c91df1d8c43248ed868e184e30982ec91d713841a64613819602fc48186b90c2613561a684d481130abc042807f00ea020c04083270112485c7d444d587aa49b2044c2af1f563c9c77f8e9f1f5213540e98103011210142018816918323fc47088c113be4f5443a48db88064be246cc3c106ba48fa309c9a11205176635b89e485db01fc015801d01020bb42ec86130386052a44ec89d110d21864308168911b25cc490461385da04640b49313111a184c4cb868113320dd41a8837911722246123888f879220a614682a28c274c4c1768119111a1ac49898169010602044f2899f0d0624644cc85b3091e15f457d8717048e0ff41bb835311ad1766176811902d200ac00e816b02ba1764309814b262622344f2899f0d0624644cc848f0afa4c9482c88b88c27176417681f3023205a404280830102086409d88290bb6154438b83fd0c26224435b888e9123422446d488f82d224940f989511282484c930895a8c2705a4492889919ca221444785430c251766176811902d2176410c813b0ec620a6987925912a517661768119005600740a593130d661ad441d893d03e64dd443242ed85da23642ec931303e605a482685df124a183c928897c8c27184c44745d9922223f40f98169010a020411282190bb2185404080850bb6154498986b11052221c448888b110a11cc2cf857090530074989802f0946257c47688f711de23ac41484730b3e0484777495fa62610d420094d111ca2134a118976922324444f44951935a484c4c4491182d24c4c488892511fa07cc928894192fa491449d4925924a167c2d1897c924b25442d0895a922323f40b4868312221aac98980cd0196021404082190dc617642ed93610c2a15443878925099e11b44a0883110fe15c24a0c977237215d4090888a924b03340178925097219ca488d313005e0074251895f150a25049898df503e605a40428081122217742ef89610d0a28ec4d649619386269c2a185a30c25257e4b0816892234c4c6fa81691222257a4b0c92f0d0a24824afc1f312be270c92289a692bf15449994911a0921a14a1b48fd8d661adc48148d991b20bb40f988fd132a24444ca860f1e6225e2488d33b02d123f606680c90b5e180430b48d9911a254c46c883b02424c9484488b90796235a46cc2ed111a236410c86b502d24c3c4328d350d62265a46cc1f302d227944cf89190d6e24f435c88651166254c462883b043226549879244918b023491e48b38b66206e24784ce85db268c17686b1103522762cf888a90ff4c4c418859f107120be2cf8984903701fc04081bf262605a4417807f01024c4c17681691dae206c4528121023e257c340918b1b9a23b40388757113a443487483c90f4e22cc39087a52906535420491e104960aca40dc16910364c4c443922f1115206e176931302d2206c4af93250d0222cc4b083c9051a0a9446282a2903748bca4c898085db240c989807f010206fc06680cb0d560bb444c89df108a25ac76b8d9f02421a3c48842ed82d21aac989807f010206fc40d8cf905da237c49594d10d7221fc2008871259e23f2176d31302d201fc04081bf103633e46cf8ed70d561a3c6e982ed11b20334065807f010223b409089118dc63b7a46cc6ab2626033403f808110fe2444467812129a250fc76f487f87b6032401580810d6e05c40bd815b0b7251dc78a88d911a2150c6e442ed810621fc44092a105d9374e0b4807f010206fc40d8cf90d7205a49898dd310c3217c8dc88609ba74f7c96781fb08025344467917b11b133e6989882f9bde20c240dc6ab262601fc04081bf010a01d40418dfb1086208c40d883106a61ae435b8821105e0abc97c923503aa0dd4091811d030e1e443c9878d0eb61e640388e071c4a374c26a80e10a0602f40ff830919f137ee76b8dfb06a63b5c35593130d7237f415790db12c937f698990db10bd37ee35588950d720abc4274df7891e2bea6f3c8751c32379c4a44df582d225ac342895e9be71aa447e4defa37220e26f6c3bd09c137a646882af128d379e042807f010602040468ea71cf2136c0bf88de9b3f021403f80811dca367c78c81ab1d01379603f8de18102) (q (ReplayFast.packedGroup 6 0x1b26376865b05f21b22443c2f900c2433c3ba87bd045608c43fe82d31caa1b2c95390970d1a0fbc92148858dda196c05c81c905f2398c4068e5f00d214c423088871116396c44292bd1caa1e9c3d887f30f9a45cc36584ff0d1a13da445c1dd03aa399c2e98e4c910f118429886ed0bf613f427f868d0a9647343f8c7fd0fe12216731880d1cbe14c4034831f0dda0be413b88851c9a072c0e98e4f1c96058c15248858cb602e42e98e6703b607447258e4f021a22149748e550f4e1ec43e686ce910b031400e850a9103000c007893e8a9f079429b80691cd200742a7888101b5220e03e851d00dd22060f28537044617fa2a7ce690cde394c17c8655062e1b6c72a807b04621e9c86787b10fe6079429b85ff0c06398c378851d0a9e398427f945290ff01cc6e3487da2ca392a406c65905fa1bbc28f880d09561f743fe86ce901b1bbc17e86590a3e21f440686ce90fb0024078875b10eb45b46e3468b9cae0bf407888631ca61a2c438c2971cb11a2e72b8e690cb21bbc28f80f11ca200fc8b68e830ebe1d843fb87f30d16484c2a6486d8a3e398a434c86902c6393a434c1cb25563932432d3911cbd21863758e6290bf02540e348598d664d9242acc6d186a100c5fc485197ea31ac2018c32909f1b7c153484d98b2319c2d18c72908b2c14421d2d915dd20fe07381fe907b315c5138121164520ee41d8ef10a0a398a41dc5070a02398241cc0eb271a2072417c44d255920b66828da8904f147c9fd4823837a208a412c0df226d208e027814a9043015c0a5481d8a024e723a6c0eb271a153234cd12b0a95171600a84a889bf0ff40f483f68423084430e44d58e2a1a8c9f94457822606620b4cbd11846100c62c40cd98522f7c2018c6081130f1c1c040758b7617da00ec0cd0d6203340b4801d005a273434084d500ea022442a886d07b60d1c15282a7051a138413a4089803a00b426a808906de09d44e6824f00ea05a4340845711f2137c1e49483114d137e151828d0f4a229a22bc01d005a1354044836f04ea0d5c06643d7868e20c2044c07509aa033400e802d011209d4440835787b60bb61a382a6811301d40668169139a1a0406580c922de0f5404488f91be61a6446688a706b24c0497c408987aa05a44e68681019a37b42708857068e1acc08c813903e60a94146883d26ea250a03ac169139a135404485c505da01d41ab885f109e0f5c6c08821162621a21abc2ed00ea17140b48089019a2734042807f06ae1aa444a88872786221428c846d113a424c44543579a6a093c1b987070c9a11b4542892485db007401684d50b8a09d40b48089019a273434080850106223442c88830d52520c127892b11560dcc1bc92d507920a341aa835700963dc47b98f7b05fe137c7384075803a00b426a85c504ea022406689cd010a02042d986b3104a0bb4427882115921aa4a6c887109b64884869830308ae01d40bf8f751e6e0f244284457810a01fc04083791d2e06a479040758112135406689cd0d5221c426d8625103a01d4323824b04a20acc3db84cd0e9a129c2ad845685db022406689cd09aa171441280850d6600740168275019202fc03f802b05da1aa444288951046023426d850d0c8e3a5a176c5b3085e093c1b983790e0e0464326846d150a0bb2412c0cd0d66135400e8081027653da2e2d16f0b8a239234cc35d104917161ea916f02d210bc26a89cd019a022406580c9010a1aa434c8423104e189441688510e420d6420191af0b8a3f5a416d317055e40f435988ac904f01fc43888bf080645fc81e4825851a1cb47e7469986ba0f546ea828d0e5a0ed4a5682a48c27051ca6244d58d6a03360b480cd107d0fb606580bf054622f415243d782d20484a4c42ed845206d60bd920102e503360448169019602fc042807f01061aac0da86b909aa13fc066896b13be21d42aa84db05da379c70c88451d4e0fb444c83d705b63eac1a6934d263a046498889ac87db04e4252934d11810f5e35c80cd0d5606d426a808913be136c176911111c10bb643a896b010a01fc015801d22de184c44c814b108a02341eb40cd8d5605a434182ed019a0096017801d004903368b780cd01960204690947729a21c4438a84010dc6232c45289db29aa09dc33a42ed811205a435c84d505da136c34181b5104e20bc1f683c5105a0c7c41282af1952416c34c82470dd618844dc8652904b2094436482d82d21a0c41682af10da20c614682a4905f05a40da86b909aa0bb441380cb017e0d3441682af10c120b604484db010a020c82d86ed1f55209e46991b911a9209635580cd01960fb437194b48c274c2c04542ed8d560bb404481b512ca05a4309846d105e37e2309c6ab0c62246c57d8895048e1e9488888bf0796237a26ac169036a1adc49c91b912750bb60b489df0d06273a0dac6b9036a0bb445988e885db0f6c45993370d5624ac04486b71216136c42c882d010a01fc0468eb4836b1ae4176813b023210bc0da86b70d56022406580bf010a01fc041834d09aa22644a489df10ea211426d808d1d5e3a9c16a837889ab05a4044868309aa213c42c886d06f2123c65c44d58d6e1aac19384d5010602041ba837921124b3c1a7824708020ffc4678df711b91356042807f112a221441184db011a3aba176c07f0102176435c82ed09aa06fc0f993df125d) (ReplayFast.packedGroup 6 0x45124cad16d001212aa483c02d1ca6265c72581ed1cb60c1473181e11c9e03bc6e3851f0e9219847358e63132e392c0f08e4f01de079c7268079039200b4729806103da396c18281ef1cce241c37480d701aa26524cbce630a3e00b472981c9132e393c07789990b26399c0f881eb1cb6393495d8305071601e440b49999cc6265c727851f01de01b46e349979cc6147c0168e5303be07940f18dc71c9a399c72d80eb0b2643fa4cac6550dc9262686e8072930b00b472987af1cce01cc3ab875b0f023a3472d81ed03d2392c726858925763be22f5c02d1ca601840e490ed00f239340f381e90bd5256e97b82d08f5f00b472981c903de07c47258771a27e396a2f5c87d1cb5103e9c98e60805b1f0401683a181d2371a016c9890392035472c82971b8e39a4728805d130a256c3af8e670f8600b472d82fb25e639841d08e4b03c2393c21891a5230e25dc72a82d31cd608fc81643a19cb200b472d82fb1b8e26143af87c31cd2256c733875b00ba0e8414b8e5113121e343c087af081e39ac72781df0bd64aec19593e505aa397c82a8e54805b26243c083a1039207b40f489951c964aec72f87af02a639ac01687c88bd707240f081df03c61dc47258e4d2576396c204840302a601e40c585eb220d26560e481ed03d207c472592bb27c6399a4c4c757130a371a4bbc2fd12ed26163e088ad81d201ca1d0c8711ca20e843e0477183c2077c3b843a19b8e00fc1c380e922da1d5c3c089811cb20e847348e4b22ba103c4568e4c930307b40f487718ee2392a4bec8ab1cb525ce075896b8a4245124adc1ef03e20794725840f1c9d1ece2c984ac8f5f1ecc0f187af1c9d1ece4ad80791c9a077c3d98e4e92b7371c72d83090f66393c0ef81e51c9a399c297896b007e394414a895b01d2395a4b5c1e51cce14bc184805f039243b407487c192f2395a3d9c40f1cd11ebe0f88e670a5e07a472680790392035c6e380e712e625aa207c979081d1dc68758e4c881f1f047358dc701ce396c0e480d701aa395c17d843112fa0e1c87e87af0f86103c8c3833107c60b4c37484450dca1b8c72a866f0d1a0f9c72f87b31c9a1dc40f58e6692fb371c72d843105f6039c4388e51007e453c16982d51caa08fc82a903b0596397c32a86a51e2e39823e0cdc701ce396c4bc8e570dda24543e088710eb6451c7284979853239623b8c0e70392164c295877105f60a5472b49778dda0cc24adc0790392256c8a2496b97fe25ac72f497381ae030c067830306120bf472a8e5b1cae4d9c0f6829902e125ae03c91c5228a16240208e651e1e397249fc809000e4f42364c069003a036c95e8319061e39547298e5700f608c449f80e90d924e62490c3070a361b3a468c0eb228900b611f8e55046e39440168029124219bc19688d11cbd248611f8e55046e394401a802d0052258472f85930b1a399c732853b20ea24848c180f892cb19bc4b0c5390981257e0f6815a92b700fc47c49538cba48324a8c543040e2536204843282df16340a88e65039a05bc727494981ee45f24a3c51d089e138a4a1c31b0a721b824a0c6f1103924fe00e865d0cb6397c8ce8e6a927b0c4c72a807b061a395c18d8e6b00be0bd407885230dde4c7a497c3e703151fde37792308b2f392c1d58e5a865b371c73480dd007e45b43ab875f0b2e1f0c72b82f705aa0cb43788e628b2f398c2cb851f0a46397c3378e6a8b2f03dc7278e6301ba031c06187810faa00fc32a807b0b2e397c7418815119e00543ae879f0fee02dc18083031cb639ac333866d125e392c2c981511cce0e1c3d685ff085e24e63018206925f0eac0ad810f16a11fde02e90f11012392c0e581cf1c9a396c1d592aa8b2f03dc7278e63018e00fc4678655048e1d5c3af876121d21fdc3f9892f1ca619bc7358e690dd61a1c74e85971e1e3992497c22f05fe09f2490ce63125e03746e38e6301ee393c4908e5300f6031c062893d1cbe24e414990f10602396c1d383ad25b524f607b8e4f1b8e073403d805d1cc6037406380c300da164c8a38e670eae1d843ad88090fe623c41818e5b1cd64744374893ba2ce17fa49cc035018e1302497c51d0a3e24ae73093931cbd248603d81cd05fe47dc878913f070e14842918e591cb6399c735891988761eb2488c2f705aa453c8cb82b291af074472788d71b8d242e3ea88ab20aa40ec72f86550959241e29090669207148c73148ff83e223f635289fc91f3396414b8e5091ef073c17d880891e301ec180910691db059c476816382c639622a7c0af0172147c28e85210a46397c7308e671cd602149c990c10a9e395a0b3c1671cb123b60bd83a11ca6371c1c380af0a3605ec1d28399073a396c731851f1cbe01cc96d87570caa43a4a2748e99cb20e8472948e5a2c64ada470ce590742392a46fc4ab11bb197473448d79cae03c401f916d0eae1f543458e6b0a7614d47338e611ff2164c2c38e4b02ca399246ad2cd1b8e00fc46748d3807e3c5a468d07513f5233e075916c919b03c4378854c9197203473448c185aa0cb245fc3a11cb122f696d8e5e917314cca4048ad83be393a455c39b1cb1229e0308777219e1f9c00b84e4914b01ec9e7489d9caa4aa472648998cc214b488187ab0956005c9c8489581e2223618388629117174c84546c98156196c3d387b10f9a1b2434788851cc1)))) (q (q (ReplayFast.packedGroup 6 0xac01380db01ba393405680fb075e1b44216842b07c610bc19d8e5706621efc3c78e6d13092676016810d021e044423b8e5b132e1a8473086550cca265472f46a18d421a943688718932f19c423b8e5b0222043c0198c3d0dc619543328e5f132a4ef473049958056009c016867101b603741968e53015a14943a48dc69257018403c81d713f202f41c38793085a23f61f18e6c914f1a3431b899690d30e7472c46d1875e4fca338c78b08ee396c3388e59073a21a2338c10d1c9a0cb4729851b00f219a60568061220e1d6c43f4477865a394c030810d1c9a01e408780ad01f600c420081d50ce21e2c495879308ee146c29c853b0a6a1ddc72f8e671cc21f9c2e18e6d08a60f9c36884e488ef24ac3c986710f16043472681d508020cb472980790222043c0568031005a11dc32a86651cbe24bc72a866911fa1a343528e671cc214ac2e188a6925f075405680fb006608c41f388a50f4e062c29287a90b82398450284fd0d1a0ada47ec8fd0cd111de49587930ce21e2c0868e4d03aa10041968e53021e03ec019803112fa26544ce8e6108ee19a483b8e550b8224ba4cec0330ce226544b08e5f0f1604347268079015a07541968e5300c225f43bb87e708a61b9c016868d09ca26662e08600932b19c43c5810d1c9a01e405681d5065a394c0308033021e04444be87770fce24ac3c9840101f600c473389951cc2170c73683e71caa19a4346899789ca114c4c449959c9a11dc2eb84fc88ef018434686a508ee39524c4c9611cbd25f64b0896590da397a495c6710f16043472681d5065a394c03080790222043c05680bd1cc6147c28e8e5f1cc219949c948418a42398a338c78b0ce11b4634686691ca919c673586d10ce11e5e9eb84ae8ce304347268079015a07541968e5300c21e5c3ba87fd1082399c33888d38cb639a2338c0ad27961a3433848418f2e00cc8e78e5f065a394c3308061021a393403c80ad03aa441c3ad9103132a371a3cbc52d0a5224aa368ce6b065a394c030810d0caa19c4481868d0caa39ac72681d500f202b43ba87fd0da119c60868e4d03aa10041968e53021e02b401886691caa240c452466987f20b42196c8bf0222043c0188293065a397c1d8c6690ce21c62196c111021e00c414986671cd6043472680ad094e0cb46e3878b0762075c73385331cc2398c3de868a8f17103c73143b18cce371c735852d0caa01e41c6432d9b8e00ac013802d01b60374088810f00620a4c3338e6b0a5a19540868e4d00f202b41c6802b004e00b406d81d70396399c72792cd25c61a2a056c03105ea02b41d88e6b10820a4c1968e4b021e0444333432d80560bd4013802d065a0ec47358031015a210414986d901b61e5c72f80b701f61e2c01693e502a6399c2c685ff1cca18544bc80f88f170bd419683b11cd600c40568841052619543cb8e5f01761e2c3ef84ab08a61a6c7304841815a25e472b82fb12f91ef672f8293052a195472888d31b8d1e5e05686e1076239aa370c03312c90ec61d880ac865b02b41968e6b07630bf43e043419cda39820aac6e102a90cb605682f501f600c419685390a7614d472f8e671cc20d0414983870762392c2c98abb0dc3420c7fc43b1806202b417a83410526043408883b10756396c8ee87bc86830cb429c8e5f0a6a3984229853b1cce02b405d80fb0066007c013802b0caa12ac3eb878f06820f8ca638e6d0cce04547264341865a195429a8e610a76399c29c8e5f015a0bd407d8031005a0b4472a83011cb610b442083871cfe392a196c0ad05ea009c0158031005a036c1a082d11caa0bdc72b86e1065a23e2370c3490dc10d0601582f5004e02b4019801f298e0d0437386678cce3a821a0c03307c602b417a80fb005a04442b281151c9613f47268e610dce19543378e5f1c420cd63008e66815b0bd4013802b006200b4729830705f20bfc7358e571caa02b41a082cb066a1b8a1a0ce5305fe39541828e5b06820fcc05683071cd600b43cb89859cce237e47f85650c011e5e72982ff1caa0c1c73586a51cc21a341828e5b06820fcc72683e305f2395c01580ad1b8e009c4de8e4f017603ec2e18e6d0f221e5c3ad87e709ca002448743419ca60be472b802d00560bd405683051cb6009c06d82ff1caa00c484b834124b502b67298e6305fe395417c8e57060a396c1838e6b015a0bd407d8031005a14ec73388df085a438c21482d1070e0da4727842f08761a8c3048b5b075e44b472548df860e39ac29a8e610a72397c229853b1cce0bfc72a83051cb602ec07d83e307e6393473687912206237a4c0c1db03a2392c490c1631c9d1f3632d830704fa1ec43e68920920f43a43ab91468f7b0c0472a47af8caa19bc40a8e5e8bd7148c184910689770c0c631427980f60b543de402d9cc6103c01685211cce1ebc6e3402d9b8e398c207802d1ca609e403c8003001a39340f381e91c96396ca0791fe84f312ec7278e63081e09e40168e5303921ebc0378e67060a0be430480730eba1e7c21982068977398c2078279005a394c0e481df03c6371c7268e5b00f20c14037440f81d6371a13ccdc70caa241c72f81c901ae09e420784bb24fe11647308e5d00fa265a13cc02d1ca60c1413c8e5b13122602207c655081e39944c280030bd5103e4838e5f0392130c72e8041228a01f420749978082) (q (ReplayFast.packedGroup 6 0x394c19d838b1cb60e1c141817d0066007c013802b005a0e340308e4b005a05f408b8e6b1cae0a0c19d8387017a394c1c58e5b0ce2399c015802701b60e840e980ad00f2017c23b876f0f1e03ec0169389085a1a941f183408ce300ac01380db0066007c9c4842d298e237c1fe447780c2392c05e8e5306760e2c72d83871cae0a0c08b8e6b02fa01bc72f8033003e009c015802d0a36149406d8e6127121a941c6c42d298e4fca19dce57066b0e8423b806f12c90a0e1d081171cd602f472980611c96074c0378e5f015a03ec01680d9063a0c5c72d8e5507160f9c19d8477031614ac2e08334822f1e2c0378e5f0a5a02f472980611c96074c03c805f015a1dd486a9391127e371a05ec78b02fa0a0c08b80611c96074c03c806f1cbe02b405e8e6b1cd2371c32c838c817b01e40308e4b03a602b402f817d0506045c05e908101f600c418d8293070e054208bc06f1cbe0184013802b006200b428d852d0a5639ac733831b0526036c1b481170aca2a2223bc0611c9601e40e980fb015a205a141c06f1cbe21b43c5865500c2392c0e9807900de397c056838d1b8d01be0308e4b00be02b423b86550ce201bc729866f1cd639a41418e4d00f2074c3c587750ffa25e472b86d18dda1b3a141c113022a0ec2037cdc708ee1954141838700c2392c1c5806f1cb6396405581cd03a6393c726843d255239543d390e922d501be0308e4b05060e2c72d80ad08ee195433886d1070e00b472c806f1cae10ec215406f9b8e19c423b8655015a0e84440806e8da30c3c18a8e571caa0e8445246719b8e19c405780728ce3146c141838700c2392c013875721d2398c29185210a9e39ac73386711ca60e2c3688e5b1cb2246407c46d188ee195414180611c96009c016838b0f4e396c95e8e5488ef00cc23b84c08d97010420788390a96398427f937c8d470fcc72a44bd815a40ec72a807b228911de0308e4b015a03ec28d85370a62399c7308e6303b601f420787d91cc6103c0308e4b00be146c29b8e6703b602b42988e6100fa20243ab80330b1212f473284c31cba447c6e34283850614dc73380611c96146c0ed8e63081e03ec05685311cc201f440b428388ee42043ae8dc70d46394c1418e570d930e8403946718a4619c2141c283120619c2351cdc708ee42043ae878921aa02b436486a31cae02bc14146a3815a1a8c8b646c9a4221a8e003827a88ef01847258033005a1a8c72d86c9015602e40ed81cd03a6399c7278e4d022604546e384771ca613043658665259a0cc61988e6a8d970a0c72b80ad006600b426086550cca0a0473587b10dde1fcc49d4477863211da364c0611c9603ec0a846a380c2392c07d81d902a10c2e44089f88507018472580fb0d460c44186830f061639ac7298e5b1caa39a432d828321aa1e248ff46a380c2392c05680fb004e00ac01680db01ba03dc6e38e4f039a054440b908100061d748b644778056009c01680db00c2392c01981db039a074c7338e4f1c9a482408984768d4325e472946718dc239aa23bc3b109810cee3c887ab04620cb61c5827a80c300cc23b8e6b0d42262419684771cd60c6c72983171caa08c4056806111ba09f2030c32d08ee39ac18d8e5300c20434726831d1cb60c5c72a83e704620c4472b83a10676036403c80ad01f600cc3d487ab140a1e3c88382b70316149434686708d430cb423b8e6b0636394c18b8e5504620c4472b83a1063a396c06c810d1c9a044408780ad0caa199472f892f0f2a09f223bc32d08ee395c185830d1caa394c35087a90d4619543d346a38d421ea419684771cae0c34729830b1caa08c4432832d01b200cc26046a1821a393419684771cae0c3c72d830b1caa0f9c1868e5304620cec06c80ad01f600cc502878f056e062c346868f0ce3170427e8e6088ef19c472f84771ca60cb406c803305161302338c4771ca6371c02e810d1c9a0cb418c8e5b07420cec03c80ad0a5a1dd43e1867108622482338c3a112ee39a223bc9030742371c19d8061021a393403c80ad220e0cb406c803308ee226472f447789821954037433b865a0364062810d1c9a02b4013802b015602e40eb81d51cce396c83a83191cd6371c729833b10c6397a19dc02d06631b24734432d804e00ac016832d1ca619c406d80dd066239ac19d8e610d46393c4a48e5708ee221473444778056009c016867101b61a8c72792cd066239ac4a48e570dde148c06e84771cb60cb4729810d1c9a01e435088868d470cc473589030d451a863508e5f06761b2c73046a3821a39340e586a11cbe0cec73086a30d9719549c946a3865a394c030810d1c9a01e4056802b004e00b433880db01ba1dd43fe80bd0f260cec73083311cd611dc72d80fb006627e41c3842d07c6062c2e084fd0d1a1b2c4308e688d430cc4735802b004e00b433880db065a394c05680dd09ab218c6e3433b8676397c1988e6b0a5213440158027005a19c406d80dd08ee396c1968e53021a393408880ad01f600cc2608655125627f4733433b866239ac1968e530cc22652198c02b004e00b433880db01ba11dc72d832d1ca601840868e4d00f2044408780ad0066265c34686a11cc22674198897d0e321a8c26a8e55070e08c486687a90f5628143f19107056e060445343318ce2267437286e9005a0434087811108ee396c4cb86a11cc2) (ReplayFast.packedGroup 6 0xc4c72a807b0632396c17a80cb00ce0e846e38009005a09e472882371196397c1598e6705061954148815b1c96076449e42b39b8e017400481dd12d6202401c87e9097909e603d805d007e0b54117916d0eae1d7c88687c3255e0acc330832b080e1b0c40441559cc6019c037831f1b8e00b4734801d01b60b4419d8e5f101a39ac13c853b0a6a0a4c7338e61070e0cd4470859302aa3fe400287df0ec2233a168cdc71cd201bc1d08009005a135472f866f0a6e14c47358e671cc20a34143815b0b2e0b4226ac6551b8e01bc1d0880d1cd614d426a466185ee23022cbc1db1c951646020883880df395c0378e68881f20ec41c844f119e1b043ab87e109c501be350806f003a00b432d865d1cd6397c08bc31118d101be6e3840f00ca019c0348e4b0f16394c72f806f0b2222ec1c58e5b1cb20a6c728822d007e45b43ab87d521d2045c13e8e6b017624643d98e668b23103c6e380671ca61e2c1c385911ca20a6c72c406f9b8e103c03480671ca601943c5873d00de0e1c39683b9053639442c8c90704fd01be72c840f0b2201a4033867b1b8e397c0328e4b1232399c295806f0f6516466e380671ca601943c58e5b060a02f2207c6a1081e39ac01685910eda39543c587a721d21d5c43f4591860e371c28d878b0e92397c29b85311cc6399c73086eb11061f340eb81dd0462393472d8e5507e64b741168e50881f00746e3802d0622398c06d840f0a7214d472f84d59cc2456c3ef876110fd12f601b845908c2397440e8e60895f0bf488344778a3e467a13cc31f1cd614d4730853b1cce114c03e8063081e146c13b8237047e394472a82f711ae09e43ba91070de21ee488192af095212ac34885910cc50cee72b86f1074214e42988e6b1cc20cec11b823f1ca243ec72a433b8a62398429b8e670a7239ac1d0800905260cd41688dc6866b076c0ee859685a3017403e82fd0a361fdc8a292d10072116483e428392f214dc72b84c108b2397402084611cc220e40b7c6f11cd1053e004802d0b1a392c1d5815a822f43a43ea9391002e4ab208ac3a1232502f672581d910f902b69748e4c80df1f6c3ef90810ec24f94002807080c344fc729400980de397c436878b017a0024729806f1cbe018472580ad022a393c0e68116822b01bc72f80091ca600ac01381151cd60b4473390c11cae371c46e9262822b01bc72f80091ca61e2c05684d4817b1e2c0378e5f00c2392c2c68e650012394c1688e67017a393407d8115039a053c7278615071a371c1a08e6b1cc219842298e63102a1f6c840816f1cb104560048e5300de397c08a8e5b05060c3c18a831d1cae3954735807b04623dda141c335001219a4729411580de397c0308e4b0012394c1c58115067639ac14188dd015a00244fc8e52867704540048e5300de397c056866113f20cd61688e67017a3934013802b005a01f473085330ba650d208ac2d11cce02f4726802d01b2045403e8e61032f174c30041158012394c0308e4b00be02b488387ab022a39ac18b90cd1ca904560378e5f015a1984140400985a2399c00483131caa0c6c735807b015a0c3472b83a100c2392c02f83191cb607643bb87e7032e20243cc80d9005a0454727843103b224e42fc4197817a39340378e5f0b82174c47d8e60822b00241898e5500f602b41868e5707420184725805f0632396c0ec87770fce0c6c73580d905a2399c05e8e4d00de397c08a858d1cca18541a090731cc2170447d411580120c3472b83a100c2392c18c8e5b03b20c4c72a807b066900261688e67017a393408a811300c2392c05680fb004e00ac018802d0f16002419d8e6b0cce0a0c29d829301b60e1c88481cd03b2393c72d8a890bfe065c11384288677398c6e3806f1cbe25e434540099b8e01bc72f80611c9616347328e6305a2399c3c580bd1c9a02b407d8031067600240e681d91c9e396c30a83411cc20e34735806f1cbe398c3c580311cd222ac40687bd1cad0e3629d9182868314cca66433b85a2399c05e8e4d006600b403e80031cc245b429985d309ea1d842fc84ff0fe6180c2a4400980be205c3bb9145070e1f7c00482930caa205219ac0ad01f61f62168c78b00de397c07d80611c960b440ed8593015a264488442d185a2394c0308e4b03b601bc72f8593015a0e1c4bc8e571cb20e8414b8dc71ca200fc8b68761097a45143ef8655278d0b463c582d0850702f47268033006201ec03e8e5505063982168c0611c96076c0378e5f0b2602b408bc8dd022d0a0e29a86a505a2065c27e4117a43a4fac25740bd80de397c0308e4b00be02b403c81d3017a394c08b8e5706760e8432a82831cce164c29587770fbe1e5a141c06f1cbe21b419a8e5b0056045c72b8283004e00b41d0834101b6018472581d300f2017c05680fb0ede1e3c1c68387085a0f8c0c585c115110e3603c80bd1ca6018472581d3022e395c1d0833b0caa02b44fc4335822e395c05e8e5300c2392c1c58334822f045c73580bd1ca6018472581d300f201bc72f80ad01f61e2c731851f1cb22ffc40b8e67070e0e2c48c8e5a8683045c73580611c96074c03c806f1cbe017c056851b0a6a14ec3bb8e611cce1f7c1a0433b822e39ac0308e4b03a601e40378e5f00be02b472b83a108ee1ddc3ef833b0a6a14ec7308e670683114c2c984a88677395c0308e4b017a))) (q (ReplayFast.packedGroup 6 0x8fe2448582846f1df4093422d8b3e51520b7ca9d02e1059e0f885fe82ab09bc0a48382829f1ab435d808a822b077c6868cdb020e493a058c7150e1a0ed2056c52103ba2022037c31d25c9018607684ae807303bc8f9402d889e4b0a008ccbb13ba3314666400f80a63042003c0071ca625e4007801080134ba442f92a6800f396400482ff1caa0c1472d83071cd6001c73182f91cae01bc7258dc7001e393c05d80b701ba10ec0168e51007e451c3ae87610f3e1fcc01c89192552399c7268609126645744a88ec2807300247348dc7000e03740168e51228e1d5c87483051cb602ec0638387073e0e5413f89530caa22f2016c00905f20a6c72b400f8012001c07b8e5705f6396c17b8e5505fa39ac17c8e53017601bc725800f1cbe00b43ab890b029e164c732838d1ccd00b600380f71cae002417c8e5311aa23e2007c00905f6396c17b8e5505fa39ac17c8e5311564152004c00701820024007854f2599003e007801181f2001a007c011001202e40378e4b000e03746e389031cc639ac290800f1cce394c72c89190ee1004600480b900de392c00380dd1b8e0e1c00890df1ca50046731800f90da397c6e385210a46399c735866f050500361af8382801301bc7258039052200e408a875f0f861d5c3ea910d00de392c0ed8e6703a63934006800f1ca602b40088e57000e4b3401683a7075a02c472f80091ca205540308e5482ab001c06e92af0cc21a3437486ef256239aa004c007259a01bc72580c1017e371c00481551cba41bc732868b071a39aa058c007259a01bc72581db1cce074c7268dc7050648241d8402d800e00e408a8757221a01bc72581d31c9a00340078e53015a004472b80dd018a371c004802d02ce395405888f882cf4ba410d92a8816308bc4884039801a003c72980ad0022395c0378e4b000e03746e3805d21da00e40028041007e205c72e8e51070e059a056c07b00f239547268061847e0fcc95386af1f8d003e006806f1c96001c06e80c51b8e0024016800f1ca208b408a87570eba4434874879f04f60e1c72c80611cae244472a80b1085e10f472781cd107e43c40d18079015902c66e3802d001e3944116800701ba031400681150eae43a413d8387221a018472b89111caa09f40378e4b01624aa487a81d31c99003e006806f1c96001c06e8dc700ba003c21781150eae1d740b7879f1c9e073441f880900f206ca0b7c43d1cb1003e0308e57001a01bc7258007018a371c01680b1001e074c0ed81cd1c9a399c72792cd022a1d5c3b090e90fe605bc72f88951cd61eb41c38429219a1a8a0b7c00700de392c0e68e4f259a076c73381d31c9a031c06080bf1b8e002411b8e5d02de1b2a11bc05908b200dc115827d0caa469a08ac00701ba21fa007c00f000d02c60378e4b000e03746e3807b00f202c472a8e4d27ce437a030c00d00de392c00380dd1b8e03dc72781cd21be39641c3843b002201ec03c889c802301bc725800701ee393c0e6800f81ba371c02e880922d500360378e4b000e03746e38e5b03b201843e0800701ba371c0378e4b1cb60764030800d00de392c72d81d91b8e017400380dd001e20243ab80111cba045401c803f1ca2059e11b8007018a030405f8dc700120a4c32a80371822116473091531cbd04560378e4b1cb607646e3805d000e037400790ec8023371c0208114801f396c0378e4b0006003c0088e51022a1d5c874832d10e2394a08ac00701ba21d2008c31f048e0a840038e5b001a045472792cd00f6395481d86551b8e004400380dd228e1d5c3ea88070f5e39ac3688e68822b371c03c8e4d000601bc72581d9000e0374004802d0862480c8a381a30eae06643e383e30821003672d8115001a394a0b1c615068100360b1800d00060e1c0378e4b03b2001c06e8dc725fa45b20b1c06f1c96076400380dd1b8e017440487571cc6058ca4b8e5c82c701bc72581d91b8e001c06e80c1017e002472c839707460554728803f2289055611b88e4822b01bc7258e5b03b2001c06e913f1b8d01be004802d02b623a40378e5f11ba045472b82f91b8e01bc72f8009005a056c476800701ba1d2208ac009005a056c08a88691cb504560378e5f001200b40ad88ed070e045472988dd000e03746e3830501ee393c0e7830a822b002401688bf02b501be0b38009005a056c4768387000e03740638dc700de395c07b8e4f02f60a641ce83a50732394c72d92db060a073c32a830a817b16842d18c4c80df001c18f816301f1001e13c8e5f022a001c29b89811ccd001e13c8e5f1b8e04540038e4b03b2396c05e802d03a63934040806903b6399c83a8330800f398c05e82791cbe01a403781551ca60be46e38009005a056c1c382b30eae43a4866827b05023954003865501064e4c8d380db1cc2397418b840f1cd50ace6e386c900dd04561598e55010602f413c8e5f00d201bc0aa8e5305f2371c1d0805d005a0454883807d1cc214c406d83171cd60b4432a888085a3055472988d313b10ace05e806f02aa394c17c8dc70742017403d9107022b371c08a806e8523073472740bd9cc62104733806f02aa394c17c83a11b8e0a4405e8e5b04f2397c03485230a3a39ac730808520e90a46004802d11da056a13cce6300de055472982f91b8e0e8428f88dd0e9105560aa831b1cd601bc73186ef0a46) (q (ReplayFast.packedGroup 6 0x33e09c8cda818309ac151405b80b603a42f489b70182484c4a740c1926a033c06080650b66254c0bc813b045117a649a85e78b724eb2074c97d13d9016e4be89ed00b626dc49a85b912a60464917898e80b726542d1805b01d24e7c38d926e81d34944444405b926a01941b78823023226442d881770b36016c484806700ca0ee41a780e880b724144118065023205c40f98067131224144be8935104626440328119136e05c40bb859b03e6183c4c5886d0bd2179c091805b118503a6489837280b7207c02d8435087210240744995927a49ba4c8c1190b72254a4c0c1d1040121b603480651bd6164c715482386de15a449a897d1322208c98d89b700ca2602411c90512fa24d44c8836f0ad20194013898b02f205dc43681f31046068c10c89af1c623ae45438818930326040bc49918b3649644c585b9253226da4c4d2390765260e4c18f06930b051c2c0871706fd260610c886c92fb24d44bcc5bd0e8925ae16383fc8caf015c32b49658aba412a4adc71907ea50ca49ec71f0e4222d218dc9510b6a16cc1ed90b9127a256c18d896b12ca25de6678685197d25ae1ed90b9213e0d1c92e94a9041e4d8c152495b92b625964a885b52279256e1ed89510b6642e45cf8b1f12a111f61ed847c8637004418d83470549254e032817692a3050494487a78e2e15fa18ac3150f4d250e06c842c928307cc8c5493f9816150c60b493d86c24a2249dd01d201e1a3c7e1431b85260c6c18686fc9273140c30c492f9b260abc615492b8102439a490c5bf124e3fea48cc5cf0a66314a488c081076e240c1a047f180f601e479746cf9eba3aec0d38f38819303248b784288a5b23843f886ce895b14b425646cf8a460bf437786ce865f148c197490b8b56160a483d0450b0123ee259899a8783021447d83c092071c642b2c5650ac600da47dc4671aa523e61e8844691db27f490248e9808606a496348e18a461bbc2a648df81ee10fc1a648dd8c3e079430b48d7a09236846bb859d1a91235606380c30bfd001e8b687d9007a001a469c5352269232e078894090a7020c42948c180f2457a22bc5890f2d0fc60f483f108ad218e06f8862917f178465048bd825606fa45dcb650b3e2d5a455c6850a862ba2376d02f0dda3f4a453cdbd1b8a19fc6da48a5884a531c689489d80f60bdc8834899901a43e47fc48958e2e157c2b083c72495224e38887150ce9221e29a9384910b16bca1d857e910716ac267463f8b6608fa15fc2bf0c7e0912440c11905e6021c0d9487f964228040bf8b1890fb07ac0ce487b810e224a330c2f701da1982425ce7d109521d60198023029521b600d802710d921c6679873690db052c0bb426584ae099401b486999d62c72344c6891a992196a228b3490c321847a986ed1edd218637886eb1ea90c1618283011f051e9e388871712b51e1e82e8a6487d346bc1f487970f0e1e9a42fc10f12bd216638a87110e2e4bdc7e390270ce9213e089819e90831c9c601483f825e04fc01b434ba9a20d2a070c1cb01c120ee0e58fa6904f03bc413483989d6537240bc1cd107d205603d945a9023148c8b9409b8c82026a04bc641012d203629293c0879b14044a342d5879a0b523fbc51f23ad1f9e33789428ca30f54a6f423d847a19423ecc03b20511f3618790e28f8f161c8d647c1834a3fa23dfc3c525e90cee0de833a83bf06dc0ef432f81da0cba3dec36916b51ee62d791288f6704ec4da47b186ce4f623d7c84f05491eb60798ef68f5703cc9f647a980aa42d2070c0e110f51e5e0e9943c8b6f083c22345278a4e140430488730b6e4542047c2d7011d127e029845b0a26127a3cac5d320ed1e4e18b86a524651e2e38794108f13077498f477d828a04cc96947758b3e424a10dc345043611223b8c4cf234e13323b5c55d12fd1d26318939b0ce60c6c364472b851e0912370d37b23aa15fa368c4810af91b2e2d792468d9314ec3714471823211c2351c5bb275d03a607490ec8d434784408903c8d230c6c152468b8a9e40ec1fb4689824206ba338cdbd1b8a1b046e1466980ee017406f93c887830f049b8813d2171198e04682e28cc301ec887459786a60dda2a7c319052514a60f4842a89ab188c99f44bd8a861be2257c13902f511f61108492887b011c23c876b012110eea60864a816302c433a441199a2103ea5f8cb4872b0c740f881c30a760e5421e43a78d0a33421cac47d074e070c21d84150b961044396840f0e320e54249c345089111f60e1843b03e214ec300806900ce07c418e8195085a0f14224920b1ac21bec8e8443d8c020654216443b863a07c40e1853b0852065430044118a7647443548c3c881f46a437d80f880db147c03643f3839a08021d3cde120e90e960348b78805b14a401643a3806a46dca7843a180ae474a1cfc403188d0e763238071276a11f21cccfe72216243a1cbc0ff0ef50e360e1804f03810e0e05f80c9045102261ea81410afe1c5c2af856101110e061ae8d5316bd0d06083819a83bf041c0ef819a867703cc19ac04f01410cc6344837e865b00d435682ce86571ad442c431387aa2a42185c5430de50be62af905085ab16f4395874285a3194c38a8382856718c4249429b86ba0f0409e8380852303d4152428384c6516213fc223240909ee5808aed0a862b1a13cc0850a664b82137c5e11af1) (ReplayFast.packedGroup 6 0xe9e1d38a818e5a0a341e18369044a007414f89e50b721c4c15187a902f504be0978a8094571cc451583a687031cb414683c906d227741c04a97890220fa515ca2714562a0614f828d0e5a00741e4836910620a8c13280b1069a09fe544827e81631cb40584a2b9456289c097c29f051a1cb400e83c90b7220c4151812f06d20f1c132940902f641ac058c30f062202c21b4c369215904be2ae935b025e1ea2515ca2b0e6200445138a811ace289c10c83c90b7205ec08c813b245e34da540c6831ac61a0c10c83c90b7205ec08c813b245e34ca4a5c21f0786110c20e841b1296112251dc2f90d95252e1a2894b01b528ae51d8a2a929712d44a58863285528ee2528731016a0e9a515ca270e620e9c45ec3c904320a34396801d053e16e40bd8179054604dc0958159118625b401b91251ac219d411c831d117a12d48f180db0c3a06545444a27886e3662500c13b0b663f7205ac28d0e5a085c1e2883105460cf44f287130c7641ec05a8137038d27961e28831066e0a344f289e8917b0a3400e829f10620a8c8d8830f0f9a44c41a69403117a0992405c4150786202a4fec5a11acd279e00e89dd13cd27ee1ae83bd13b604141dc49e98e5a19d44f48d6093db35848fd905093d312d437149e793be055c01b49e5803a1cb414688310cea0cdc1a286d913ca107406d49e5803a0a941d9834502b2036a4efc28504b20a8a4eec2690535276e1e392848927089c2494243848631d24ecc46d0a864a924ebc0d11261274e1ed89aa939f0d7c1e7928a939b0224668441186c62732044cbaf1386022465f841106362cdc35a948315811046390949116cd0226208839f139e2ebc60d8c47146e24dc823859b086a46bc04481a5264a2cda4e8d4a3145509d613a8c88939f26fc5d9441188224e944e149cd84322dac30d4411975e27344518411208d27365d78c1b197e324c4e68c46813b02740e149cda23a0c1a4e2c8950afd270e668899f874e267a4dfcead19250e9e65f83a7199d26f624d846a93731b6436d80da873f26e41cf8b929377511c39c439f93720e7c60249b99836100c5d749b78aba346a4dacb31135f520c55c49ad995a484c64c49a78b5e02224d1c46d023252ca18dc1410635268620491272369267e5cf8736933b07ec9e986f1087123be0a088ee932f071c02982ee932b49dc2bf8561041518462f0861084bb097441a4991850e4e5a4c7c835050e52ba242c48518311a46188869085f31c4c17c498b83d24fc2451c5af114526265408ca4927b0d1449e490781ea029200dc01b120d214e00d88529257006c495491180362442481c01b1205159600d85648783006c1e047a980361ea244ac01b1129099600d8264907f006c41f48a5803622923bec01b0ef925f600d91748113006c0444279803609e24b6c01b25a50e0600d8380801f006c00748e5803623924a9c01b24e101be00d806e92a3006ca69494f80362f1249ec01b22ed24d600d93209263006c64a492d803645a2491c01b26e1247600d90c08a17006c285419180360642489c01b1821034600d80d09213006c54b490580362d2a471c01b15d5230e00d8b0e878f006c1e348b58036531a454c01b26bd226e00d93668edb006c3b6488980364b8a43bc01b137921b600d9218843b006c10e4863803641d2423c01b20c5036e00d80da806f006c01b48358036411240fc35f07aa4a2a321cccd190203a43218cb28297136c0a5936e8c87150c80f45b1981a30622cbc24f087512166098685182d0fa6200890c8723495439b430786b2100c39091e123720fa41c842758b3e325a121cdc1190d052e86986eb0a1104c63ba8c9c81d332441218cbc81a7006c2b292b3006d0306096806980362b0a033c01b04b20f1c31e890280cb12142be405b8036050c098401b80b648ec00d4029860e218a013c44d08f1006e01388b500b60cf443b83db00ce0a8c00d826b1136091c18f82dd055200a408c83770b2e0d4447192a1118500a602d83db00ce0a8c00d826b10da034a00dc027116a016c1a389e7067a0f6c03382a3048e01a400d8029138a09d4032859b126203a441a896d0aa615cc08c881306fe1cf44e94065804e4eb4498402780b6190c01383d112a2211c4db93ad1112244a013c027116a016c033801b00520cf41ed82750545009e32188b50182016c034806700ca009c00d834707b6487c4a98847087e085c0a585b10766207c9cd892d1152248c3418f0a8183016c03383d10181190e45a890500b60f442cd80670546190c90d893d2499190e321937313ad190e135805b068e24744848643123b1a0434289d0922722d402d8067068e0a8c496824704d62b4448e490d87a24d0a484c05b068e09ac4df4905926a16e406948b580b6019c7e648898b462432436c05b00ca08940b84209828e1e9c9254203841202ac101484780b6019499745e7828e160a02dc05b0792179c49a481f80d216cc79446438d0626ea2f3c6430bce207c423896d0e4249349d648478b664eb2321c05b07aa263c2f3864301a6016c1f080650b7208640b9811923724c9444d48358b7a262a321c5e70c8620d402d83d522822222321c64324a6179a411c0ab22d9190e2f3881f108e016c1ea91411135179e2f38642903f0f8402d4643916a26dc02d83e12426230a2f4c6430ae103a62d9814112a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c5598b2d173a16c4859829b11b62a0c9d288e327ba168c3418cac91b70d4446d429b8e622cb400d8b9d06a2274414d90db0d061ac4647440fa08e103a471cc8b0d06323a207c1b30036519c5d341b383661ae420744998daa036a207c01b03661cc435a899e83672d2c00d873116be267c0d98ba104d6238a0d9cb4b0932302c5af87311696006c4cf86b703661c8420787388933126400d8b4b16be1cc44cf8b9f131d126600d801d16962d7c398899f0d6e30145cf8ba9151e2eac5c98a0d173630441938739011a10042cd82f905be126424382a9055e24c45c541b397522a3c5d58a0d173606cc5d14c11951e2eac9678b9291c700744718afa908f051c69182090afe15844234b6b87b62daa606ccb1208e168464e4c059696006c3988b5f133e18cc5d0cb5f16963014390801b0e62267c4c7c7390b360be459b8b4b00361cc45af899f090e1264318898f1a3506ce0468543244e4a9426884db08da2e84939855d0bb604640be81b296bf1ac45af4c0580362eba3bec77d24ed2d7e5af8b4b180a302e00e89a6980b32fc00d8c05175d2ffe36a86fc96bf006c398808916962d7c5ff8cbf214230165609483166d2ffe00d9034931f0074387898e978b09ac1894677a4262f6a319c01d0c6619dc862848706c204d25d9c01b15c92de613593a896d704ec0b7c21702dd29a65348d8496cf07ac2ff4b61a16210b25a8d043048e2d425afc01b17651c26090870922712d465a88afa96b715c42bb855302422c2a5a8c46d29dd2c3606a841916192d2e4df8b34882308cc09c8410966b006c4dd4a7f884a215c107842d0dae29fa263ccbf1996131c5604b21a08e2fc20b6c16b02da110a55ec68315792c76063834c961f0c441524a9d891e16ac17c463596661a0c598463384d618ca17cc01d0c6a2c842be40b5848e18d200dcb0f016a22cc58e8683161e02d400d84872136331a00dc0b5153a2c3c58e8683198e1aac00e872d0c620a34a5a82f920a215f49cd92b121621ec401184b701b6006c188816d10612c7658780b511662c72590c55f0ac2096a58fc5b3099d2c7654e8cce96331dd45b04b0f816a1aac5878b190d06350454e80b5163e324a587cb1d16321a0c5878b7b248235ba587ca9d016a0074396828d296a4e6c95890b10a72036c1888b0e963f52d4396828d273614e4a1f801d216e449258ec6ab01692c6654e8d4b153a46e46bc4b0f879220c212dc26d04b600da580cafb0d56187c580861a8c6b194c389857c8c67007432982d10c6618d409a4b0190d61d2254ec6b101692a6641f90c2952f17d430d4a818b46337a4abced51c8e3c444ab8f4294a3123ca5c4a4f878a10740ac83b292e325c469840bd817a316c2cf8c50918728fc0bb429b995a28c464591bb166109ce139829a816b293c46180b513da32fa527c0b511861a044f68cc694774d6405280a7099250a4011896094574d6426749ed8b72133426791a70a6e185a4f2ccf71b4d25f68dc8a509297458c8fd84c89187252c4618d9892ef16cc93b8a972501230e4a588c30e3a42f46b44909890224224a5c681118702d46b792131b3922f66b785a116f61ce2449c41526592196112917a8f9b16cc2664787949e32ba3bec55d0b334fdc08385da8843299c57a808d19fd097636a867282ab055412e441f8922133a1d3c4a70b31052620f842101b504d60a48134851318ec144433f8e261df42bf42898e2618e441f857e847b10d40f9861e816b02d4144823d074e311a11ec0b505120cfc11e421d843a187a242c6d5096a19ea1ebc59b20850cfe855801d079216e424284cd106212d41a4887728310a261e183d6847b0e9c62380b5090a0f24146829f051220c4151831f067e091c11e8a29155e198c3598c4a874f02d41d384848bd32d949098b76890b0f24146872d003a4494a7283b3112614e40ac897d10610e9e1e48401217e20c211ec72d003a08f4354808a847b1f342148159077205c409b88c2827f07c406d40b594561a1405a812f8d0236ea05ac13f047a068c05a8a2b0e620e9c1e4828d0e5a0da400e812f10ca0d744ee896d13d904fe09f8a9d016904fe11e81a3016a28ac342813f025e327209fc23d14561a1405a81a3051a1cb400e83c906d204bc8aa8c8f0b5e0be4861857d027e25b482884591ac108f611e80b514561a143988a81193a417c84e859b094a219405a880b14561a1454c8731003a252c45184850bd2522a11ec0b514561a1411e8a55117a327211ec0b5047a22f451d91b9291508f605a8a2b0d0a04bc3c340b594561a0434280b51ada484c6cd41b58a760c4406d40b592ee02d4396801d051a0a7c1e4836910620a8c05883c704ca08f4835834d018627942d981b5099e15e43d449e594561a145808d5f16e64554696423d853e007439683c9051a0da41518265078e279438a823d274e12d42644b0194561a145808d1923762d82580ca2b0d0a1cc446b92508bd30d4c2a985e895d72dcc9098b60959b15646bf40b594561a1453b872d051a0f241b4801d053e0a8c1328831016202d4a01906b29762b3205ac72d051a0f241b4801d053e0a8c1e380b4959b28ac396828d053e1cc434288d707920da400e82a304ca0f1c5664ac9844601ba561d1fb099504d609a8036945736cc3418a2b1b552aee20a8442945728ac5138a9d8e62) (ReplayFast.packedGroup 6 0x2f4242842b08de12be3408daf11b62df2237c0bd090a10ac6d5846f16fd121600d8bf50d022fe223ad389285110ae05e83250d620fa61f48681084f50dc69c43e99a82168c6ce434b97ca168c5e44349817a006c19fc3db06250c9600d80bd16910c4e1a38233854e0a9436f8319088107a61f881e9250e0dfa098c147138902f604480bd166a166c359801d02620cfc00d94b9027625fc248870f106a0a1c24286750dae142c0b992ab29d108762c192fb132906160a3898506fe050e24884811209016e0a1826904b2016a05ec131017a022400e8b350b3642ac10e84b5099902f63588131046606141a481f30626022c00d80bd064a10d21a4c59b07aa12ba11ecbed0b462f42119c6b10466006c11e414386fa0e140a18904847b1ce48238701047a2fd202dc05b120a0dfa192c49906490c4e9d28130847b2f049998bd0846704c4044801d047a08cc189836106c609a401b832188fe12cc264423d8d6e0616098808b003606143989047108a22ec4b89483286d061658b8b91030a4442109c213152d04c63588089069608f4098801b145227fc50f8a7327aa0d24511423d86420d2c098808900360fa459a83490b3608f400d801d134e05a48dc80cc87d30d2c098808900360d241a58089064242ac3018655059a0fa42cd86b3145630246358aaf18de1da431282af05be3aa434a80f10a590fa6044832121560b341a5813118122abc63782af07aa16e47d94321869604c4044801b06420d261ea842686430d2c098808900360d24190842b07d211d2215c32106920d2c0988089003610ac1f4c31f07d10c861a4834b0caa1ba400d8321208e195424c90a31a620c1c6174499880605a42d18c2e88eb10cc21c840303f630ba190c01b08ea0c8419290a317d90c960b485a317d90c8639c870328c223245fa88c715462e445f68321064a0abc97c81fb0c1e5034297878888eb006c215d4a517d90d261a581310112006c05e834907d30f541f44349817a0d24114c3d5045102f65cc8721017a1ce2213c01d06be41fc66d83932122041c36b828b29ae0f1a1f4c01d054e05042d98229054a096413481770dfa030c41a815b021e199a114c1410b6605ec0bb81e104510e4e1af907f072614a4848439386be41fc91983f6871f0504450434b8262215c1e7948503c60d1c00e847d054a0a2c5ff80da84bb1c840d9c8bb0e7104c6358838f141602243598131071e06cc1c987210e72166c00d85e91bba49f446e825d215607cc08c842b110606bc240857902fa3ba41a585db10fe21a411e439380362c5a0d9c38f011204c40d985e8871f0e3c1f48a67290627fa1c7c3e902621acc1a886550dd2022423786871006200482383750f02166c08c811b023e0dcc93b825d071e092457a425da4ee377493e88dd138e4614213870f0e2609721c7c35106e61c841c98d991b5e272c67f8d8524261d2c26d838f0c5a2014349446f86a21c84207d04706ea166c08c83730c8a1c2c2a8857e87d3006c5fa801b1546006c0448131049e0de41b981190e0e1934236890b055b2fb49098bde852f2f8c113d21317a906ce1a3801d0b56377446e90ab0dfa089c24c413183662d5c0d9801b02622844522948313e904c60d98d3903661acc32a8089003604c414b948315ad0a5ea6c8a9317622e545e588b1115e093c046927b05c6410c190832525aa0aa4156831f0b3611d42378a2b257239c46e88dd7052e313a098c1b3068e0fa43d2813087d3091c168c3db054d06ce0d986b300360b441f490470b3e2d721f4c3e90d6606cc5c19405168d0fa60d988bb16fa191ca7742d1960e2c441168b0a836706cc359801b05a21e940d989ff049e299a168ca0f142a2864a3989f283674504090801b28ae167ca4c8bd4830b2a8c1278bf48263006c5e840898e6206cc20780110d7206cc20780890e6200445e2840f05a21a0c55e840f0366022466485b10e620044135813118864f540c28930826302240d98731081e004486286330e2a238c4d4813085a306cc207898f0e6200440448cc319822ae42638c7d05a216c4398801104d60f5483f893106b24f5497c83e918810b461358cad0a8634241ea92a509a2136c83f846d194e246c16887130b31131e20781b30e621adc008440f8d62131a04bc7390e3e1c845eb4089812e006c398899f0d72022420788a31359103e04481b3012e18d42d8840f0d06236c664440f811226d40d98097131e18d42d8872100361cc44cf8cc1157231f439c8d1b0b36157417c840f194d26b60d980970b6226b43418c0c936b025c00d87310d6e267a46dc3512682154468d40978d6a025a263c1b3098e331a04bc6b1012e131e3408cbe812f06cc00d86b1012d103e26d846d28d90226044840f0d06333a207c1b3198d022635a81b3011218d459886810d622cba044c0890366103c471859f19321a0c64e440f83661ac4a4686b1098e022204bcba7136a32da044c1b30112519c59840898366022482385b08113022420780970d6232fa207c1b30036519c5d38c8b228228c214dd04717ed022614d840f01122ca42cf8b2a8113166c0d980890b6224c41a888e321b6263c84e89d10d062af466488db188527466608ab911b631024c7ca310d0628ca044c01b0e621ac40444931982e1a0c60a45b180362e9c3418baa853706cc00d87310112)) (q (ReplayFast.packedGroup 6 0x11bc5c3422393a21a0ca28411d848a088c3428683023a0064044846f00361cc454e8883280e29845f7846d09124c9468d8cfb0aa215746c189e514c6415a122c019011204742d582230d0a2a7420f801b0f9a12d45fa801d011216ac144846f1a361c3c41a87a5050e091c33a8f2b272d088e1228019023a11bc0448a9d04462642122c11d0112006454e846f0b56107c441848108da006c00e87cd0246088e1a8801b08de022454e8acb1a3615443d2870b0c8a36ca091c5ab05122b2c5fd8bf10c4a4b54123824f153e048c1ba8633069e088c54c83b1057a0912111c5b11069048e08c837126ae271a08ec11d02461a0c6a0868300320224542897d08da517a091c01b08de2b2c08e8123044645045378a6b06a2495c39c422388de352a091c08900322a14236801b08de2f34a2f8a1a823b0a64399859b04ae14bc35c80890d6e089c05386550032006c12489a906a2088c2cf89f714a620cc41b83750232048c2b6811d12521c2c512862f0c5a2684967424981122a1423684cd0d6e1ae432a945f0492088e04484cd096a007499281190f4a24a4123861f11ba07cc11180db05160a8418f843918b10926237801b115e22c45e58bb115260234a3692a509b21bac378854705c60b7ca6c824d04920aac73892b91ba21f9c6ef42998112006400d8a8508da0a64823855a853314bc00d86551339095e29786b901121adc3208655003211bc00d868710062a142368257149246e452a4257a9b2517c5e689671a8625a466c8ad3264a1e94a36811f049213643a5422784da0aca05ad0470b31006604480191166089c00c80b50d0a02245b78b1f0f9a2d7424494530b422cfc75985df0bc20d0c5b44227803202244598227003202d4342868308de022400d87311b222fbc46d9047264a33ec2cd8119163e49dc23689e5101d089e11380890032123c3188653048e0f5c17c42278036022400c80b50d0a272c05a86850532296414c859b0036022400c80b50d0a095c113829b8b42166c26789c513b2338212bcbe319de364c992811924ee35f426784db1ab611b42ac850d03521732113c2990b36006c0448019016a1a142d082270536007412b84cf1aca33846a8846d29910a6e00c80b50d0a022400e87cd0a52133c2598d6519c2317423690a30806203c2008c2509b625446a842998036022400c80b50d0a450c3c48299067a0d14052904717c62a6c5dc808d0a8616cc76842998d0a11bc044801b208e2f8c5dc85430b661f341ed86ed0fce0a9200cc0b500321a1400d829b0d6e0a6214dc0190dfa26b400c80b501121b444ca4299a8622d3a13ec48b099d006600c86b71001006605a86830036200400c827d0e420d4439c8a470b46436c52d427d9792285c1a587088033200405a868301121ae414d8351208e166c51586d10ed234ac4aa8a4312b23354567808d0f4a4c9412380490492046c57d846d28da4a9426c86f10a8e006416f92b921aa0aac6eb8ac504fa0a646e84769a1b62932368c6b90b42168c2cd88431482334c4ec84ce8ab728448498a12853702d4400868312e104062969046816b02240808769091e02d4237855b011102d605a808902021da424788e3053502d608087690112123c57d824708de006c05a90428ab740fc267410188de2bac080846f13221b4482341018112228408084890ab5238e2cd84ce8ab72c7c0444257867a25dc12b82d08203228447189d308de411c2cd83510e424c9408c87a524ee094412586450e16261c08c810124ee0d44390865508de156a4c3c5a11599156e6b88ce3130e355426d855b2442434c8da83031ce1274e237801b17d211bc00d867691c711bc00d88e293a329ac3408a648537006c23794670535272e46d8296938b429457440b5891e02d445149b5864e198a4d6c01b1d9d26a6508859f14252676823870924a22f0a498c931132b281c5a649318b46529a3b4c46f00361da44988b148ed311bc00d87692092411a4c8c01b17e21a045fb40b5a08e0d442cd80b506e5263e215904692e3006c5e88a1f02421c2491785a317a51c265ad81210e1211b4917824715f62f5a498cb53260a2dca3b4cbe90ed22f3246dd0470b36236a494c2252a01238e43f8b2091b7282411f48c98232242a463c33d13a5228e5f485a117b52006237852d11421a1400d904710012286237852d0dbd1b46368868110fd1e26342801b0f1121fe4fe8d948ae324a42b84869a9122f1a402cd370b3e359a400cbe3178e2c448dd8a148f131ce43908be3172e267450a4769a376286a37ec46f003614b436f868523d91b7e2378bb28da335b42d08d9a8d2705ec08281788c6b00743878d4f106918ce1ba908906a22e322d8c2bd132112be14384ae8a5f11bc59a852f1a961a1469c459980362f343428bc68a5f006c2cf88bb17be450452b452da0921a14213452989222c7a263c49100aa160a257c835090b16cc2bf85b30da220fa23ac68110a911be35a80bc8777168c1dd442b92e2168c56d43e9899a133c25984a28693239496d84c8864b346c5b7421d8e721c04390871d29da2eec9998bee817b1ac41a48089162602f423a848506920fa404583250b361acc10e84af08562be210ec14704390fa61a480bd01120c9458983e8885736aca418b7e869302f41a489ed01110d263588089017a10ac23a83490452) (q (ReplayFast.packedGroup 6 0x167c6b4448baa063352237c26b07aa0aac15386b9017e032c1a6442d8aba2f849fc441f8e3e0402201c0b107790fb60588b48861b0c3414943df81de43621ebc2bd272d0ef644b873481830d7c06043b181ca23a21d3c0f111c10e9638f8840811f037c04742f981de0be2102c0ef040901b6073806c830b184c0c243a38c26211a1d0d31312ed0e7618788de862b0fbc18a438f8752217a1c0c55f10b90dc602e92b8869700fc1ce43338a7623fa18dc021074503b607688f68073074401c430781e651e217cc51f23b108160e8820485d704e40b7429b879e2de418d42998b7212cc13bc47f099508a6145833305390846235870f0cf1057e8b18057094502c6058828302fd02c600c8731016218c4135891b0d6211b435b88d907aa4ea483f94e1070a046413b914908b24ffc9cd86bf0516057c858842d121a110418f89270421057e9ff86bf02321ac400c815f0e92185c0b58b0084231bd4108415f845215dc39a82110e421bd40af8b9484ef0f5491f826b11b21ac41538277017e032c4754249869a0a9a058c0b102fe1cb41ae828d077e0ee412483bd02ba215a124c24902fd09f61ea8a7f295108a63989327173902c600c80b107aa08a4396835d051a0ed41dc8299077a0c6c20d81611ff620149428247051a006413e81b313d10a66124822884fb00644028ee114b9084639a87010e4215cc5e640b1816208a4396835d051a0efc1da840104924a14405831b048e26fc108424986ba1cb41df828d076a0ee40f6824904cf41fc897829c84930efc396828d06ba0ed412480c981960322124c3bf217209641ae872d051a0ed41dc81ed06d227742528381078e25b448884632486466433e422981620876398899e8423006456887350e061c7c6128ad925f235920afc327152504c63098130826b04d41e38384801b0d7c8e983a104d20032058c01902be05fc396835d051a0a7c1df83b5077207b44ee836913be20c401b907d0162237c1f689e9077a1c4c0b08211124a3fea108c085010223b20d9c6210e2a0f7c325403187aa2414018415f8366184c0a388950afe166c0af41b3863616cc1ea814102ee06cc4d39275260d06ce0a083d50b6605dc0d981e104520e0c07b8831054a14a458f87cd26f60e941d8417f8032048a0afc0190e75048ea2387368203006439b40b584ce025e19e82a68113273c0454019803604043418123003202245e491b917ad0226044809700322c4c05a40978032040434181230036057c1a5809682bf006c00c812302fe057c11e821082bf0224175817e803305fc0448a5102be0062108c01b0e72494478e8b51178505fe091810100361a145fa41738bbe3aca091c7210e720844044817f003252e4248801d12fe20d4389870f08da048c8cd876b02e6040434186850492364414386750d7e0872124c5a11aca3384a648d50843b2dbc6c98cef1afa1e9482d824705524e5a0bfc7210e72084404481410c7e0e3c091817302021a1400e83d5030a4d3c52c829b1b26356c6778d7d2142156482b817f185505ce1088089003600742d589a7003204ec10c81728423048c08086851a72411c09181010b3e1a146b4416f87b605ba0d9c3d502f5048e09181b30111048e091898e8367123c55a82f882bf16cc0a0926a824702241838019153a006c0af81190e424c940d9410188de006c0918289020208741088721024611bc044827d12fe15445758351208e21fc385864506e5040610e8211024611bc044801d07aa0614080421d81120844528827c8423048c044801b0032084412485b302820c6c114935d01864dec2bf4031924600c40344211803a02241558018824711bc00d821102462f348dc8bda8247006c237821d01120064108829913222c5400e813b1216430c23684910902048c31a4299843a006400d846f042202245ed801b053246e45e6429982762752108c0890b72006c10e8019043209f409d817382e61b840f7821084fb11bc6a5846f208e167c6bc42278b7209f20afc2190b7205cc0bd92ab02bd087604485b90036087409c821903824aac9ae421d860e0a6404485b908de006c00e89a707aa02d410e84cf099a1dc424683a501b2031c945834d0f5d087605a846f044e006c10e91b91a7a2012183c08905d70074155c26b04ee0f541be412f825e36ca14cc0890b72006c12b42898cee2fa213bc71506c20d8c454891a849b0bac95142279ace1a046b640b58032022411380b4829b05e4349895e816b006412680b5011216e4342801b04ae195469c868501120f5400d814d10d2167c62e8307184a0d7c40f907f21222b6495593df04bb07cc0bc414d829a1d4205ac46f049a02242dc801b1596006412b80b481830f540608cda84af0f54112890d242a07b490f40b581120f54237801d016a201412e85991a86315413b8ad327aa095c60f427787aa098c40f82a3183e09dc8f0425d81120f5432a846f003600742cf8bdb1ae2317c1838c2704af336c83f812d048e0f1c96a84b30bc502d623780890036095c05a814da45e424c08c846d02ee132c0a683a684af411c5ed424d8032022437e82278c6200741ea8227123648fc2418904849311bc82486de848b09a409e922c823b0f5419e8263054d00660448019048a047454e801b150a11b412e8b090eea2c2a122c11d048a1a145be4245823a) (ReplayFast.packedGroup 6 0xdc13e8295089109f61dc94a10e1a21e2111c3cf023a42e40b584490c7a02f408e802f079e42e40b0859b27660a6c08c945906ba0cdc1a282950772293c3c5871b01b612c4278846b08da2e0400d8734823b083c175811c841f0f3c13e8312823b0f3c08e8669023a02f427083cf06fe0e141228031006a083c22084b70c3d083e2cd811d053602f427082ab079e0dfc388873f0e2e0e14123934f048a00c431e8033063e0cdc1a2829525ba1ab431681f3041e059492f843f0e02036c2fb84b109e24e2c353846b0d7e11b411186930716183c5f54223a88e1cd41118cfb0cc60d2445586f6869315c4569411d848a1384018863d006a02f4155829b079e0474131837b08fa0d2422084490b4605ac1e884610d010d2623e8337052a0d24249820f0db7036c273c4b109990d264f88119006600d42cd816d0802156c2d180d309ce1cbc1a444e78c7a12cc33c84e70e3611b45c0876b0ed1047608e824509c200c401a83cf08fa1b6c19b8cdd0ee2124c10780db048a138401883cf09e21a9c36c84ec8ee30f3c12284e10062340c38b81190b3605b4200855b03d24a6c1e78d030e221cfc3b887899b1e35ec6d28a791a5230ea3b8c29b017a138415586db066e0f3c1228031288e1da427684b3099211b43b5c7350d0a15dc69c46338e2a1c4425986730e7a18cc14a844087670a541d94769987229dc6c68e8918011b6e1e782a6896f168c38a87110966266ca6d873d0db60a5425b475188b613223a4cdc31a223534a028db48e671a4c33890308e13096405e89db11ca2b0a353c63d0d4d1c0e3608daa8e034cac2eb433b8676146237ec59b137513566878db11b7213546a446ed88e63522370c67f0d0a29b43318af68dbf19fc3428dbc8da31b4436a867f14d11b566c385e11add1b466ce867f1b311b3e259846514f91a4e6d28d8f0bc235ea343d3930d03116c262465d9b86434c6da417582ea321a179c6af05e50fb61f68bfc89432eac2508b9a89db0df41518361052502f627680bc826304c424d465b82723f72329cccd1902150c65944ed842e04e431644e784221a6c33d40bd853602f225bd11508810bfe83c82fe8943150c5d1433ba1ee446a179c44108920cec18a82f287b31aac4e643d3810a13b401843d181a2425c353806f08910bb6387846a84af23448a280df1d6d08d611a865b0cba3fb211acf8f0cb23e6a05ec235250a0f3c83f80bd0d560bb44e64235817a1aa412c826b048a0f3c05e823513560a941e885bf124e0f4c12b84e10442083c01884410c7a0c642a780db137212dc27886730d5a1c3c4de43d3879e09641e8826b10620f621e8d3b3282e187a11ac26b079e0a5411a83d107a60894107843f124e139c1bd815d0942260c10e8bac894309ac33b83d9802209d21e9c3d122520f3c1e8817b0886053408c8235124e09d400d865287a309ac11a831f04c6091c05e85bf299e1ab4486862d09360dec0b083d1066e0a541a2826304b209141e78abb149e0ee43c594a1212e1c3443c803101b613c423582ffa5be1a9a11ad0f7068a098c12c826b048a0f3c05e93b3282e0bfc39f874509c21c3c388870d00620dfc0b5816d07a608d4356849a846b112c346846b097e472c96f851b0d4e4a9c2eb862f07b238cc11a80eb00e50f66a5b83d8846b40848158f6b1e8208d476943d388020f4a1ecc7570fc2138c7f843d389a213cc278924901a2306c51b8e8919550f4610e8a351902198c55f42ed87a64dda118c057094102f61e8823105da08c41ec83d106f64a2ca48885702d61d144938275017a334231ad12107a20d1c152831910ae083c23e812d106213841e380db096e1b54a3d43d987a20dfc38883d90c5a083c11285bf09cd18b61e8862d0885139e85c84e687173f6c784838b1f2d08c61188cca89cf445c0bb4493829a110a1f6ca71186e3a246c44275879e3fea12bc3d1135623e42df814c846308c41e8827523ea124c12b859b07d9124e1e891f500321cc44939448883b45bc1af890284eb09ac1e8823100321cc413a8225124109d6118824707a2006420e8ffb1dc209d220ec26304b209a4118801907a21cc42df89ab121a43dc316908f025a107431a861b1cf63fca20ec3d10e6216fc4d58337092608741e887310b7e243420e86bd2692146449184e701b508c621782308cef1cb489242e585ca2eda334c37f02f605dc1b1820f02b5194e4938c9f2176324231ac95308b609842504633863a2d82317ccab117e32d2316c37f071e05c2310d401199d187e152854f0881185e07382068c274fbc6f845e39fee3fbc3478fb084df09bc6d145b18e2a11aa2b6cba70cfe2e92118c23105fe3342198c5730aa635ea17fd04f0b76095a118ccd107a21d14a498a37282e08c2137c26f1b1908c636e823116b20f4439f87111a060dfc0b5816108923d8471b8f0d21ee039c0e68ebf2322081a118c6dd07a20cc4857835f20fe05ac0b0816d08924ff487b82952246333ca0090011e1a3e6c7db8f611c6e3afc0e6823105fe19a401d91f90a3612fc7f6433187a2333c198856d0dba0f440f4873f0e22340c1bf816b089243dc367940115fd168e06c91008adb0f442ad833182da0cc22adc1f11286059a2a3d2fb15121872216c55d085a116c2ed452fa6da1cd2294c24726d1136e44b873689b316fc7ca448d9a72)))) (q (q (ReplayFast.packedGroup 6 0x3441798283011204d4212823d06162f9c02289b1109248944804283a7760a9a022c37d069e0a0c1b082cf070a04f408c804507660f441a48922876719c436e83ad956e3f12022cf7d1d8a38f47df85770ae6011406f822f08a2155c1b8430b847a02245f3813501a20df438b8385027a04b421286ad0616029c2fb8693202e3b1c4228d11011a29e211ec13505e6022423780d106fa0d3c38b8385027a04b408c817f0d5a0c2c053884f075a0ecc11e852d264d0ece2128f7d1e7a3b1471e804500e21d5c3c0842129fe48bc2bb8ed90f2e11cc7718bb4875b02244dd823d093221321c0c6b113990cc6354817e85e733441ec817e81a30df41c2813d025a046409a859b02d60d841a78717011226ec5f382f3053a1ab4068828285e702245f38425014e0bcc1c0830b06620a0a1c0c6930bee3b1c19dcf63034e29e2185d3f7010a13cc01842ff98624be4579428385062b52179c3eb185a28847e58c068367007449d4135811210940a093a906fe096438b836305e651045f382ff026a0e040d99487109e0c0634985f71e7e3bb476381a914f106ce1c081b327ee13bc48f42ff8706212a179c141275209ac39882450b662732097c12f114d0b76428847517cd0aae26482a309660a4a14dc0d502da1eba141cd4525f23082122c7a706fd08864cf864283d3334465f8cc7223a2eba0d9c03309e64fda0b6c0d501860d3208ec19b1a25040625f8c8505fd034620985728113022443280bc81130f3c068810122de207c0608035011207a495040898536040476480bd13e20344044881f079e45bc060907f19b62c34019835f2122066c08e8247036605b400c874883d3530c84a82a483670f3c31a831282db06cc06881010112207c1e780bd22de030483f8cdb161a00cc1af90910336047476489f1053607a483f824702d907a61e78f4d03d1083e3278db483d306cc0808ec901a2207c1e780bd22de0224060907f19b62c34019835f2122066c08e829b048e1d220d9c1011d92034440f83cf048a45bc04480c120fe2c34019835f2122066c14d80350e6202c4397841d03d206cc21341e981a2100a0b6c67102da0b746cb830b19f905b66df8ee11b610476275833a82030f3c08092cb28b242e41ae93b3025a0474107816d003a229c1a3925d29520a940b583ad0e1105b608084a505060914a2c8259079e42e4096816d053a034410793b3023a0a6c123835d259607a43388220853b20e43b1803684430bcc26a420f86ba02f41e7828d053e083c4f394a083d30d1c92e81e9295105b61e78101217204b405e93b306ba1294a2c8283070e0a6c0cf85f7023a1a4c11086b3068e4974a54863514760a940b5815d075a05b44ab4221820202f49d9811d25960914110801d00620a7c453422182024ecc08e86930bee03441e7820f0dba19c47ff420f817a4ecc1ae83cf21720a6c396828d053e27ec1dc834902c23fea08ec10101a20a6c058801b023907a6152816b075a3fec0b6c3490e1104765bd82208203040419e8263053904060f4820f01a202f427082ab048a00c408e865b02da20e414d92910602091c0808dc50ce2229c179430183d20f3c14e833709d90a760f484e1048a00c401a816d0aca047432d8033079e0a742a783b285e71bcc16e827b186236a45b88dac8203225c08042dd9dc2193c680929508e634ea0f4c24509c200c405e811d0cb605b441c82ab05360fa20b6c20f017a0474948829b09c20aac122803101a205b412381e905ba0bae6e28dc31b6a1b7c77042dd8032088ea23822188561cd20f4c4b30162132c6e18a2f1b6905b608e824509c200c401a80bd079e0f440b6854f053a10fc249416d9a060f3c1c2816d067a1aec179416d817a0344107824509c200c408e83d125220a6c155865b02da0064453416d8bee00d416786dd0066067c0b688d708561a4c33887f11f0219743798fd120363d14724851d0602075401f88d082db17dc36e83bd0e65047612284e1006200d405e83cf04421594175811d0ab607a411185dc823b083c05e85bd09c20aac068811d04c60bac1228031044220e42cd82471376371401a856500660f3c0b6867107660c7c37a86f719f609ec3708543125e0b721d9c8f90b6e497c380416d817a13841228031041e0f3c0b6863306fd04762708245006200d405e820f01a20f3c1c28d03023a05b2111c4610ea1088605e85bd0b360bac4dd8788823b168ca1f88fb0a9e0a8a068c0bd079e04748b780c120fe336c0688415254251dc162822315760884273892a844705ac0b083b3088d034605e8223252204748b780c10c7a00d412280d1083a1cbc1e8c4b30999034605e8223079e047466d916f0182207c1af8115029a08840ef80d107fa12c427883d0867711fc19d43d18bee1a7429e411586be0fdc1fc82c5255604540bc412f825e1a0c3428daa84470f3c08e8cdb02d6088c224437b84de1a146b491331b09088e05e85bd023a0f3c66d907f22de03041af8345052a05b420c80d10962088c13ec72f22c6132213ac6d104dd088e4dc867a823b0f3c08e90b9025a516412c93b305360914111827d006e007413a8349924a25bc4d9859d131909f608e80bd28b2088c13e87bf005e0f3c220847d08361b6a13ec02f066e0d1414a8a4f0db5088e1e7811d217204b4a2c825906ba09140b581610446) (ReplayFast.packedGroup 6 0x8860068211978a27320f4c11502e21cf414586d90a1504d631c8210823b0c441a641158d221b9458e87ae8183003494687110e7e00345e2808500b6116c018800d010a016c22d89850ea216fa022c16921760332018c4c51399003604481b3006245bc40f80c1008a045400684590d5a0e4c062809f0a310036022803122de0304359800d04ee1d1476489c2801b011408e81150062022466d8ec9213e207c0d985b90d5a0e4c062809f0a32003409a828b0cf60a2c1888d72823b0454022803122de030440f8089023a03540f4411d80660d7c08e85630baa17fc06c81e98d5a0e4a0b6c6d51b390456022803122de0304019881f06be06cc04483d309d60e4c06a811c808b00c48b780c106be011408a906d02da011408a85b9099904d62dd872e822b00c4764909f008a045494e907f048e1aa40bf8748822b00c4764804520fe091c40f8089253a267c55f8a35190231144da8ccc808b00c48b780c1006a207c1af8089008a045439f87290d160a9419c86a907250456018916f01820d7c09a811502db118c3674115826a00c48b780c106be09f40188045011241fc40f811528f504d60188045026a3b240f4414d8c7a15cc2bb8ed90aa211ac2798988826b207c04486a921560e4a08ac6d30dae0e4a022c03119b63b2484f80452772046464987450b3615dc2b9855318ee11cc64b4045806245bc060835f008a3b244e1872f12950116018909f19b604648b780c1006a0d7c0d98639008a4ee43949071083a1c642cd85510c5e15cc121860d190d0116018916f018200d40d98639008a10742e0811509663b2484f8089103e336c08c907f08960d7c1f484c90b3605ac0b0846d08b604d4110814d1ae619b42bb8d311a96292c62c81fb10c1053632a816d052a25d433d83f7062e530c1a6868d01ba23540a642218aee16645e7414d8716460463884e50fca440c3ad84ab00e6184a09ac03122de030408a84b3099211b466d8ec90366427c1f4859b006a18e4022841d0e36046439a8b80808b0454018916f018212cc0448ec9213e207c66d811920fe091c019835f023a1af40b680451ae6166c264846d08b6117433386a7055215dc56b8d4b2066316208ac0311d92427c2df892709360882022c11503c60532018c0450d720114131928b0062376414e40cb8b7a2c9201fc5bf124e17dc34990168063011413182d3011210941b780cb02fe1ad45f380310ce21b747bf8e41007e01c43ac875304a6376c1178f9f20763f12018c089084a01149a782632752032c0bf928b06c206cc35a8be7139a04641b1822910b200c41e882ab0b3611b45c04031806241f4042813481971abc022c04501964a7435880cb0d66011417989ed13990a4e0bf8be7033d04b60968fb884d34b54149412d82fe2ada065c12d0d6e011409686ad01964a74044817f0ce22c140978dc5170a31ca065c045253a022409686ad02fe011421281b317ce27342dc8299099a00c425a8083010a032c09ac01d13c21b8c49d412d808a04d40448425025a11bc9c7826b070a0df438883610d5605fc1678be707662bec8a4845927364ffc14592b1049104b6022929d025a09a46da812f264e2fd2179c045026a06cc4e685b907d10b760bf8dc31a9a04bc1b68d10825b09a40228135025a41b41798247025e193c32592950dfe1c1c682873505ba0912179c269053a0df216ec56b08e60b7494b8d05264e2eea16ec7551a0a1c945df412d825a1d144e641358b5e04d2134c12d026a06cc1f4812d20e22732122d32717a104d60a08244825b01142dd85b91399011602293b9026a1acc09641b384d24bb209ec7031b5d04b6096804501124ee409a8dd90dba109409e825904d206cc2fb839f0c5e188480d429d86c20a0a09ac045271e32fc09e8247025a04d46658c83280a324a09ec37d06c204f4141c2a7061a0a8a09ecdd9008904b609e86ad025904f64bc8044825b04b49d78044825b0114141812d04b209a46f18922825b0e141be812d027a0d8449b8036850701149c78135093600d431e86a91bb2040414184f30ac611aa141c59b199e32d43178eb319050346044839e808b0224212804504b209a4068828302fe0b3c5f381b304790a0e35680d181120114135813501a205fc5f38283033d0a4e5458d44850736946bd8d1119e2353211ec6930bee2adc7e0419f98622fcc6d6835905fd03460229487026a08f4135826904b2091c044842505262f9c06886a907d236d46e286df0c9e204c68240d181a200cc141819f0d2617dc1808f3f1d8e05ac19d4293808a09a412c808906160a743548135008a0964135826901121094a43829305060b7421382f285bb0114135823d0616022421294870526091c19084b3099611b416e864e864304bc26d430b811210940229487052609a413582590b36511c1798923003a1cd2179d4470e6a0a0c35482dd8bee1da41bd868508423b1a141c033005e0a0a149c135047a01141358269048e022437e8292853b248c1c19022852721441f4885505ba4a52141c4f30aca4fda11ec04504d627320d9c29d107200ac49140d193de248a022c089026a10941c2837d025a04f41b080d105e6011415382a30672337414986a902fe2f9c11e829d064213341f6892320fa13f43e481b2847b0df41b082a3054e0ce414986b1070a04f41f44045870a)) (q (ReplayFast.packedGroup 6 0x275a069c0510499034656a8adf0b3a2bb2044cbcf01122f72064d3f51a5502262ce8bea80d320d4861405b8bc2171a022c6ab00310036006805b22de0d7c02283bf0e5a0a34a5090b928b2041412c88e500d20f048fd8134805b082c0168d0680b7003404483d5008a0d74396828d294219dc4ee836902b20324214896d063a19d2006c00d29260112006c00d0d66016c0688115048e09ac17540d18d5a0032010c98d12de0d2485d40118042027a006c3d5001a524c008805b02020454123826b0e9100461ea800d00220b54069811902021aac02d8115048e1aa40688db480230f5400693a300b61aac0808115048e1aa4008411587aa516400640118022083c41692951b6904060a080d387aa42e400640d181a220b4311864b105a33ec33f86ec81a3193438286230aea34fa066c49124e502c6355817e80cf006c39b405b808a0f5402d81412171016e02d804507aa033404480b1051a1cb431b87bd06ba0ed4a5081ed0b361cc44ee80c901a20f1c033829f23f6249c33e86d913722a24564861c81a30d741da808904cd033e6ba859f1a8d033602280cb803607da060c71f0e3a358a02dc04500361cea016c053005901161ea800c807f023416f4035967a4852016c20b0146030c0d0400d805a1044006402d801a033c0164031832a158c27985da805f0364a21402d801a016c01686b5005a00bc3588979001a0224212803f005e00b43548035059e00c4060817f285236d4022846d08b6116423f92fb019636f431186490c9a19648048fbb1d821a3c16c8afc819710941d64045801a0224016802f0d5205fc0c28031006a0b3c35984251b6a30ec6a6804508e604b2022cc49177e2b1c9ea8d0a80630034016802f0d5202240bf818517ce1d1439f859b0e2208441bf402f801a00b40f48380805b00fc044802f0d5a00c4016847f073e1884066402d807e00bc356800d0d6e00c404480cb01a2034c016813d1b6500b6044803f005e1ab400680350d761adc212832d019600c406880d3005a04e423184b10506091c0a6893b252a36da016c4ff008a17dc080900b2032400c7e0882f0cb21f5c3f18d871ade36740169038820309bc0b686c11b15034e35b8425203a034c27585630bb601142ea818f096217fa069c2750bee406a022c4eb0ac6176c110804481a31ab43108089019b10947ef40cb801a261401786ad0d6e00c4044817f17ce215442881690c46033439181b30aa642ec068870a808b31ec1bf4031807e0034060802f0d6e034a017c035020200bc1318282805f00d4018845908ca246c08080cb0112003401f8139096200bc0228463084a0b3c08a8db31b3233fc2a1814d12762bc437c411581121094018846508b2246c01a81010196003401f8139096200bc0228463022a053614d85ff0baa09d48069011203638fc80186eb0b2104560448139084a401480782832026091c2808d00808b0034044817f17ce06cc42a80cd0e4626140b4855310a2011494b80d18232349a065c1010062119422c891b001a2614044813908c600d401f80cb01a2194421282cf0c42067c8039015197e176c0ba84a102fa46bc49f40cb820200c4232803501950406018846508b2246c25980d39bb22732065c6af020100be0118033005e00d435386af0592031406a80d2806308a400680cb0062094c08a814d045200c4065800d04a616f408ac033006a00bc4548185011205fc328811484a708a4006803f018108f631c82ed0ce508a60068bc5001a032c018849b028e4d3c35e40318062003494682218e2e16c20cfc4250c42067c80a90071f8a324c65f93030a02303c558403188b6132401f846900624b149c7800d08b62614065808909a2067e1cf84250c42324c65f90d32606401a018c00d08b611a404480cb02fe00fc2128be70062246c0608671025e407208acbe705ba067a065c023006600bc01a803f001a032c35386af0592031406a80d901a7028c11085ff01a5032e31e803f01964b1408a8687019616f408ac0cb001a04540d9c59b029b06cc3a14115807e18f406592c5001a116c27986ab130a008c019803501120a0c131829b022a0684a834115829a324a065c45b0d5613244e640c191f64a32018c985123616fc018403f801a00fc02dc2e100b500fe00680c1027214e401a87c9007e1aa4065873f0e522c3c37340cb806a409c35a808902fe118c2128be7019608f201fc0c1006a1f2401f8539022a12cc83282a4822b14e46ec84be807f00340608459130a118c09c8089084a04540bf86dd17ce12cc065803e822b1aac060800d011219444e684b3022904e6042846100b5030606086b30452003406086ad0dba094c28b928d02721c5c388871506c6082c2ea853b29b5094e006928d02721c5c38a94c508d6016a114c0c1001a021402d84eb00661454110c139041507a639f81b38e224a3a065c5d50bb614ec5b340c183d24e3c060800d03664a3409c87170e221c5485480cb093611aca62892c8423046402241e9801a2f140f484cd139907a6044800d0ca207a4354817f178a2a44123859b042216cc14984c908da09a20f4c00d178a07a42668031826200c20f4c00d251a1c5c3288bc5036602240608425044216cc08a873d0516111426484a3005e07a40bf86c917ce175411e41e9801a4a3409c8651036602240f492ab29ed) (q (ReplayFast.packedGroup 6 0xb5403987590eca068c0b892c905ba0b7c29d893d00fe3a1a16fc21707b63d8216ec1a307b6085c14a82d500e61d643b2817125920b747ab8e870a6e01fc49e42dd80e61d5c3ea821707b6114c9568f5e859f47540b7417187b6085c7ad40af852a0b3410b83db03460cf41a28171026e0b7405780e701be03ac1678f671d1e01fc0dd80a3127a3c6c27f85370a763d947b7845305be1f5c3c787e32582138c1f1868d0d1e33a47a842dfa55a3db216ec21707b605c414a82cd03460d1403987570eb21f543b282df05c20b8c04081bb127a218c16e85371eb20bac9648f5a85d73a2c22992ad1d210b8e10b81c305c20b7c03987610fe6085c1ed81790b3605c409b8295059a177c19e834500fe028c49e886309fe146c29b82e31ece183c2a442e3867a0f6c10b8171026e0d1405180730ec21fcc3ab87e10faa0cdc1a38f571ec213fc229941309c61a34360868f199e152c7a8917b05550b86039875d0f3e0f6c0d1842f03fe205c0e58ef300e61d743cf81a3085e205c16f87590eca1d5c3ea821707b605c414a82cd068a02040dd893d10c614dc78182e11cea39bc22992ad1ce50b8601d80910a063c1216fc3db26190b767b48e9300764b1c7b742d98dd6152a14ac21705290b5607380eb1eb50b3e07380eb1df50b3610b80850a6624f414ac3db022b07c422140cb8b8217da014c08b082a0f0c9a183c3082a110c10b8415078611049d9800d25420aa4a58831f00521aac166402981960f0c1b28d211016224ca58801b059e33b494f893d0a6e1ab44838115052a3e6471a90011fd600a475e42cf80360f0c7fe40cb9016258c065947703e6177c167800d02fa4ecc349834314f21a245c442cf8d3e4a82166cb891b6a4d145824145828a20d2163c7370e3e3282161c12d057f091c138d0410e6d09661f0825884bf09c412f8036854303f49f0420781de15341038323086507de031807d0a4a441a0b6c16d0d5205fc39681f6853b1ec414783d6805b49dc2bf85830ac200b20acc39102b21cea0fbc6a902fe0a340fb86750d5205fc14686fb053a0a82156d38317050aae04582cc853b05fc123829c83ef1c4c0fb942f0af90a7600d936885370f6c9494299864e0b8a149c50720d211da071c0e311390a2e28e850122a10a263c087d50b2614ac2e293e4850f01048b6949701ce3d2a141c48f265109fe338827d9b862adc4a28dbc84ef1c7c5ae42758c6252d41468d610a7209d419b86ab0dc509d61468631296a358429c86ab287e11020a6d19b1a4a0532137c5510232430a135c3b71ab109a60a286570b0103360a280cc849b0034396828d049a20c44148a4f127a12d46a793950991099e5ba8ecd16a9098e68884731a9909662da907084a72a04245424d8e5a0a341b4829f04ca20a2122c909126905362d594b902760532114c74f00e503261dd80c8824719041078123043e462c84e85b90439048e10793a502461a141078b6b209223d2112c33d027b0f6c09e4221a11211c488c421189122c7a107c1e904171ab40bf41f788da0e420f4c641001a082c0f4812d048e07dc34283310f4a2ef2105cb4703d308440f4812d048e4da434290430662083a0f4c12d04220cc41239369043a082c0f4421183ee1a141988b86841f1e9445141f78a5204b600681f7042202c409692131b3101c63ac807083ef02c409681f700364ad46b441f7825a045405881f7041e08448aa83310442089400e817f0c061cc49d88d39025e18dc65f89b704fe4c9468d81190e1e1c5c2c1849100d20a1c1508675057e0472112d327044304b40588bf4842302c40968d68841f02c40968b7c83ef04b40588a66834312442c1412d801a06840fb812d0036083c39d839113464e0a107c01b256a2cea0fbc00d034204b400d839103ee083c9c181210e6e1c7c669420f967246e459d41f7940628e45ec9382834300340d0812d00360e449c1846d023207dca59873a83ef006c1c88473122d0686096801b02eb47bc39b412d825a0cc4006817f02ea1a140d081f7041e520c357921315b9083e3428da283ef1a1414441a18d0a2baa0bac12d264e0ab2096c331001a04b40ba868516861a145de8a3d03ee336456581a083ef4554671417582ea04b6006812d0d0a2b2c0f481f703421a14600420b86f20dcc08c87071392242a0fbc685170d07a634281e91a9611cc53b91410eea2f6a0f6c6450f4907a65a98473163104b600680b1072211b410e81e9121604649c1812c83d30e44239824483430d442074185935e2e9a0bad3271781045608a80b1144e05d400c8685030a025c00d86a910cd05d60d0811503da025c0f48357022a00341ed82d105460c7c483828d03ee4c9c5518175143d07de5c384bd16ed07b667a85a119cd07a60d081e90b4225ec6b741e9822a25ec6ce41a18e76006c342816d15c9061600686a9170d025e1ed8096822b068494280b1030a1ee408a41858342231c94287b90036061445d873a8183030439b41b38dde1f120d0c331016208740cfc22507b616e42494185a8fe4e0c56b812113fd05d6127808d1d3105b63548018827318ec09c40658abe01920b4c00d20f505662cd8d6a822b299c5be801b1a72123408a414d8432151c0e340b18162223c02281f6827b085c224413986ce1caa09ac2c7032104b678e8736822b048429741018586) (ReplayFast.packedGroup 6 0x385400187110e2e3e4c3ec8757221a05a427f85031f22116c0b88ee91e461a3419b881903523bac0848057006e1ea41208f71255e3e0a19bc003018a02fc16982db05ae3dc47c1823b00b222d416441698fb21d643b2803b00061c4438b80dd018a02fc4128e7701220b4c16b82931ee2068c7c18f23047601640b482c9035222d4243835f10ea3baa186c0bf018e03144448f89018621b474d8e1500061c4438b8f9301ba141c1868f23134a20940d482d305b63bac7b8810900aa1ea40b4844b0c824eda186c0c3018a031c4368e9b1f26141c05f88891f123854149882485bb170416e429380061c543888717018a0b4c16b829285bb21cc7c8429392b63e0a0ffd14d1c29062670a803b00ee03748a24003852207fc05f80c7000603140c48f4911123e2470a8f930fb220943b082d305b60b5c3f98f711f0645649198f9b0d4a0a4c16ac51d1f2107fe05f80c7000603140c48f4911123e2470a8f9309fe140c2838f911f1a4f3434681ff1f36148c17e86ef0fb21d5c40386cc83ff13fc0018f930a063e442838f8d0d364f320c4ce15007606247ca80031f26182c48787590eba1d843b2879f0fe6038479182dd1f1a0b5427f850303fd0b567c980dd0186216c04885491dd6147416a42dd9c2a06247ca803b121e1d843f987590eca3e4c30580030186141c4e0828b10b60b72179c2cf1dd50bb61a08f228313000c17680c705e63e3c07c91831e9103e674d8e1500763e4c28f859b01ba07cc18e80f90ece1e443ce87e50fda0c7c3ec8757061a3e340c4854901c213fc28183219e4607fea168f90831301dc7c9851f00c6037430190870b820c842818f910ba63c8c0d381cb03fe06243a0880886430374061885b0122203416e430d8fb21d643d187570faa00ec28387f710b642ec01342ed81e638547a4914d1f26000c1798f8f01e63d2407a8f890a3e0374063875f0ec21f0c3f982ed0a9a180c48a81671f150bb607a8f8905da3e4a185c401086203b422388e685e70bcc148c2911d350bce06380031f3221ac7c68f9301ba141c1798f891c2a0c8416c8f9b06164e4c7c8881d0dd2419216cc52305b10c2e7c68f930a0e000c06e866506163e4428e85490c062352185c9190d5a22e2179c00310d63e347c98507010e031c7cc831f0de2385407c82930c2a41cc2c885231f223e6c9c985cf0cc90a4e7c980dd1f321f6437892be8007000c7c98f970c123d2407b82a480073e5c0018f8f05223a6c1798f4901c60b847c840e39c2a00ec1498f930a423b0c07b8f891c2a3e4c29080c709fe141c17f8f8d1f06116c27b868d01c60c743db40e385ae0bdc03182b5255e08ac7b88953063a038c0eb81db1e46043477e42f385e6385217fc4ff0a0e234c22d8f8c85e707447c9852101ba031c18e87ed0ff6152427f85030a0e3e447c6830b27090a4e7c9852101ba385414982ab9f22140c190854885273e6c1798f891c2a03dc7a480631f260aac149832112650a4e1798f8901ee3d240e88e151f26148406e80c70d8e0a4c7c6831d0fda1fec2a485ef09fe17049c242ab9e9201dc7c980390eae0aaa179cf93074e0cb43f642ed8de23e62001cf931f2e148400182ff1f2211841868e9b01ea38547c482fd05ee0bb47cd8f830fda234c3ad851305e50cb63ad82aa861b3e5c001830d1c290c863f6831d8eb61f62186c2ff1f2202dc7c9852101ba1f643ab87610ff21fcc2a484ff0bf60c2e2e085ee85ff3e4c29082e30fda1d6c17f8f8901ea0c061558e9a85ff22b470a42f3a92e3e32171cf9301ba15242818e9b01ea0b8c7c440039f263e5c29082df1d3603d40798f8905c638547a48f9301ba01743f687e90eb600e4001916c85db0b8c7c942df9f263e5c29080dd018e01dc16f8efd00be076c40487770fd21ffc2a484ff0a0e140c7c68f910bf617042f6858905d73c3c7ca42df9f263e5c29080dd018e031405f82df1e92252470a8f89007645b43b087f305c723347cc42e19c2a00ec7c9852129290b7e03b8f931f2e0b7c01c805d1c290b7e06e87572816385216eceeb05ab3e44167c1a3034e3c8c08393e8859b209473b82d305ae3dc43c98f8285571f6470a4275878609d214ac6dd20010a0633a86790a723caa110c43503e6088213fc0e721c1080e2c387c70fb61f442d341718ba64cc208acb310cfe2cba05cc07b23d102be073913b229901ce0578073042e0f6c70440af80e6085c1ed80af1c56379405c40af815e01cc1ed81a3068a10bc08a8203282605c43ed879f1c5e43440e78e28840738dc32c8e3482e307c41ed80af00e6068c21794130fb61f743cf90d502e238bc86881cd059e37aa0b8c17121a238ba0b8c387016e07341408deb0756385208ac217261a218c03f83948173085c1ed8537022a24f2057c073059a0f6c7164073859a085c1ed81a3068a0cdc2178295015e0b54039875d0f3e05c40ff81cf039602e479b8fd7010247c443185371fea3f9444682cf07563e4205cc3db042e0b3414a82d500e61d743cf842f034605c4101860303fe02e40e581cf0eae1f8487487d5015e0cf419b834705ba114ca098ff90caa0b3c01485f7253e170440684e50d1a0aac2f18543199e27c4909827e85bb180c1ed82cf070e00a42ff85371faa3cd41d583af0b96506c7c790cd1f5d05c61ed8217059a3d641ed8217052a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d67c980f50b7d03de70a802702d63d240b08efd0b7e00d47c7849b1f2601b42c98f9701eb1ac46678f990de21bac7c48f9b062214ec94f8729204900d602b8027231e00d406385110c6228fc394892709b1031e0068820806b031c095802700ae116418d8036804f04642b480271f2a00d407a8f8f021e3bf470a80f708b2066409d8179145a07cc0c485a50fea1f443c0875d0f2e1f640d641898b1206220ccc0f51f1e03dc22c8f93004e3e5401a8605031346fc7cb40f79c2a3e4c0138f95006a03d47c78f8d250203dc0bdd4970ec21fcc14580f8821f009c7ca8f93006a03d47c7817b1f2e181409d9079021d05ee8e092812109043e7c88f970686328c9ed926881eb009c7ca8f93006a32842c68efd02ba3d243058cb481e71f643ae87610f3e1fcc07985870b1a3e5c77e815d1e92182c07082f91e46140c0b88f9081e71f643ae87d10eae1e0407985a51f22182c3028f491f2e05740b880f51df900d601384cd004e206c01384cf027605047cc80271f26000c244857909023bdc74d8e1501ca1f643b087f3006a4e4c4b08f911f36140c16c40359c2a1f643ae87d1003a12147ca8569096a1ec401a8f970c0a16a40f4832517c500d63e5803481ef182c3028f49211a3e5a013c5b3004e13fc07b40279f2615ec7c685691c2a0104a4b87590f46009c23c81099f1e113c07cd0791f2103de2bd8f8d1f2615a407c8f8f20f238547c88041292e140422780f681f315ec7c68f930ad2000c226813b066a385474d8041292e141c07bd3ab0eb103d63cb8f2281e745c43ec40ed885e3854075805300060bc428b8f7125f60bbc1748f8921963e0a071c30512e5037643b82a4818f00747cc40c5862214d48be40b781ca1a6404840ad8a0e1d9c3f287ed0c3239dc40882d305ae3dc47cd8f8304721e4c18b82cb1f221a344a3409382ca3bf203dc5230a423e6c48e8f9680ef141c21e40098a061522001c29100123e5c0018f491f26182429080dd00ee15243f5876500f6024401d8e1480f7024c77580031e9201ec06181a3034e0bb203bcf930a0e01dc7c640939f2600247cb80031e92182429080dd008606ac07c8f8d00ee4264048407780f63e4c06384ff0a064e147c8400380123e5c00180c70186031443680f71d363e2403b8eeb015a1e4404982d305ae0a4c7c18f2303ae090416481a901fe468a049c0ad0ece030c06280c710da3a6c70a803b00f63e4c06e91c91272024c7c68f9109fe4e12056c0c3018a031c436832d1d3501de03d80091f2e077c79181d7000602b411d80c3018a031c4368e9b00ee385401d80f71f123e4c0048f970a421f6412b875905f60bf417b87651f163e6c7c1831507de0b2435282d312723e42056c0c3018a031c4368e9b00ee385401d80f71f123e4c0048f970a4203747b887d904ae0b6c3ac82fd05ee1d947cd8f831272024c17f8f9080f7002400187170b82175c05681a31f2600247cb85210006030c08983f103323e2c1fa81dd1f0601ec74d80f501e638547c48f49102a1824218879f0c2d01ee00180ad0346044c061819907ea3e0c03d83f11f160c140048f9703ba38547c980091f2e148401d88d0815b3e4c0048f97015a3a6c0768f491c2a02dc3028f9501c6059477e810f28720424791410f863a1e42084c0f71f123854149881881c700247cb800303ae076c0ee8f231dfa3e2c1d492aa816f03b47a480ad1d3600247cb8109016e0b7c1708f8f01c63e42084c0dd1f2600247cb8521015a3a6c0768f491c2a03dc7c4810f01f23e3400185ed02123bf41c78f8b05f60622087c31d0ff504260048f97018e164c2c482eb1f1d03e62839099138103b60048f9703a23e4c30480dd040200247cb81d11f2618242908799017f1fe42f740ad9f2600247cb85210006037407a80f31c2a3e247a4805d0c1202fc1c78f8b088e10c417d82050f320c2c056920511e502fe7c980091f2e03cc7a4860901ba3bf41f9879d0eb607fa004c0031f26037405f8f49021200247c68e15050e01043ab87590eba1e343b2879f021e3c8c07c89c100d6080474d860301ea421c7c485c10862061c7c5810301d903e607c8290821f00247c680bf1c2a0a1c3ab87e1021e000c7c980c30226066c43782dc81f300247c680bf1c2a0a1c3ab87e1021e3d240018f930186069c07c8f231f22044c0cd81698b8221ca087c1a300123e347c98e15134a0a42004c0091c2904260e781cd1f1603b61c78efc801302fc7a48f930186042477e81cd00123e5430581ff0eba1d843cf87f31d0a03b47c8829101f306ac17940ed9f261474171400f90763c8a004c0bf1e92042477e81cd00ba000c7c980dd10d63e3c28f80f901ea3e248a6875b113a3e0c120800900fa01e47c88f230226003a004c003017e3d244358f8f01f203d47c4805d02123bf40e68f930a3e03748a6875b113a3e0c1208717018603b47c580611f360c541f7833302264de400440ed817e3d244358f8f01f203d47c48f930a3e0174076875703fd042602e80bf1e92000c7c980dd01860e3c087815b1f160d9c0848eeb02f600f4435916d1f1e1d5c28f80f901ea003c7c48f9100fa03b2084c0030186043c0ad835d06ce0d941c78f8b017e3d240b0937f1f2a04240d188210efa2a22084c1cf1d4a3e4a05fc30d1f1a02fc06380c511123e24061886d1d36) (ReplayFast.packedGroup 6 0x2b474d403b80ae00d4001803b0066116c0328f911dee3a6c281808f1c2900ee2b48f8f1c2a03ac05d80eb00ae3e5428f80010c06017c2a48e9b09fe03ca01cc53326624e1c27f8e9b01ca1522015ce151f2600e474d803b0056116400086030fb21d843f9808f09fe140c7c880850a6217eca2980910e9a1ba40578f9b01eb1bac7cc40af88b2180c0018f99119a3e2418880db0426047413282a28123000c29085231f2e3e6c2fa89b90981023e3ec87610fe61d743cf87590eca037c01a80010c06152429085230a3a3e5c7cd8f9110de02141668f231f12038403d8f4880733e4c70a80eb0452017a015c0350002180c001802b1d360cd401c8f9280bf00d47c98003066a000430180eb009900e670a80eb012100ae0828efd020e3c8c0e9807900be00ac02b8f950002180c0018e151f323e4c06f87d900721d5c0d387811e92115c7cb81e50a6e19ac06d8f9b05ea479a02bc0af011e03d47c680570af611648c786b7229103d67c9808f015e385403a851d01f1031e19a86bb092d02be0008e150c063e3c0478f930a3e03ac03a8f8d0af602bc27f8549017704243f640af80ea3e3407580350002180c0018ef722923a6c22d82aa811f16e40004075806a0004301806b292e1d3c8a840359c2a00d474d81bd1e9206ec79181cb0002180c0d18f9301de470a026c4ff0a260b542a440358002068c30180351f1a38540268f491f2601b606f87d900da1d747cb879f130101867c1808f1f11013601a8f8d034600040db8f2300ea38543018f9300723e62023c1d30f021e3440490eb25820bd4206838707c6108c7c5403983a600ec06f80090fb213fc28187570ec23e443c687f3287217049c288870a363e6c375854c806b068c07b8047004f3854004c7d901be47aa002c93104cd000601c8001099a00d2000cf93000200e47ca860b1e9200140138f9680033e4c004815d1dfa000428e8f91010a01ec1524001800a3e5c00480391f2a00042c68f8f004f14dc3e54001801200147cb804d1f1a015c7c98027000601847c7800103a63c8c08381b703be47f44378f790b8241fc7c882f11132140c74d4061800a3e5c0f2804d1f1a015c7c9800308b214dc7cc8e15003a03ac06d82f5238a3c8c08381b723fa3d3c0808036800300e47ca8f93000201843ab88cf1c2901863ea8781095200540a940099f263d2407780051f2e01347c680391c2a01840568e9b0fb201b40bc876103de1fcc1678f910a3a0022056c0ef00060cd4048c4ff0a263e4428e91c680c338547c98f49000a3e5c0268f8d034601b40308e9a80db03bc01d87d90eb21d743b2879f01224b2407084ff064101860d18e1500723e547c981bb1e46072c752400580723e547c9806103463854002806d1e910016002807582ba3bf2036c1d11d49001603081a31f26148401c8f950c0a076c2c48e1500da1e0403a81531e9200141cc40619f26148401c8f950c0a01847a4815d1dfa01d40368e1480eb16240ed87810ff2115c2f68f230b82077a036c0eb22d5018601c825d009a3e340138105018d01560778228809f38543ad9496809b11b401c84cf006900e67c980350006166c0b581611e92385477e805d00c23e3c2618f8d1f32525c00e87570ebe1d6c3f087c3009a3e5c0208f2300f200e47c486f1015a245474d8f8b009e0cbc4318f9a809b525c3b087f30eba1e7c07786090a420fcc8a881a300d5010629b85fd03d63e440b485f88073525c3ac87a30eae1e0400e80411f1e073402e80ef00f2040c3cb90eb0e4e01b401c88090a4614747cd8f910cd6118403a874b045600dc02a81371ee201ac026407588a21652036d4970eae1e0487587610fe61d743cf8041039a000c17a80bb00da3e2c10386091f2e14dc09f406d8006102418294210346069c74d82e7092d01860b58f4902c23bf40e68e1500ba3e4c077851f00da164c2c78f9700ea015c7cc801d01ea3c8c03c81090ece1e4488380611f1202bc74d81a728724b242e340618006018417d8f9b10c63e2a057ce1500ba05ac7a481611dfa07347c980ef00da164c7cb807500ae03d479180790a3e042488382a3229a1d5c3c090eb063e073487b81a3129a02ba084d1931c2903d67cc8e1500ba17f40f58f912326007428f80030fda07dc17a80db0a763e6c16c80b905fa13fc2818f831f124bac74d4075894e132401a406b800613fc28383351d3500d603a803502d63d2201ac06b01ea00d47c6800309fe0cd474d80f78a0e3e4a07acca1006a3e3407a844d021103d603a8e15006a3e3402080e722da1d643d1859b023242ec23c406b9c2a00d47c681a31f2601ac4d28e9a80d7068c0f9800303763c8c19580790396333c0778e1500ba0104a4b806b0eae1d74217879f0402150440482f506463e24a0182a280eb009c03a89271f2901d601a8f8d00ea3e4c2fb85c11c2a525c3ab87e110e63e4429987cb167a17fa03acf970e623e5403a80f51e9101d60ae807481eb00d47c6860704063e3c83c8f911c2a18bc2e085271f2501d677e8589194100d603a80271f2a00d47c7846d02323e4c650858d0b0a3bf40ae8f490c1615d4643407581ee13fc013816b1e92058477e8e1501ce16fc01a8f8f1f26147c03685931f2e03d4118845d08be116c03a8f910b82176c356880d03d61f842ff87e90a76152c7cd944b2801)) (q (ReplayFast.packedGroup 6 0xce042800b1f26005c7c7853102ca3bf40038f8d1c2a525c3ad80d51f263854075805d000603747c581d9054a01ec3b688f11f05005e00580930a3e002c00a80071f1a3854a4b87570f021d6c075805d00064f947cb86150bfa09e479182f500f2074c883401580023bac07e8092800f002c0008eeb002a3a6c0478f8f1f26002407281ab03523d247918e15000e1d5c0b28efd0512058c7cb401588b6002c2898053002a005c2d984a2802f000c2899470802b3e4c001851325f6014c050845b093a127c320856900023bac70a803d03460b4c04280eb22da1d6486b8753024e03ec009825f04aa3dc2005c01500163e5a00ac017002a145474d40178a66000477580171e4603fc00a8e9b1f2a000c0198f8d0072029405181a3004638548d5839709ea1de405585c1237900e60008eeb00663e3429980171e46005474d800305a600e4011805109ea3ba470a8f710b821a3441d8f4904f20bd415d8f83045e0ad43db875b007500e60198f8d0a66000477580171e4603fc00a8e9b1f2a000c05081a323561de43c686af09f217040c380ab0ef63852019c0151d36000c97d86af2799005e00a8e9b010a000c7c9800b1f2e14cc2e981eb01b60bd400b81a310de067400f80330226028404f8795246e13fc1698863061e3e6c7c485230365005e7c98f95002a3a6c0058f970a66174c9c38f8d00023bac2b7804b03d6000c04280db00723bf407e91ab0ef21dfc88687d50fa641bc7c785fb111613fc23c801700b221f40dc8f490c160f7a02cc68d05ea0f8c16282b71f0500e60058f97002a3a6c61f8fd880173e4c2688e1501d6002a00ac0011dd600540138f48802b000477580151e4606a4004401589a200547cb85d300b23e3c2998f930012068c7ec907300723bf202cc4d1002a3e5c70a800100b23c8c00481a31fb205da02cc46100023bac0d480c680874df4356888a80730004775860300723e5c2e9886f00664cc435690768073147c0ed806a8057000477580278356002200ace1501be002a007c53708c213f434685fb09fe0004775860100ae07ac0f281f10f361e643d08f231e923e2c3c787f3034a46248f283e31f263e0c8ed85490a463e6a005cf951f2200047758e15007a3e4c302852122da1d343ab875d0faa1f44007800b1f1a1f1c0158f8e801f1f543028f910a6214d47c78f9b0b0e1bac256865f0e6e169a005cf951f26181470a852100023bac01e916d0ec21fcc2a484ff0eae1e049158efd0eba1f44042805d00064e142e092770016036c17a88c11e460434007849b29e241e44a98f8f0162161c2d3400f9c2a3e547c980011dd600f48b687570f0248ac77e800b0ec21fcc3028521099a017c7cc400b80023bac0f081e7001e3d22004c2a500720b4c70a80ad054601640008eeb004e03fc791808101fa3bf400580fb002a3e4c0728043000600243ec84ff0a061d6c7c8845b122605c411c8f971f06148403a8f49018a0e747cd8f8b03ba02e201cc8191c29009e05680011dd6010c01c802708b6385400487d909fe1d6486b81270ad201841518059099a1272030c0011dd6010c05680271c2a1f643ac90d7024a0dbc093856910320b4c00484ff28a60a8c35587b4804f000477580431f263e44281802680733e4c07280011dd6010c70a80391f22465496440399c2a166c0568f9301ca00047758043010e023c7c7800700121d5c3ac87610f021e3486b87f3024e01b47a4809100723e5c9f28092807300040728087011e3e3c00387610fe6147c22d80850c2a00e42fe80608123023c7c7859b0a860244307406d9f26000477580ad08da01d40368f970c0617f46fc87c11e4502b67c98f8d134a385203bc24b102500567c980e500023bac02180ad1f2a02bc7c6856f138201dc3b38015046d02be3748f9300023bac02180af1f22140c28e80b6815f02b47ca86e91f2600047758043015e3e5c3028521017502be0568f951f2602bc7a4860b00da3852057c0af08b23854063c08500023bac02187d9001213fc2fd817100c317040308f22815f02b47ca86e91f2603940008eeb0086021c7c7851f016e13fc2818f91010a116c0578f49018e05c4a138f230b8238540308006818f3e4c7c7851f1f2a1ba47cb860501771d3470a40af8a3e00047758043016e140c7c884ff01ca182c41387ef0f3e080407081d11e4605c47cb40ad8dd23e4c07280011dd6010c70a89a51f1a1f6400487570ec213fc281878d0fe63e44042808f1f1e147c2a6860301223e5c2fe94271e4617043e080611e910246499828901263d22047c4c320f101d60008eeb03561824036406180023bac0d480ff0eae1d643c68765030e000477581a90006075c0ea8f971f1614cc44d887700c101ae07e85930be24f92032c0f50e99017e00e80030a9a23343758f89022e3e6a02bc0011dd607bc0f281eb1dfa3d2479181a507e500d6a4b874f051500ae267817a80033e4c70a803500563e3c0008f8d00ea148c3358f9a806b00047c6803500063e4c0358e15011e031c74d403ba92e3e4a015cf9300023e3428f80751c2900067c9802b1f1e00d400180010fda1d6c02f8f910602144c19a400180563e3c01d806500ae147c00086031c2a03ac2a484ff099a4522032c035001a21d202fc0571f2a00d4000860322061d6c7fc858d1dfa38540ae87d91e92) (q (ReplayFast.packedGroup 6 0x525c01a8501003a113c9db87570ec2191c3f087f31ee20f3443988cb05b21a342e08f891f360b948c6853900de3e5c7c585e501c500467c980071f2200547c68e15292e00d43ab87590c061f840088873117e3e5a00ac0011dd6385401e800908b212e4a558f930a3614dc7cd8f97002a3e543028064802b002422c84b9295614440058f49002a059400485371f2e38547c980eb1f36146c32a80011dd600f40038f9100fa3bf40ed801f002e3e2417e9144803f38540758f9b000e3e4403e8f8326aa0c0c9c087fd2795005e00485371f2e3bf40ed8e1501d63e6c06b80d900ba002c7a480071f2201f40008eeb002e1d5c3ad87810f1a17ac1508f8b070e10fc891842311fa3c8a00bce1501d600049e28eea801338540008eeb007a00240038f91297a3e3a004cf931f1e009c7ca801700163d240048e1500023bac01e81e10b0a162c0038f9108a61494031807d01d600cc8b6859d0eae1d643ea90d7282600ac0ad80fb0e8e007c094402b9f1e009c7ca801700163d2400480391c2a0004775803d01d645b43ab87590eca1f842c38f9700563e340ab803b1d36145c3d6403b80163d2400b81e11f1e001c7c880011dd60ec42818f23283e203201ccf8f0012001c7c885250c063e4c70a803380163d240038f9100023bac01e80eb006a45b47c687610fe6152427f85030f5a3a6a013c00b1e92059400b400980163d2400b81651c2a068c0058f491f1e3e542c38f97004e08647c780091d363e4c029802b1f19009e7c78f950b0e3e5c70a800b1e9208640058f49002e0784013801702220004775803d0346002c7a480071f223e3c229806300fa002474d807f03723c8c7c980ff01d600ac8b68f8d0eae11743a3822b006d009e0d1800b1e9217dc004870103723a6a00fc62b06aa1c2a00bcefd1f1e001c7c880011dd6385401e8017003e3fe200bce15002e3bf47c785930b1a3e5c7ca800b1e9218540f280011dd600f40038f911f1e114c2928f9301d645b43ab87610faa1f843f99413101a138c013854a8057002c7a481e5000e3e44292949701d61d5c3b0920f0fc21fcc1e68873103a009e36085c122263e6a00bcefd002e3e4a00fc7db0fbe42043b0882318f1005e27f80071f22002c7a480030a06140474d8f8d00a61eb497d87ab03463c8c00b80eb1c29005e0e980011dd603f47c7800b1e92001c7c880170f061e143c781f7030e0bd42e18f9703ca21b429d8f9b05fa0c0c7c482e71f05005e0e980011dd603f40038f911f1e1494031800b1e9201f49f28f9703ca385401e916d01da011c3ab400b8016007c7c6400b800e3e440058f930c12005a00fc02b1d36002c7c9860901de074400181090f3a1fb401382008017001c7c8800b0a3a3e4a005c0391f36007c7c581cf00163e547cb80071f2201f40008eeb0006385401e80e7121e00cc3ae83050f3e214c02b860b1f2500ce02e80328073007c7c58309039e001c7c8807d00023bac70a805d007a43ba019d0c9121d009e0d1804d1ded008e07f8f22803f002c7ca8f97000e3e440008eeb00063e4c01580ef0c163a6c03f88631f36385401e8035121e1d347c687570ec21bbc029910d0fe63e2402680a325d6034c1698f831ee208bc25d400b80163e5a00bc0351c2900463f180cb10e5002e0038f9100163e3c229852500c6000477580031f2638547cc80ef007a45b400e81090eae1e443ea8781095608d44318f8b039e23c47c1885303d607bc7918efd01fe06948c49421207a0542007c01d00061bc43758f89036a3e6a005c0071f2201f40008eeb10d63e34025844f1f2603bc28e85011c2a3e6401a9497276e180c3ab87610c8e1e343f087f31ee2138c02088cb0d1a3c8c7c482e501fe072c8c4914506e20ac47c1400780023bac0058f49000e009c74d4007803e3e4c0058f49000e3e5c304852101de13fc0114007800e3e3c0058f491f2603bc0008eeb00863c8c70a883b0b82452c007400780163d2400f8f9309fe000477580071f1a00e4791807901fe072c0d2803b009e00cc00b808500060bd406d81f11f160c2418282fb1f363e2435282e700220b2a027c001001600e40e0403b8a3e113403180ef00962024883915721ca1de43e79103024a11ec03b84768073005c01981eb032d00ce00f8f930a3e002c7a480ef09fe3e5c30480238a92015470a4017803e3e4c28f800b1e9203bc27f80011dd614cc2748f97002e074430482010a92068c0d287e91e460a249ed8efc803f002c7a480071f1a000477580031f2603bc01180d70a3614cc7cb801703a2182410081a3034a02847918e15003e525c019819a8047008c0058f4900023bac01c8f8f0bf64df42e08f231076385201cce151f26001c7c680230bbe002c7a480011dd61344a4b87570faa1e343fb80390c0617f479180ff0396069481b818680733e4c0038f8d292e1d743cf851f00c6008c0058f4901de02140008eeb0006015c06d82f50072065c791403980f2072c0d2827e8047002c7a48f9301de001c7c680031f2e14840e88609002e08040d180a11c2a008ca4b84f500671d5c2e080be802f001c7c6804f0f39002e0038f8d001602140018f931c2a017407594970eae1e3400a80171f1e14c423081651dfa00cc06d8279125607240f18f971e464bfc7c5852111820c24182840d1f361a940c585c109f9) (ReplayFast.packedGroup 6 0x31aa00dc387041e299c00d800d000e2df46b491551a72282431f401b870e083c0968247001a1e945be4007801a2cdc0038c47003632fc3588ccf0d721aac5608ccb0056008c51b802727aa306a011c023277e1a8c65a4027803632fc01186b90d560e2200dc01b1582009ca418bae80371aec35a801b199e1abc6418cb50a8632846788c93199e008c1f082590dba50047fb40178c4a005a00dc6a30045001e0118033000e1ad435786b90d7632fc00d94171981006e63f8ccf00464a442cd92ef07ba4a4c98181f3191a49142d68cae800f00cc03580232522166c05e941707ba001c667805517061ab43558b27197e045402b801b16ed015e01192910b5a01a4650405580d6008ca0b8055197e061402a8cbf00d6001c667889f1581015601986ab199500ce03580bd004601b4a0b83dd000e333c02a80570d6e32fc2b68115006626ba02bc06b000e333c01194170d1a0f74a0086dd194202f45d78cc70c524a747fb805719ae4e84121406d80d601b46678007800e008a036c6e90d1a008c1ee94170c420a52035d3b3004501a601192910b3602f459394551651015e02b8b76804733440298cd100461aa4008821c804733440088cd100462eba032c1950aba0192033c35306ea326c888811902fa091c5b88dbd15f61adc6834065885a1a5a031c36b12d50186618824f1635013e039813c8037013c9224011801a019c38f8b6500c22b8400d873b0d5e0042030c01b00ce1c7ca3f8d69008602c201acd99006a2bba021c2470085017e1a783fe807300e4872405d80721dba02cc03913f1000e318872d0006007402c828d0f7a4e6c259825a80b3000c00e86310e5a1ac457d82b30d56120c4a7949d09860164454828f050204e2001c63128c61aaca5a866f0d6e0a8c41880d305ca000a02cc1111185015ea758b32803300646c793af003213746c7401980ae00646c2804510e1006602c8ae728fe006434286a91b19016643880451b0a1a1435a8d8c80af00345b64055a7663d3419e823280a70064028c0110e75010e00d827080730034054403182fe1abc01a8ac1024600c40bf803500721abc5554039a426048c018817f006a1abc554403182fe00d4018805300ad00c6107817f00860154018803500ba01640288ae30ab20034390803916ed017690980588063355c018405980a200d4570405582fe00d402980550d5e2a9202ac05302fe00d402a80578d5e2a5202ac17f0d1a00d4390911d0d41014e01a921315de0146357817e8087082c111804304a62c0a021c685008608b49098d30808705fc02186a91a31010e0bf873108e653bc35488d6806b3a540218051117900c60668031032a00d445a83fc80a3010c028800d2426014ca3f817480a705b43428d7880873a540288d9d02da368c342947f00850146006842b1a6a17a2027d41d09790136a068dc2806f00dc45a947c80970e946bd40338cfe333a008c17f0066004400c841f1326012c058824704e22d940a0827304c201a2025c0330b3600646ba8d6926de3b8423682470b0623bc08c938316c900ce20f800d0066006406788bb091a34749b7856f270500ce0068033009604b4123801904e222ea025c41f0022089c6504033978a22ec008801904321cdc138871b16f6091c019401180220134213800d0e62012c002404d82fe0044064800d0e62001400c8ee126de107c39b9383048e1c742b7888f1a2900460bf800d0032004408c82ad002204640068019009a3b8412387372706223c765404d809a004408c800d00321cdc9c18276809b004408c800d003202c4123804d04e22d92026c5a106f22dda008c59b00320144026824700221e1c1ad8cbe809b0034027804d16ed0146006804f16ee012e00c804a809f168465085d90b42328400680190022091c02740118c7e00442cd8019025a022c2c183cb0922091414e81590181013600c82708023003400c8011009a1684650863f025a091c2ec804f84e22e0c7708b5c809b0044006801916ee013c16140118792166c923826b0022160c23694c5038207cc0268401009e53a402885610abe097c05840518032014402985a107223592029c019256a3572028c01926de107c21a8c5c809f166c2c1846d003208fc24a878726de32fa026c59b248e157c2b0826b0b06195ca628037050a2a32008c3c50021012e15f80b0808f00345c34043801a2dda020d111185d00f61e2824c807744640d2908880730d4438581ed264d00d6041813480671ac458040238e42008a015cbaf004f524c668801b058d008e0228736803f3cb423692d706f1005e86986f30a02192200ac24f2645004610b826b0381003e54392f0801721ec9114003870e38d475e8fb500060002004cc731b4a07ec53c400787ba505c1894003a3421f62000c00b1e92003c27f80031f1a00247c980071f22140c74d87ad08b2014c70a80011dd600f4075916d0eb2435c0d187ab1e4603fc0938569060e128a007ce1500023bac01e8f9301d645b43b087f3000e3e4428e8f9900223e540058f490a92152c3028f9703ca003a001c0011dd6385401e807100023bac0088f950ade38540038f91089e00f47cc834b1ee2002c7a480030f46435c23c84ff0a0a3a6ca3581a30372008c8d54011802200047758e15007a00240058f49000e3e4403e800309863e4c7cc8f8d01d6)))) (q (q (ReplayFast.packedGroup 6 0x22448634099810e006401180f500a10256992808880f34c941b7807a808b011405580790d6602e203cc07912822312042c24f01e501ee08e808680d30d440444063a5aa00d202dc053006a02d40e040578aa2016c03640538d560012012c053024201ea010c24f01dd00160068019000a015c04586a9004a0394010810f00d2024420085590b9205f41fc834f0051008600c80570116018c01280e50042008c12780df24f101a604f92cf014100a6011824f01d5001602b80190052022407280252906001400c805700522daa032c085020d0016031805701ca003400280bf01aa02b2031c14f00af003401180e5004a093c01b927906f2001c23688c901bd013635580e4807301b4365403780321ab401c402f87f20fdc0be80fd05522572012c019004d00866ab80fd00da041c03182690206064200cc0f7003203f4048855902fa415c35d809a8033019435c80e5003200841fd82a9058200d4312812301d1008635d80650d7201a401086af03e200640728025005e2662012c0350c4a0d941fe82a901d1008603280210d96019409180650432070408c86b901ca003401180df1e5a021a010c01900ca1ad403480250d721c3c38b83fd24ca0aa415e80570186035c858820d131602741c69053028a008401b815f009a47ec11e40578e2e49941fe82a90e261c3c00c80650d6a01a435c8d130d76008404a845d0abe013402b829f01a1015e02b839b0501013607280cf0099025600c871700ca01a401283fd057a025404c80370432414a04ac1c5028a042c086402188ce042200cc0652612019403480250132025400c810101b603fc01040db80ca01a401280990032040404a81f101b6052409288a4803301dc00c80fb006d036e0328069004a1ae407686b501ca1abc0808ee91cf607c401a9453029211a406d8d1306321c4404f809b0cfa1b7c067801681db04a4032c12b00ca053c04d808f012203b408380190a66059c3e583fb05d2070a076c6b901ca154403680870b3a4cca032c6af01fa05f40a7809b011e00d403280ec825703dc095814f013504ae346808f09fe04ac032c065012104ae0438555021e418204ec18d09be226c04e412981fa048e10c809c816b05f409140a7878602d434680e30c521a5415492a101c1028e053821b0145049607d8106822b008c013824f0229048ea7980fc822f22dc08b804f001a0476011812100a1045e3dc8086809f087c027861a822b00d40138ca90125044e03e9318822301b42bf410f811e178404840ada12602b2086c5c10acd04262e084fa8033175c00c41078bb60062082c18f0031040e2798018820317cc00c40ff8bea006207ec195003103ee2b18018805b0e8c01640f98b6615f207bc6af006903d68a0808881e71adc07240ef801a008a03ec35306a201f2076c08729e6026a075c373004503a698a809a81cf064c00c4065806a4cf40328018801f07ec0074011802234ba072c0111b690156008805480c3004403040678022019a025c01100950136008804c8013004400440e3802236f2070c01104f9037e008826281bb004487940d580222d12069c0110ca5034600880e8819f004433840cd802209ea065c01117cd0326008883c818f004455b40c5802227ba060c01113d502fe0088b62817b004460340bb8022319205cc011177d02de0088a5e8163004453a40af80222c8a056c01116a902ae0088bce8153004457640a580222ab2050c01118e5027e0088dc4813700446884093802230ea048c0111af5023e0088da481130044601408780223532041c011183901fe0088aa680fb00445c7407b8022308203cc0111541014e0088a2080a3004453c404580222872021c0111a9100e6008809b0d6e36d201ac0111b85002e39381fb06a21e94851837504960944200840b0812046c21c831f0652002c15e803500320e8400340358ab2184481c870b0a82115401c40218572036a00fc011001a008c19e8027003e36d412780211a9a00d484e90c714f100d601085b9000d009e0088b04803f00441a38d4d004e19c4318800d003e008a010c011068e353400680230ce20084318801f004f00441a386710d7e52d40068023023204840b78a788043004400683470046353433880210232048453c934d07b6001c126816e804300446da833d1e8e001c01080d1049e0f6c126837706a20222011c0111711006e00886531fed00460088331008a010c03a8011006a04b4123805300a2009c00d8023142a2fc454d89b51771014e357805280ef105c00c406d8aba006201ac00700a61abc0368077004e10dc01a4077829a010a028c00700a201b6459804280a300440138051008601d4096824700da01dc3d2829680db1ee40214051808628040034045808a1aac028404380f2010c0588247208601b2021c07900f602c4123859f00da010c4f1407b80da01e400880b128d22f42037c3c300dd01e6008802717ea1c84246873880db0044036800d1d9d01de006802716f901d6108800680e749cc00c40718baa0062037c415268500c69fc8018804f009c0088007162600c2036c00d117501ae0cf800680d3087c14d402d828e179c104857f005a04c40a1815480af3f8c7f085c31e6501565c48353187500ce2368883000d00ae992826f14f5009e008820e80170fdc1fd834f02fa002c1b94023841e) (q (ReplayFast.packedGroup 6 0x4a9429f8018801b0014028801f0136001c01080011bba220c0f98013012610d40068027002202345a083e70361003635a800500a2000c072801f013603040108001013e0054013800b001a024c011805506ea444400e8025023e046c125855100da101401b808b2849005600282d30029004e0028051003e026c001800b004e023400880e5004211b403182990d52027a002c001000e004c04785ab000a01b49234005800a0004003801f0026023c00680550046024c072809b06ea444408c801112161abc23686b5006a052c04f401380520014001801b0196024c0108405080e007c04d80010122030400385b3027625fc252811100ae008c009861109a6151402e4029800a000c00d80cb012600842028407003e026c00080910182001c0fe85b3027625fc252811100ae008c00984d300b9006e002802101ca024c00f809b0c06000404880c50182001c2d9813b12fe00b408880570036008c02a810f22f2429c269822b086610d48d980290302198200ac0150041009601d84348043000c050401d910a000200ac00d00a2039400a809e80334a945a086630c9a4b5407886270ee5005e0288027013602340088003014210040008033011e2d04154922302fa0f9c006809300be03aa008c02700420392001c0010f72001c04880010022000c049808f1a52280402840118002001c0018011001a008c2d981130221000e00e86bb00061abc00e4003806a003400e80230022005c048808f013e026c0348003021e45e2001c0190002012c001401d800201d400c80170002023c04f809b004e01444ec8b1f000d00460628011002e09d401e8006803716cc2af8835107e068200bc3470022001c00080c50b660f6c16882a5098e12ba008c0170d6a009c00886b1002d004600b93a5001a0394008801b002e1ad4011809b00a251bc0638893067d006e3598017802200d4067801f0036039404f809b025e005a00dc011003e007406786dd00020f6c00d401f80ea000200dc8b3003500763dc800080231aac072800d0d521abc011812f0b2e009a007c06d00e1000600080ee80070ddc123802a8003000c0288091010e00040909299011d000600088c700020074037836f0002045c00e83790022003c374807f00c21aac13a8035019e029a00ec06b000100461a9801d06ea000c000811700210076001836f00f5000e00182250001000e000804f010e023c00e80190006007c0128001293e3d1c08c802f04da085c1ed86b70146071a017c21707b62bec35b89970891009600786e9005d007e355801c8007007400182470d5600d435b800f0dd2006400083db042e0a9c18f8345003e1bdc0668025193605f49b24025985e150c0414003803a006400786e900020f6c01280030d5600be06780e0803b02b4003800f01ca204c07180050002009401e801d0875009603e935302dd003e01f800f005e03bc1238024807f027c00086b5005e03bc4498079008900be00093a5013d003e04f83570003003c0178001008602c402380dd28be3d1c236859b099e001a000c0a1005e021c00080ef00a2508c0494037865207e421c4001805e014401b809b001a003c00086b701ca00560118015004d00de043800f005e014401b8093284603ba01bc0a10002009c193808d007e0aa401b808922824b3c9418022806f0d9496784010ba20ffca2e8022805f003c020805b006e0284043809b00b2009c0268035259e1004029809306ca00ba029c0a100b2009c01a832707c60034011811500ce0392026c04100a6024c0269111094a008a026c037001e0104043809b00b2009c02680ee80b3002c049800d0046444412386af006a0164320836d111e04ba01bc6ad0d7600d4006803700b6009c1578023014202148194037806e024a02dc00f013d01060208037003203bc043809b012a086408c805a808302840658093044203ba007c087001a008c35880e5001e444412786b5004d003e358800f0126517c0028050801f003c02086b501490106007800d015e010404c80bd01564442020c00d001e31640648c612532027405d400f81de1ad4006800f0152026405a809d008102d635880ad81ca093c01340a9804e180c00c80a90157093c05540a980aa0dca007c6b5010e0274013800d0152008c0078050815300345bb80b70152526c055c6b101c902762368a85000d02663588004801f04840074025a22200941bc404982fa13440834013a1ae28148449111009216cc1a985690346491c52881270aa20394009818320ae523c15a92348117101c1f3808a812f04642d9811080970464025408b89ae1732026c24f0099012e025811900da04442c0859b0b6611b4069850f0a1206ac26880b702e601c2025c543248a1844025401980a60064045407b8122021c03d929880b31ae4072404b80da345a015c09700171ad4000c6af0002012c005400186ca0002005c099013e00d4044800d0122006406080a100a21ae407280230056002c04740018d72006407280a100a2026404f8035070e0034011809d05525034a7180cf0d861b1414687bb080210cc21a832903ea0164000409d8d72039400c80a100a251341fe83f712ca05f42008433086a0c7c00491612186091c4404099813a003404c40018792000204ec09f0d72039404e80e325de1aec06f409d803201440068023010e) (ReplayFast.packedGroup 3 0x44400880e700ee041c2999183037e02cc86188d480230004002800b00da004412d400d8002002c036800d00230204032400d800204cc12d80048017002400f8027013e024404d93df03e60014355803522f2177c30d810e80131ac4002c00d011e00140288003000202440038011004e002c0498d2900da03e400080030022009c0058093000a0144006808f012234a400480070026025c0d740138042007c04d800500a2003404780030022009c005809300020244694806d08da004c004843503520f941ba80ee8027488c024850c80230b4c008800500060034004808f00a2039400f809b0182008421a80171056))) (q (ReplayFast.packedGroup 2 0x44082801f0002004c006813b000201cc0e394cb001d003600580010006001403686b100260044082800d036e06e403987b3042a003c06c8248801f001400094750bfe003a009c001001600e2008c00b003e00040368031020e4f3434b400d8002002c0368005001a121c34b400d8002002c036801f001a) (q (ReplayFast.packedGroup 1 0xf840004003800225e4003400180021ae400240018006028400280090002002c0368283000d0026004800d004e023c02893bf013d003600286ab0016) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35904 : (runProg 6 (evenMask 217) (s35904,get4 s35904 0) p35904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4085 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h68 h76 h84 h104 h107 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R (R Z7768 u28 28) u116 116),(R u1 Z3 1)⟩,⟨(R Z780 u12 12),Z4939,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1553,(R (R Z5507 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6771 u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4264,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z942 u20 20),(R Z5199 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1740,(R Z5661 u36 36),Z1740,Z1740⟩,⟨Z2668,Z6926,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z396 1),Z4463,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1143 7),Z5310,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,Z5743,Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z7248 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z615,(R Z4600 u107 107),Z615,Z615⟩,⟨(R Z1338 u122 122),Z5413,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5822 u63 63) u127 127),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3422,Z7565,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4056,(R Z7809 u104 104),(R u65 Z22 65)⟩,⟨(R u76 Z801 76),Z4977,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1591,Z5549,Z1591,Z1591⟩,⟨Z2507,(R Z6818 u68 68),Z2507,Z2507⟩⟩,⟨⟨Z295,(R (R Z4310 u63 63) u127 127),Z295,Z295⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5220,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1762,(R (R (R (R Z5679 u36 36) u63 63) u107 107) u127 127),Z1762,Z1762⟩,⟨Z2757,(R Z6972 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z459,(R Z4492 u36 36),Z459,Z459⟩,⟨Z1184,Z5344,Z1184,Z1184⟩,⟨(R u7 Z1986 7),Z5764,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z7314,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z651,Z4644,Z651,Z651⟩,⟨Z1375,(R Z5446 u36 36),Z1375,Z1375⟩,⟨Z2248,Z5850,Z2248,Z2248⟩,⟨Z3475,Z7612,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z5012 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5593 u36 36),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2560,(R Z6855 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z319 71),Z4360,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,(R (R (R Z5257 u36 36) u63 63) u127 127),Z1058,Z1058⟩,⟨(R Z1817 u107 107),(R Z5698 u36 36),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2826,Z7002,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z482 76),Z4532,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1222,Z5369,Z1222,Z1222⟩,⟨Z2038,(R (R Z5782 u63 63) u127 127),Z2038,Z2038⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7389 u104 104),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4683,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u76 Z1423 76),(R (R Z5463 u63 63) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2295,(R (R Z5870 u63 63) u127 127),Z2295,Z2295⟩,⟨Z3547,Z7657,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4220 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z5042,Z899,Z899⟩,⟨(R u65 Z1698 65),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6895,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),Z4412,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1893,(R Z5719 u107 107),Z1893,Z1893⟩,⟨Z2874,Z7070,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z576 76),Z4572,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1270 121),(R Z5387 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,(R Z7452 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z736 71),Z4716,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5487 u63 63) u127 127),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2402,(R Z6735 u68 68),Z2402,Z2402⟩,⟨Z3661,(R Z7742 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3818,Z7776,(R u1 Z7 1)⟩,⟨(R Z784 u12 12),Z4950,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1558,(R (R Z5520 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2463,(R (R Z6783 u28 28) u68 68),Z2463,Z2463⟩⟩,⟨⟨Z263,(R Z4278 u107 107),Z263,Z263⟩,⟨(R u84 Z948 84),Z5204,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1749,(R Z5666 u36 36),Z1749,Z1749⟩,⟨(R (R Z2690 u20 20) u36 36),Z6937,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4470 u36 36),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),Z5317,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5747,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R Z7254 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z623,(R Z4612 u107 107),Z623,Z623⟩,⟨Z1353,(R (R Z5417 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2196,Z5833,Z2196,Z2196⟩,⟨Z3428,(R Z7578 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4072,Z7822,(R u65 Z26 65)⟩,⟨Z808,(R (R Z4990 u63 63) u127 127),Z808,Z808⟩,⟨(R Z1603 u127 127),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2518 57),(R (R Z6839 u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4322 u36 36),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,(R Z5238 u107 107),Z1023,Z1023⟩,⟨(R Z1787 u36 36),(R Z5684 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 (R u118 Z2800 118) 126),(R Z6977 u104 104),(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4499 u36 36),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1202,(R Z5353 u36 36),Z1202,Z1202⟩,⟨(R u7 Z1993 7),Z5769,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R Z7333 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,Z4659,Z657,Z657⟩,⟨Z1379,(R Z5450 u36 36),Z1379,Z1379⟩,⟨(R (R Z2268 u12 12) u36 36),Z5855,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3500,Z7634,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z869,Z5018,Z869,Z869⟩,⟨(R (R Z1658 u94 94) u128 128),Z5606,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6882 u68 68),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4367 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,(R (R Z5267 u63 63) u127 127),Z1070,Z1070⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5702 u36 36),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R Z2847 u63 63),Z7010,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z486,Z4544,Z486,Z486⟩,⟨(R u84 Z1227 84),(R Z5373 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2052 u36 36),Z5786,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3318,(R Z7413 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z705,(R (R Z4689 u63 63) u127 127),Z705,Z705⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5468,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6714 u68 68),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3610,Z7672,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4228,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z5047,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1704 65),Z5639,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R Z6899 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),(R Z4424 u36 36),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u118 Z1112 118),Z5292,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z1899,Z5728,Z1899,Z1899⟩,⟨Z2878,Z7081,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z584 76),Z4579,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1277 121),Z5391,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2136,Z2136⟩,⟨Z3378,Z7478,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4728 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5491,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2408,(R Z6752 u68 68),Z2408,Z2408⟩,⟨Z3689,(R Z7751 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R Z7788 u104 104),(R u1 Z14 1)⟩,⟨(R u76 Z791 76),Z4956,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1577 u63 63),(R Z5525 u36 36),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6803 u68 68),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z269,Z4292,Z269,Z269⟩,⟨Z961,Z5211,Z961,Z961⟩,⟨Z1753,(R Z5670 u36 36),Z1753,Z1753⟩,⟨Z2738,(R Z6944 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z428 65),(R Z4476 u36 36),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),Z5321,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u118 Z1956 118),(R (R Z5752 u63 63) u127 127),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u121 Z2957 121),Z7287,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,(R (R (R Z4619 u63 63) u107 107) u127 127),Z631,Z631⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5430 u63 63) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2206,Z5838,Z2206,Z2206⟩,⟨Z3445,(R Z7591 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,Z7850,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z4997 u36 36),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z5575,Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R (R Z6844 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4331,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1034,(R Z5247 u36 36),Z1034,Z1034⟩,⟨Z1792,(R Z5690 u36 36),Z1792,Z1792⟩,⟨(R u126 (R u118 Z2809 118) 126),(R Z6992 u28 28),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨Z472,(R Z4506 u36 36),Z472,Z472⟩,⟨(R Z1207 u20 20),(R Z5358 u36 36),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2016 71),(R (R Z5773 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,(R Z7343 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4667,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1387,Z5454,Z1387,Z1387⟩,⟨Z2282,Z5860,Z2282,Z2282⟩,⟨Z3506,(R (R Z7647 u28 28) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z884,(R Z5024 u107 107),Z884,Z884⟩,⟨(R u1 Z1668 1),Z5610,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2596,Z6887,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z328 71),Z4380,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1075,Z5273,Z1075,Z1075⟩,⟨Z1871,(R (R (R Z5707 u36 36) u63 63) u127 127),Z1871,Z1871⟩,⟨(R Z2851 u63 63),(R Z7027 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4556 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1239 57),Z5378,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R Z5790 u107 107),Z2083,Z2083⟩,⟨Z3323,(R Z7429 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),Z4698,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u76 Z1432 76),(R (R Z5472 u63 63) u127 127),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2334,(R Z6718 u68 68),Z2334,Z2334⟩,⟨Z3633,Z7686,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4240,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z909,Z5052,Z909,Z909⟩,⟨Z1720,(R (R Z5651 u63 63) u127 127),Z1720,Z1720⟩,⟨Z2659,Z6911,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),Z4440,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u118 Z1121 118),Z5299,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z1909,Z5734,Z1909,Z1909⟩,⟨Z2897,(R Z7158 u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4585 u63 63) u127 127),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1296,Z5399,Z1296,Z1296⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z5811 u107 107),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3385,(R Z7491 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),Z4921,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1485,Z5496,Z1485,Z1485⟩,⟨(R Z2426 u63 63),(R Z6757 u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3694,(R Z7756 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R Z7794 u116 116),(R u1 Z18 1)⟩,⟨(R u76 Z797 76),Z4962,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1582,(R Z5530 u36 36),Z1582,Z1582⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6811 u68 68),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z290,Z4304,Z290,Z290⟩,⟨(R u84 Z1001 84),Z5215,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1758,(R (R Z5675 u36 36) u107 107),Z1758,Z1758⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6957 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z440,(R Z4484 u36 36),Z440,Z440⟩,⟨(R u71 Z1172 71),Z5327,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5758 u107 107),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7301,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z646,Z4632,Z646,Z646⟩,⟨Z1370,(R (R Z5442 u63 63) u127 127),Z1370,Z1370⟩,⟨(R Z2213 u171 171),(R (R Z5842 u63 63) u127 127),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3469,(R (R Z7595 u28 28) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,(R Z4088 u107 107),Z35,Z35⟩,⟨(R u65 Z843 65),Z5002,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5585 u63 63) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),(R Z6848 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4340,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,(R Z5253 u36 36),Z1051,Z1051⟩,⟨(R Z1813 u107 107),(R Z5694 u36 36),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z6997 u28 28),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4516,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1215 84),Z5363,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2022 71),(R (R Z5778 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7359 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z680,(R (R Z4672 u63 63) u127 127),Z680,Z680⟩,⟨Z1391,Z5458,Z1391,Z1391⟩,⟨(R u76 Z2286 76),Z5866,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3524,Z7652,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4208 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),Z5036,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1689 65),(R (R Z5616 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z6891 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z332 71),Z4396,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R Z5279 u107 107),Z1082,Z1082⟩,⟨Z1877,Z5714,Z1877,Z1877⟩,⟨Z2863,Z7059,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z525 76),Z4563,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1248 57),(R Z5382 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z7447 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4707 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u76 Z1436 76),(R Z5477 u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6722 u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3645,(R Z7737 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4248,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,(R (R Z5056 u63 63) u127 127),Z935,Z935⟩,⟨(R Z1734 u36 36),(R Z5655 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2663 u116 116),Z6920,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4452,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u7 Z1135 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1921,Z5739,Z1921,Z1921⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7195,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4592 u107 107),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5404,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2171,(R (R (R Z5815 u63 63) u107 107) u127 127),Z2171,Z2171⟩,⟨Z3412,Z7509,Z3412,Z3412⟩⟩,⟨⟨Z772,Z4932,Z772,Z772⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5502 u63 63) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2449 u107 107),(R Z6764 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3750,(R Z7763 u28 28),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,Z7773,(R u1 Z4 1)⟩,⟨(R Z781 u12 12),Z4941,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1554,(R (R Z5508 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2454,(R Z6773 u68 68),Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4268 u36 36),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,Z5200,Z943,Z943⟩,⟨Z1741,(R (R (R Z5662 u36 36) u63 63) u127 127),Z1741,Z1741⟩,⟨Z2671,Z6931,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z398 1),Z4464,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1928,Z5744,Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z7251 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z618,(R Z4602 u107 107),Z618,Z618⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5414 u63 63) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5823,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3424,(R Z7568 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4060,(R Z7818 u104 104),(R u65 Z23 65)⟩,⟨(R u76 Z802 76),(R (R Z4978 u63 63) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1600,(R (R Z5550 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u57 Z2509 57),(R Z6821 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z296,(R (R Z4311 u63 63) u127 127),Z296,Z296⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R Z5221 u63 63) u127 127),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1763,(R Z5680 u36 36),Z1763,Z1763⟩,⟨Z2758,Z6973,Z2758,Z2758⟩⟩,⟨⟨Z460,(R Z4494 u36 36),Z460,Z460⟩,⟨Z1191,Z5350,Z1191,Z1191⟩,⟨(R u7 Z1987 7),Z5765,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),(R Z7322 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z652,(R (R Z4648 u63 63) u127 127),Z652,Z652⟩,⟨Z1376,(R Z5447 u36 36),Z1376,Z1376⟩,⟨Z2254,(R (R Z5851 u63 63) u127 127),Z2254,Z2254⟩,⟨Z3489,(R Z7621 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4108,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z5014,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5595 u36 36),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2563,(R Z6868 u68 68),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z320 71),Z4362,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,(R Z5259 u107 107),Z1060,Z1060⟩,⟨Z1846,(R Z5699 u36 36),Z1846,Z1846⟩,⟨Z2828,Z7003,Z2828,Z2828⟩⟩,⟨⟨Z483,Z4536,Z483,Z483⟩,⟨Z1224,Z5370,Z1224,Z1224⟩,⟨Z2044,Z5783,Z2044,Z2044⟩,⟨(R (R Z3121 u116 116) u122 122),Z7392,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4684,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1425 84),(R Z5464 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2310,(R (R Z5871 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3550,(R Z7658 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4223,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),Z5043,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1700 65),(R (R Z5631 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u179 179),(R Z6896 u104 104),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u7 Z337 7),Z4414,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5285,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1894,(R Z5722 u107 107),Z1894,Z1894⟩,⟨(R Z2875 u127 127),Z7073,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z578 76),Z4575,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1271 121),(R Z5388 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z5802 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,Z7458,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4717 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1447,Z5488,Z1447,Z1447⟩,⟨Z2403,(R Z6745 u68 68),Z2403,Z2403⟩,⟨Z3663,(R Z7745 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3820,Z7779,(R u1 Z9 1)⟩,⟨(R u76 Z785 76),(R (R Z4951 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1559,(R Z5521 u36 36),Z1559,Z1559⟩,⟨Z2472,(R Z6790 u68 68),Z2472,Z2472⟩⟩,⟨⟨Z265,(R Z4280 u107 107),Z265,Z265⟩,⟨(R u84 Z950 84),Z5206,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1750,(R Z5667 u36 36),Z1750,Z1750⟩,⟨(R (R Z2691 u20 20) u36 36),Z6939,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4472 u36 36),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R Z5318 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5748,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7255 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z625,(R Z4614 u107 107),Z625,Z625⟩,⟨Z1358,(R Z5419 u36 36),Z1358,Z1358⟩,⟨Z2197,(R (R Z5834 u63 63) u127 127),Z2197,Z2197⟩,⟨Z3430,(R Z7588 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4074 u36 36),(R Z7834 u104 104),(R u65 Z28 65)⟩,⟨Z811,(R Z4992 u36 36),Z811,Z811⟩,⟨(R Z1604 u127 127),Z5566,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2522 57),(R (R Z6841 u28 28) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4324 u36 36),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1027,Z5240,Z1027,Z1027⟩,⟨(R Z1788 u36 36),(R (R (R Z5686 u36 36) u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z6978,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4500 u36 36),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1203 u20 20),(R (R Z5354 u36 36) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),Z5770,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z7336,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,Z4660,Z663,Z663⟩,⟨Z1384,(R Z5451 u36 36),Z1384,Z1384⟩,⟨Z2279,(R (R Z5856 u63 63) u127 127),Z2279,Z2279⟩,⟨Z3501,Z7637,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4116,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z873,(R (R Z5020 u63 63) u127 127),Z873,Z873⟩,⟨Z1659,(R (R Z5607 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6884,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4368 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,(R Z5268 u107 107),Z1072,Z1072⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R (R Z5704 u36 36) u63 63) u127 127),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2848,Z7016,Z2848,Z2848⟩⟩,⟨⟨Z491,(R (R Z4551 u63 63) u127 127),Z491,Z491⟩,⟨Z1228,Z5374,Z1228,Z1228⟩,⟨(R Z2053 u36 36),(R (R Z5787 u63 63) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3319,(R Z7418 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4691 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1429 84),Z5469,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6715 u68 68),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3611,(R Z7673 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4231,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z905 84),Z5048,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1706,(R (R Z5642 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2656,Z6900,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),Z4428,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,Z5294,Z1114,Z1114⟩,⟨Z1902,Z5730,Z1902,Z1902⟩,⟨Z2884,(R Z7097 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z585 76),Z4580,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1279 121),Z5395,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,(R Z5807 u107 107),Z2138,Z2138⟩,⟨Z3380,(R Z7480 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4729 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5492,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2412,(R (R Z6754 u28 28) u68 68),Z2412,Z2412⟩,⟨Z3690,(R (R Z7752 u28 28) u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R (R Z7789 u104 104) u116 116),(R u1 Z15 1)⟩,⟨Z794,(R Z4957 u107 107),Z794,Z794⟩,⟨(R Z1579 u63 63),(R Z5526 u36 36),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6806 u68 68),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z270,Z4296,Z270,Z270⟩,⟨Z969,Z5212,Z969,Z969⟩,⟨Z1754,(R (R (R Z5671 u36 36) u63 63) u127 127),Z1754,Z1754⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6945,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4478 u36 36) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),Z5323,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,(R Z5754 u107 107),Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7295,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,(R (R (R Z4620 u63 63) u107 107) u127 127),Z632,Z632⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5431 u36 36),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2207,Z5839,Z2207,Z2207⟩,⟨Z3446,(R (R Z7592 u28 28) u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4085 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R Z4999 u36 36),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5576 u63 63) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R (R Z6845 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4332,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1044,(R Z5248 u36 36),Z1044,Z1044⟩,⟨Z1794,(R Z5691 u36 36),Z1794,Z1794⟩,⟨(R u126 (R u118 Z2812 118) 126),(R Z6993 u28 28),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨Z473,(R Z4507 u36 36),Z473,Z473⟩,⟨(R u84 Z1209 84),(R Z5360 u36 36),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2018 71),Z5774,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3079,(R Z7354 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4668,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1388,(R Z5455 u107 107),Z1388,Z1388⟩,⟨(R u76 Z2283 76),(R (R Z5861 u63 63) u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3517,(R Z7648 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R Z5025 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1672 1),Z5613,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6888,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z4384,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z5274,Z1076,Z1076⟩,⟨Z1873,(R Z5708 u107 107),Z1873,Z1873⟩,⟨Z2852,(R Z7028 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z515 u12 12),Z4560,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1242 57),Z5379,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z5792 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,(R Z7439 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),Z4702,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1433,(R Z5474 u107 107),Z1433,Z1433⟩,⟨Z2336,(R Z6719 u68 68),Z2336,Z2336⟩,⟨Z3641,(R Z7723 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4243,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z910,(R (R Z5053 u63 63) u127 127),Z910,Z910⟩,⟨Z1729,(R (R Z5652 u63 63) u127 127),Z1729,Z1729⟩,⟨(R Z2660 u116 116),(R Z6915 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4443,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1123 u94 94),Z5301,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1914,Z5736,Z1914,Z1914⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7178 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4586 u63 63) u127 127),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5400,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z5812 u107 107),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3386,(R Z7502 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z758,Z4922,Z758,Z758⟩,⟨Z1487,Z5497,Z1487,Z1487⟩,⟨Z2429,(R Z6758 u68 68),Z2429,Z2429⟩,⟨Z3696,(R (R Z7757 u28 28) u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,Z7795,(R u65 Z19 65)⟩,⟨Z798,Z4963,Z798,Z798⟩,⟨Z1584,(R (R (R Z5531 u36 36) u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6812 u68 68),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z291,Z4306,Z291,Z291⟩,⟨(R u84 Z1007 84),Z5216,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1759,(R (R Z5676 u36 36) u107 107),Z1759,Z1759⟩,⟨(R u118 Z2748 118),(R Z6961 u28 28),(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨Z446,(R Z4486 u36 36),Z446,Z446⟩,⟨(R u71 Z1174 71),Z5338,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,(R Z5759 u107 107),Z1977,Z1977⟩,⟨Z3018,(R Z7302 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z647,Z4635,Z647,Z647⟩,⟨Z1372,(R Z5443 u36 36),Z1372,Z1372⟩,⟨Z2242,Z5844,Z2242,Z2242⟩,⟨Z3470,(R Z7596 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z5008,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1637,(R (R Z5586 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6850 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,(R Z5254 u36 36),Z1053,Z1053⟩,⟨Z1814,(R Z5695 u36 36),Z1814,Z1814⟩,⟨(R u126 (R u118 Z2818 118) 126),(R Z6998 u28 28),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4520 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1217,(R Z5364 u107 107),Z1217,Z1217⟩,⟨(R u71 Z2023 71),Z5779,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7363,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z683,Z4674,Z683,Z683⟩,⟨Z1392,Z5459,Z1392,Z1392⟩,⟨(R u76 Z2287 76),(R (R Z5867 u63 63) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3525,Z7653,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z4211,Z88,Z88⟩,⟨(R u84 Z894 84),Z5037,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1692 65),(R Z5618 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6892,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z333 71),Z4400,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,(R Z5281 u107 107),Z1088,Z1088⟩,⟨Z1879,Z5715,Z1879,Z1879⟩,⟨Z2864,Z7062,Z2864,Z2864⟩⟩,⟨⟨(R Z545 u107 107),Z4564,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1251 57),(R Z5383 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2100 57),(R Z5796 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,(R (R Z7448 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4708 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5478 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6725 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3647,(R Z7738 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z938 u20 20),Z5193,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1735 u36 36),(R Z5656 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2664 u116 116),(R Z6922 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z387,Z4455,Z387,Z387⟩,⟨(R u7 Z1137 7),Z5307,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1922,Z5740,Z1922,Z1922⟩,⟨(R u118 Z2908 118),(R Z7197 u104 104),(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4594 u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1322,Z5406,Z1322,Z1322⟩,⟨Z2177,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2177,Z2177⟩,⟨Z3413,(R Z7525 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z774,Z4933,Z774,Z774⟩,⟨(R (R Z1497 u94 94) u125 125),Z5503,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6766 u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3753,(R (R Z7764 u28 28) u116 116),Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R Z7774 u116 116),(R u1 Z5 1)⟩,⟨Z782,Z4947,Z782,Z782⟩,⟨Z1555,(R Z5509 u36 36),Z1555,Z1555⟩,⟨Z2459,(R Z6776 u68 68),Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4272,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z945 84),Z5201,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1743,(R (R Z5663 u36 36) u107 107),Z1743,Z1743⟩,⟨Z2677,Z6934,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4466 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R (R Z7252 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z620,(R Z4608 u107 107),Z620,Z620⟩,⟨(R (R Z1340 u94 94) u122 122),Z5415,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2191,(R (R Z5827 u63 63) u127 127),Z2191,Z2191⟩,⟨Z3425,Z7571,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4064,Z7820,(R u65 Z24 65)⟩,⟨(R u76 Z803 76),(R Z4982 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1601 u127 127),(R Z5553 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2512 57),(R Z6823 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z297,(R (R Z4312 u63 63) u127 127),Z297,Z297⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z5226 u107 107),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1764,(R Z5681 u36 36),Z1764,Z1764⟩,⟨Z2761,Z6975,Z2761,Z2761⟩⟩,⟨⟨(R Z461 u12 12),(R Z4496 u36 36),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1196,(R (R Z5351 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u7 Z1990 7),Z5766,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z7323,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z653,Z4651,Z653,Z653⟩,⟨Z1377,(R Z5448 u36 36),Z1377,Z1377⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5852 u63 63) u127 127),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3491,Z7622,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4112,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,Z5015,Z859,Z859⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5596 u36 36),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2564,(R Z6871 u68 68),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z321 71),Z4364,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,Z5264,Z1064,Z1064⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5700 u36 36),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2829,Z7005,Z2829,Z2829⟩⟩,⟨⟨Z484,Z4539,Z484,Z484⟩,⟨(R u84 Z1225 84),Z5371,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2045,Z5784,Z2045,Z2045⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7396,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4686,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u76 Z1426 76),Z5466,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2313,(R (R Z5872 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3551,Z7659,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4224,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),Z5044,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1701 65),Z5636,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z6897,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4420 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,Z5290,Z1103,Z1103⟩,⟨Z1897,(R Z5723 u107 107),Z1897,Z1897⟩,⟨(R Z2876 u127 127),Z7076,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z579 76),Z4576,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1274 121),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z5803 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R Z7469 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4720 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1459,Z5489,Z1459,Z1459⟩,⟨Z2405,(R Z6748 u68 68),Z2405,Z2405⟩,⟨Z3665,(R Z7748 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,Z7784,(R u1 Z12 1)⟩,⟨Z788,(R Z4954 u36 36),Z788,Z788⟩,⟨Z1564,(R Z5522 u36 36),Z1564,Z1564⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6794 u68 68),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z267,Z4284,Z267,Z267⟩,⟨(R u84 Z952 84),(R (R Z5207 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1751,(R Z5668 u36 36),Z1751,Z1751⟩,⟨Z2719,Z6940,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z424 65),(R Z4474 u36 36),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),Z5319,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5749 u63 63) u127 127),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),(R Z7256 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z628,(R Z4616 u107 107),Z628,Z628⟩,⟨Z1360,Z5428,Z1360,Z1360⟩,⟨Z2198,(R (R Z5836 u63 63) u127 127),Z2198,Z2198⟩,⟨Z3441,(R Z7589 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4076 u36 36),(R Z7842 u116 116),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4995 u36 36),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1605 u127 127),Z5570,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2524 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4328,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1030,Z5245,Z1030,Z1030⟩,⟨(R Z1790 u36 36),(R Z5688 u36 36),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 (R u118 Z2806 118) 126),Z6979,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4502 u36 36),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1205 u20 20),(R Z5356 u36 36),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1996 7),Z5771,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z7337,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4664,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1385,(R Z5452 u36 36),Z1385,Z1385⟩,⟨Z2280,Z5858,Z2280,Z2280⟩,⟨Z3503,(R Z7643 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4120 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z881,(R Z5022 u107 107),Z881,Z881⟩,⟨(R u1 Z1663 1),(R Z5608 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6885,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z326 71),Z4372,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,Z5269,Z1073,Z1073⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5705 u36 36),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R Z2849 u63 63),(R Z7025 u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z493,(R (R Z4552 u63 63) u127 127),Z493,Z493⟩,⟨Z1232,Z5375,Z1232,Z1232⟩,⟨(R Z2055 u36 36),(R (R Z5788 u63 63) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3321,(R Z7424 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4692 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u76 Z1430 76),Z5470,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6716 u68 68),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3613,Z7675,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4236,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z906 84),Z5049,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1712,(R (R Z5646 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2657,Z6905,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z4432,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u118 Z1115 118),Z5296,(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z1903,(R (R Z5731 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2885,Z7142,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z588 76),Z4582,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1280 121),(R (R Z5396 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,(R Z5808 u107 107),Z2140,Z2140⟩,⟨Z3382,(R (R Z7481 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4730 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5493 u63 63) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2423,(R Z6755 u68 68),Z2423,Z2423⟩,⟨Z3691,(R Z7753 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7790 u104 104),(R u1 Z16 1)⟩,⟨(R u76 Z795 76),Z4960,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1580,(R Z5527 u36 36),Z1580,Z1580⟩,⟨Z2487,(R (R Z6808 u28 28) u68 68),Z2487,Z2487⟩⟩,⟨⟨Z287,Z4300,Z287,Z287⟩,⟨(R u84 Z997 84),(R Z5213 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1755,(R (R Z5673 u36 36) u107 107),Z1755,Z1755⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6947,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4479 u36 36) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),Z5324,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u118 Z1960 118),(R Z5756 u107 107),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u121 Z2962 121),(R Z7297 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,Z4624,Z635,Z635⟩,⟨Z1368,Z5433,Z1368,Z1368⟩,⟨(R Z2210 u171 171),Z5840,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3447,(R Z7593 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4086 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R Z5000 u36 36),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5580 u63 63) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4334 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1046,(R (R Z5249 u36 36) u107 107),Z1046,Z1046⟩,⟨Z1797,(R (R (R Z5692 u36 36) u63 63) u127 127),Z1797,Z1797⟩,⟨(R u126 (R u118 Z2813 118) 126),(R Z6995 u28 28),(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨Z476,(R (R (R Z4510 u36 36) u63 63) u127 127),Z476,Z476⟩,⟨Z1212,(R Z5361 u36 36),Z1212,Z1212⟩,⟨(R u71 Z2019 71),Z5775,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7355 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4669 u63 63) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1389,Z5456,Z1389,Z1389⟩,⟨(R u76 Z2284 76),(R (R Z5862 u63 63) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3519,(R (R Z7650 u28 28) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4204,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R Z5026 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1678 1),Z5614,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,Z6889,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z330 71),(R Z4388 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,Z5275,Z1077,Z1077⟩,⟨Z1874,Z5710,Z1874,Z1874⟩,⟨Z2857,Z7031,Z2857,Z2857⟩⟩,⟨⟨Z519,Z4561,Z519,Z519⟩,⟨(R u57 Z1244 57),Z5380,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R Z5793 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z7443,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),Z4704,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5475 u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6720 u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3642,(R Z7734 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,Z4244,Z194,Z194⟩,⟨Z915,Z5054,Z915,Z915⟩,⟨Z1731,(R Z5653 u36 36),Z1731,Z1731⟩,⟨(R Z2661 u116 116),Z6916,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4447,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R (R Z5302 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1919,(R (R Z5737 u63 63) u127 127),Z1919,Z1919⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7179,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4587 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5401,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z5813 u63 63) u107 107) u127 127),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3388,Z7506,Z3388,Z3388⟩⟩,⟨⟨Z761,Z4927,Z761,Z761⟩,⟨Z1490,(R (R Z5498 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2431,(R (R Z6759 u68 68) u104 104),Z2431,Z2431⟩,⟨Z3725,(R Z7758 u28 28),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3906,(R Z7796 u116 116),(R u65 Z20 65)⟩,⟨Z799,Z4964,Z799,Z799⟩,⟨Z1585,Z5540,Z1585,Z1585⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6815 u68 68),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨Z293,Z4308,Z293,Z293⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5218,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1760,(R (R Z5677 u36 36) u107 107),Z1760,Z1760⟩,⟨(R u118 Z2749 118),Z6965,(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨Z450,(R Z4490 u36 36),Z450,Z450⟩,⟨(R u71 Z1175 71),(R (R Z5339 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z7308,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z649,Z4636,Z649,Z649⟩,⟨Z1373,(R Z5444 u36 36),Z1373,Z1373⟩,⟨Z2243,(R (R Z5846 u63 63) u127 127),Z2243,Z2243⟩,⟨Z3471,Z7602,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z5009,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1638,(R Z5588 u36 36),Z1638,Z1638⟩,⟨(R u121 Z2550 121),(R Z6852 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4352,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,(R Z5255 u36 36),Z1054,Z1054⟩,⟨(R Z1815 u107 107),(R Z5696 u36 36),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u118 Z2821 118),(R (R Z6999 u28 28) u116 116),(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R u76 Z480 76),Z4524,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1219 84),Z5366,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2024 u104 104),Z5780,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7366,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z689,Z4679,Z689,Z689⟩,⟨Z1421,Z5461,Z1421,Z1421⟩,⟨(R u76 Z2288 76),(R (R Z5868 u63 63) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3545,Z7654,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4215,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z5038,Z895,Z895⟩,⟨(R u65 Z1694 65),(R Z5619 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6893,Z2623,Z2623⟩⟩,⟨⟨Z334,Z4404,Z334,Z334⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5282 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1885,(R (R Z5716 u63 63) u127 127),Z1885,Z1885⟩,⟨(R Z2872 u127 127),(R Z7063 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z573 76),Z4567,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1265 121),(R Z5384 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),(R Z5798 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,(R Z7450 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),Z4711,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1438 84),(R Z5479 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2347 u125 125),(R Z6728 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3649,(R (R Z7739 u28 28) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4252 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),Z5195,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1736 u36 36),(R Z5658 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2665,Z6923,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),Z4456,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z5308,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,Z5741,Z1923,Z1923⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7217 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z599,(R Z4596 u107 107),Z599,Z599⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5407 u63 63) u127 127),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5817,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3415,Z7535,Z3415,Z3415⟩⟩,⟨⟨Z778,Z4935,Z778,Z778⟩,⟨(R (R Z1498 u94 94) u125 125),Z5504,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2451 u127 127),(R Z6767 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3756,(R (R Z7766 u28 28) u116 116),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,Z7775,(R u1 Z6 1)⟩,⟨(R Z783 u12 12),Z4948,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1556,Z5519,Z1556,Z1556⟩,⟨Z2461,(R Z6781 u68 68),Z2461,Z2461⟩⟩,⟨⟨Z247,Z4276,Z247,Z247⟩,⟨(R u84 Z947 84),Z5202,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1746,(R Z5665 u36 36),Z1746,Z1746⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6936 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4468 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),Z5316,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1937,(R (R Z5746 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z7253 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z621,(R Z4611 u107 107),Z621,Z621⟩,⟨Z1341,(R (R Z5416 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2194,(R (R Z5831 u63 63) u127 127),Z2194,Z2194⟩,⟨Z3427,Z7577,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4068,(R Z7821 u116 116),(R u65 Z25 65)⟩,⟨Z804,Z4989,Z804,Z804⟩,⟨(R Z1602 u127 127),(R Z5556 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2516 57),(R Z6826 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z298,Z4320,Z298,Z298⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5233,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1765,(R Z5682 u36 36),Z1765,Z1765⟩,⟨(R Z2771 u125 125),Z6976,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4498 u36 36),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1197,(R Z5352 u36 36),Z1197,Z1197⟩,⟨(R u7 Z1992 7),(R (R Z5767 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z7332,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z654,Z4652,Z654,Z654⟩,⟨Z1378,(R Z5449 u36 36),Z1378,Z1378⟩,⟨(R (R Z2267 u12 12) u36 36),Z5853,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3498,(R Z7633 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,Z5017,Z864,Z864⟩,⟨(R Z1657 u128 128),(R (R (R Z5597 u36 36) u63 63) u127 127),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2576,(R Z6878 u68 68),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4365 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,Z5266,Z1067,Z1067⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R (R Z5701 u36 36) u63 63) u127 127),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2832,Z7006,Z2832,Z2832⟩⟩,⟨⟨Z485,Z4540,Z485,Z485⟩,⟨(R u84 Z1226 84),(R (R Z5372 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2046,(R (R Z5785 u63 63) u127 127),Z2046,Z2046⟩,⟨Z3317,Z7399,Z3317,Z3317⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4688,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1427,Z5467,Z1427,Z1427⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6713 u68 68),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3606,Z7661,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4227,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z5046 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1703 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6898,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),(R Z4423 u36 36),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R (R Z5291 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1898,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1898,Z1898⟩,⟨(R Z2877 u127 127),(R Z7077 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z582 76),Z4577,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1276 121),Z5390,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u107 107),(R Z5804 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3375,(R Z7474 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),Z4722,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1461,Z5490,Z1461,Z1461⟩,⟨Z2406,(R Z6751 u68 68),Z2406,Z2406⟩,⟨Z3670,(R Z7750 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z7785 u116 116),(R u1 Z13 1)⟩,⟨(R u76 Z790 76),Z4955,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1574,(R Z5524 u36 36),Z1574,Z1574⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6795 u68 68),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z268,Z4288,Z268,Z268⟩,⟨Z958,(R Z5210 u36 36),Z958,Z958⟩,⟨Z1752,(R Z5669 u36 36),Z1752,Z1752⟩,⟨Z2735,(R Z6941 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),(R Z4475 u36 36),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),Z5320,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5750,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),Z7262,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,(R (R (R Z4618 u63 63) u107 107) u127 127),Z629,Z629⟩,⟨(R (R Z1363 u28 28) u155 155),Z5429,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2204,(R (R Z5837 u63 63) u127 127),Z2204,Z2204⟩,⟨Z3443,(R Z7590 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4080,(R Z7845 u104 104),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4996 u36 36),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,(R (R Z5571 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2525 57),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4329,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1032,(R (R Z5246 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1791,(R Z5689 u36 36),Z1791,Z1791⟩,⟨(R u126 (R u118 Z2807 118) 126),Z6986,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4504 u36 36),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1206,(R Z5357 u36 36),Z1206,Z1206⟩,⟨(R u7 Z1997 7),Z5772,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7340,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4666,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1386,(R (R (R Z5453 u36 36) u63 63) u127 127),Z1386,Z1386⟩,⟨(R u76 Z2281 76),(R (R Z5859 u63 63) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3505,(R Z7645 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4192,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R Z5023 u107 107),Z882,Z882⟩,⟨(R u1 Z1666 1),Z5609,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6886,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4376 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1074,Z5270,Z1074,Z1074⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z5706 u36 36) u63 63) u127 127),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z2850 u63 63),Z7026,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z512,(R Z4554 u107 107),Z512,Z512⟩,⟨Z1235,Z5376,Z1235,Z1235⟩,⟨(R Z2056 u36 36),(R Z5789 u107 107),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3322,Z7428,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),Z4696,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1431 84),Z5471,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2332,(R Z6717 u68 68),Z2332,Z2332⟩,⟨Z3632,(R Z7676 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4239,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z907,Z5051,Z907,Z907⟩,⟨Z1718,(R (R Z5649 u63 63) u127 127),Z1718,Z1718⟩,⟨Z2658,Z6910,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),(R Z4436 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u118 Z1118 118),(R (R Z5297 u63 63) u127 127),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z1908,Z5732,Z1908,Z1908⟩,⟨Z2888,Z7148,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z591 76),Z4584,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1288,Z5397,Z1288,Z1288⟩,⟨Z2151,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2151,Z2151⟩,⟨Z3384,(R Z7482 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4732 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1484,Z5494,Z1484,Z1484⟩,⟨(R Z2425 u63 63),(R Z6756 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3692,(R (R Z7754 u28 28) u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,Z7791,(R u1 Z17 1)⟩,⟨(R u76 Z796 76),Z4961,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1581,(R Z5529 u36 36),Z1581,Z1581⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6809 u68 68),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z288,Z4302,Z288,Z288⟩,⟨(R u84 Z998 84),Z5214,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1756,(R (R Z5674 u36 36) u107 107),Z1756,Z1756⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6953,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z436,(R Z4482 u36 36),Z436,Z436⟩,⟨(R u71 Z1171 71),(R (R Z5326 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u118 Z1969 118),(R Z5757 u107 107),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u121 Z2963 121),Z7298,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z644,Z4628,Z644,Z644⟩,⟨Z1369,Z5437,Z1369,Z1369⟩,⟨(R Z2212 u171 171),Z5841,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3449,(R Z7594 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4087 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5001 u36 36) u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5582,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2544 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4336 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,(R Z5251 u36 36),Z1049,Z1049⟩,⟨Z1803,(R Z5693 u36 36),Z1803,Z1803⟩,⟨(R u126 (R u118 Z2815 118) 126),(R (R Z6996 u28 28) u104 104),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4512 u36 36) u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1213 84),(R (R (R Z5362 u36 36) u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2021 71),Z5776,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7356 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z679,(R (R Z4670 u63 63) u127 127),Z679,Z679⟩,⟨Z1390,Z5457,Z1390,Z1390⟩,⟨Z2285,(R (R Z5865 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3521,(R Z7651 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4207 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1680 u161 161),Z5615,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2614,Z6890,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z331 71),Z4392,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R (R Z5276 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1876,Z5713,Z1876,Z1876⟩,⟨Z2858,Z7056,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z522 76),Z4562,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1245 57),(R (R Z5381 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2093 57),(R Z5794 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,(R Z7446 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4706 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1435 84),(R Z5476 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6721 u28 28) u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3644,(R Z7735 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4246,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,(R (R Z5055 u63 63) u127 127),Z917,Z917⟩,⟨Z1732,(R (R Z5654 u36 36) u107 107),Z1732,Z1732⟩,⟨(R Z2662 u116 116),Z6919,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4448,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1920,Z5738,Z1920,Z1920⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7185,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4588 u63 63) u127 127),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5402 u63 63) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z5814 u107 107),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3390,(R Z7507 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z768,(R Z4928 u107 107),Z768,Z768⟩,⟨(R (R Z1495 u94 94) u125 125),Z5500,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6761 u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3729,(R (R Z7762 u28 28) u104 104),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R Z7808 u104 104),(R u65 Z21 65)⟩,⟨Z800,(R (R Z4965 u63 63) u127 127),Z800,Z800⟩,⟨Z1590,Z5548,Z1590,Z1590⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6817 u68 68),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z294,(R (R Z4309 u63 63) u127 127),Z294,Z294⟩,⟨(R (R u84 Z1018 84) u116 116),Z5219,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1761,(R (R Z5678 u36 36) u107 107),Z1761,Z1761⟩,⟨(R u118 Z2755 118),Z6971,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨Z457,(R Z4491 u36 36),Z457,Z457⟩,⟨Z1182,Z5341,Z1182,Z1182⟩,⟨(R u7 Z1984 7),Z5761,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R Z7310 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z650,Z4640,Z650,Z650⟩,⟨Z1374,(R (R Z5445 u36 36) u107 107),Z1374,Z1374⟩,⟨Z2245,(R (R Z5849 u63 63) u127 127),Z2245,Z2245⟩,⟨Z3472,Z7604,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R Z5011 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1640,(R Z5591 u36 36),Z1640,Z1640⟩,⟨(R u121 Z2551 121),(R Z6853 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4356,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,(R Z5256 u36 36),Z1056,Z1056⟩,⟨(R Z1816 u107 107),(R (R (R Z5697 u36 36) u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2825,(R Z7000 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z481 76),Z4528,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1221 84),Z5367,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2032,Z5781,Z2032,Z2032⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7367,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z700 u110 110),Z4682,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1422 84),Z5462,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2289 u107 107),Z5869,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3546,Z7656,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4216,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z5040,Z897,Z897⟩,⟨(R u65 Z1695 65),(R Z5622 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2630,Z6894,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z335 7),Z4408,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5283 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1888,(R Z5718 u107 107),Z1888,Z1888⟩,⟨(R Z2873 u127 127),Z7067,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4568,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1268 121),(R Z5386 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),(R Z5799 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,(R (R Z7451 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),Z4712,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u76 Z1439 76),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2401,(R Z6730 u68 68),Z2401,Z2401⟩,⟨Z3651,(R Z7740 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4260,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z941 u20 20),Z5197,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1739,(R Z5659 u36 36),Z1739,Z1739⟩,⟨Z2667,Z6925,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z392 1),Z4460,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,(R (R Z5742 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z7227,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z609,(R Z4598 u107 107),Z609,Z609⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5411 u63 63) u127 127),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5820,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3420,Z7538,Z3420,Z3420⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4936 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1499 u125 125),(R (R Z5505 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6770 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3757,(R Z7767 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35904 ok35904)
