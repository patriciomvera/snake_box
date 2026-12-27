import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s35328 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14629928971) (lf 8191246156226359771144) (lf 90117)) (node (lf 11208532131) (lf 12214255640) (lf 936849888569327652) (lf 11208532131)) (node (lf 14161633475) (lf 17047175252) (lf 14161633475) (lf 14161633475)) (node (lf 140203773452463) (lf 1103490770289606676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 106507) (lf 98965106901044) (lf 6051207677487115059220) (lf 106507)) (node (lf 102816082665643) (lf 6641602571436743295004) (lf 7969885249331675054128) (lf 102816082665643)) (node (lf 114912724082829) (lf 119860458324044) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203706269886) (lf 12349374500) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 7674638256168252833928) (lf 1035933476472012864) (lf 7969903248337021779988) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 819749695819005996) (lf 972888577166475338) (lf 106114751783085)) (node (lf 186922681532436) (lf 1117015860944044118) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244331) (lf 1507432) (lf 3244331) (lf 3244331))) (node (node (lf 1270031589472165898) (lf 1035953267681312868) (lf 8781541974282720559126) (lf 1270031589472165898)) (node (lf 136902151184567) (lf 8486511179185817124916) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 16442884116) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 7010438362724686807048) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 17046790168) (lf 7674512144379207122956) (lf 1204359)) (node (lf 15369281699) (lf 1116998268757737496) (lf 882806693175001126) (lf 15369281699)) (node (lf 1630279) (lf 1117018064396681316) (lf 1630279) (lf 1630279)) (node (lf 132507192107217) (lf 91269531746326) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95118293082253) (lf 139650057429044) (lf 828747003763834900) (lf 95118293082253)) (node (lf 1351106279510409228) (lf 102265051054108) (lf 999907981276201030) (lf 1351106279510409228)) (node (lf 6376005711) (lf 8855473095452583051340) (lf 6376005711) (lf 6376005711)) (node (lf 3211529) (lf 1103486373450989606) (lf 3211529) (lf 3211529))) (node (node (lf 46730922074131) (lf 1080976070084001868) (lf 7969714098252183502870) (lf 46730922074131)) (node (lf 12282405043) (lf 11543412780) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 139654620708950) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506485) (lf 1103492972668338246) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305635348) (lf 139653412872294) (lf 828752501724708890) (lf 1279039888305635348)) (node (lf 1564735) (lf 9150666023434607001652) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 1103478674856214536) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3228009) (lf 6125039683181291503624) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483134469) (lf 10469212171) (lf 7231844329804901122060) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 125351037157400) (lf 8191327237512327004198) (lf 10846928735012479320070)) (node (lf 14027382921) (lf 119859653017664) (lf 14027382921) (lf 14027382921)) (node (lf 1859795) (lf 10067181590) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 12214951990) (lf 6493992585651732906004) (lf 647215)) (node (lf 3288719403) (lf 1026906483659014172) (lf 7674737351848366751806) (lf 3288719403)) (node (lf 16040714439) (lf 125358956118100) (lf 16040714439) (lf 16040714439)) (node (lf 3195157) (lf 1103496269324222506) (lf 3195157) (lf 3195157))) (node (node (lf 98966516703378) (lf 136348770959444) (lf 7674593214670058078230) (lf 98966516703378)) (node (lf 101716973740181) (lf 136350985551916) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332690001999) (lf 139654621511800) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195205) (lf 14496366680) (lf 3195205) (lf 3195205))) (node (node (lf 6375612447) (lf 139654620864632) (lf 7305658338692754096160) (lf 6375612447)) (node (lf 140200551833775) (lf 12214501430) (lf 140200551833775) (lf 140200551833775)) (node (lf 1108016365720846534) (lf 84671790792716) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539321) (lf 6494001586253917896712) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 11543085067) (lf 101164465848332) (lf 188423)) (node (lf 12416589991) (lf 139653009899544) (lf 7453376411968333201450) (lf 12416589991)) (node (lf 120410282221763) (lf 123158187999296) (lf 120410282221763) (lf 120410282221763)) (node (lf 25233924200) (lf 12349341728) (lf 25233924200) (lf 25233924200))) (node (node (lf 5435957261) (lf 1523847) (lf 855785094202769428) (lf 5435957261)) (node (lf 16040452267) (lf 1144037461124186140) (lf 7969903275824812474438) (lf 16040452267)) (node (lf 14027432081) (lf 1117019159478976596) (lf 14027432081) (lf 14027432081)) (node (lf 3440925) (lf 1103500667773452336) (lf 3440925) (lf 3440925))) (node (node (lf 12215050374) (lf 136348770959446) (lf 972878684648833046) (lf 12215050374)) (node (lf 101717107859607) (lf 98961818550324) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332689952801) (lf 1144040764490956900) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539277) (lf 5682263782215928414216) (lf 3539277) (lf 3539277))) (node (node (lf 87045020344130017658339344) (lf 1116987273641295896) (lf 7674737335355692335136) (lf 87045020344130017658339344)) (node (lf 106115624272048) (lf 9150666024534118629430) (lf 106115624272048) (lf 106115624272048)) (node (lf 16175177933) (lf 1103503963892465676) (lf 16175177933) (lf 16175177933)) (node (lf 94567060045848) (lf 7305703361494888349704) (lf 94567060045848) (lf 94567060045848))))) (node (node (node (node (lf 286731) (lf 125353386082328) (lf 8191264170624869285896) (lf 286731)) (node (lf 11476983971) (lf 12482936856) (lf 7305766427282834440228) (lf 11476983971)) (node (lf 55531042021443) (lf 136351925076054) (lf 55531042021443) (lf 55531042021443)) (node (lf 1144046262788145326) (lf 1103500665894404116) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1155211) (lf 119858848161844) (lf 828744804740546580) (lf 1155211)) (node (lf 783720904639398026) (lf 9150359765465805717532) (lf 972874283515314224) (lf 783720904639398026)) (node (lf 130306155323589) (lf 1008918473160179788) (lf 130306155323589) (lf 130306155323589)) (node (lf 3195139) (lf 1103490771363348516) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 12886040640) (lf 972858890352525332) (lf 1812127763)) (node (lf 132504104607919) (lf 12483657772) (lf 972891875701358672) (lf 132504104607919)) (node (lf 48934106488855) (lf 1080989262411497558) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457325) (lf 1103496270666399806) (lf 3457325) (lf 3457325))) (node (node (lf 120409073885339) (lf 1117018060974129252) (lf 909809595080851478) (lf 120409073885339)) (node (lf 16711622837) (lf 8486529193584326639668) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 16443228222) (lf 15504007331) (lf 15504007331)) (node (lf 3440993) (lf 7969669054559328321544) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 819740903148535836) (lf 6124994649384040972300) (lf 1335435)) (node (lf 11611185285) (lf 139651667558424) (lf 101166210678822) (lf 11611185285)) (node (lf 12027736546106338197510) (lf 1117019163908309094) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507124990160) (lf 134702523662358) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 112710479093893) (lf 864791193073483830) (lf 7969687075554907602964) (lf 112710479093893)) (node (lf 95119232770189) (lf 8486367050803601473564) (lf 972888582535184458) (lf 95119232770189)) (node (lf 7449731147) (lf 17047322700) (lf 7449731147) (lf 7449731147)) (node (lf 3326217) (lf 1103496269055787046) (lf 3326217) (lf 3326217))) (node (node (lf 29138736029701) (lf 14630838356) (lf 6125057705276382412822) (lf 29138736029701)) (node (lf 12550856883) (lf 11543429164) (lf 12550856883) (lf 12550856883)) (node (lf 16711950553) (lf 1080989269525135460) (lf 16711950553) (lf 16711950553)) (node (lf 3424567) (lf 134703462809670) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397525) (lf 16644104312) (lf 7305703371390492999706) (lf 88521223397525)) (node (lf 1432179870104207390) (lf 1008908583326974006) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 61029942616135) (lf 1103490769484300296) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309935) (lf 7305631303900850290696) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630814725) (lf 139648446816284) (lf 720652913172807692) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 136347495612440) (lf 8781650069469870669862) (lf 88859811120685952352403462)) (node (lf 14564237449) (lf 12885590080) (lf 14564237449) (lf 14564237449)) (node (lf 2040053) (lf 90170288537626) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 1116992771199516683) (lf 828753600833699860) (lf 1433745)) (node (lf 3154468903) (lf 1116978477548601372) (lf 7969930293024530235454) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 1026943867054456916) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3277079) (lf 1103512761998884906) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 123154362794070) (lf 6494019608349008805910) (lf 1237015)) (node (lf 1098979476296319124) (lf 819754093865517108) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1576312652513787934) (lf 9150612004428334268512) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3260743) (lf 5534653800828964536328) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 85767678558232) (lf 8191102054232423186464) (lf 4228112407)) (node (lf 1144019321196298414) (lf 1116992771199778870) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1108016365720617126) (lf 1103473177566429196) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3383707) (lf 7453232278088559411208) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 139649520590892) (lf 7453376395475658784780) (lf 1237127)) (node (lf 11879620745) (lf 1117018059967332376) (lf 8781541985277836836906) (lf 11879620745)) (node (lf 981897982156300426) (lf 125357211287616) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136905708437720) (lf 1103492970118201376) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3288604689) (lf 136351925198968) (lf 936849887495585812) (lf 3288604689)) (node (lf 1450033) (lf 126454307012636) (lf 7969930297422576746566) (lf 1450033)) (node (lf 16175079633) (lf 2080852) (lf 16175079633) (lf 16175079633)) (node (lf 3244321) (lf 1103512762401538096) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768329) (lf 1785867) (lf 7305766419586253045782) (lf 18143619768329)) (node (lf 105015642742935) (lf 12080283700) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457250336) (lf 9150666049822886068324) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293521) (lf 7010429355525432049672) (lf 3293521) (lf 3293521))) (node (node (lf 123705863938193) (lf 98961818288152) (lf 7969903254934091546656) (lf 123705863938193)) (node (lf 106115221553312) (lf 12886425664) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906480301) (lf 82473304375316) (lf 15906480301) (lf 15906480301)) (node (lf 100064618266648) (lf 882806691161735176) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 548899) (lf 1105944) (lf 5534689831825006821388) (lf 548899)) (node (lf 1351717) (lf 131953878499352) (lf 8781541981979301953572) (lf 1351717)) (node (lf 13758931139) (lf 17047437498) (lf 13758931139) (lf 13758931139)) (node (lf 62129856913489) (lf 134700107366420) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155085) (lf 1035926877187244039) (lf 7453160227091591118868) (lf 1155085)) (node (lf 1417261) (lf 8412526031313100505116) (lf 104465953521726) (lf 1417261)) (node (lf 1062963875027697860) (lf 14631403596) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3318163) (lf 1103500666968145956) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 139650862153739) (lf 6125012669280108625942) (lf 14161191059)) (node (lf 106114751766673) (lf 9150449846254446313516) (lf 1071978764487688286) (lf 106114751766673)) (node (lf 1540279456911376406) (lf 1080990361923141718) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3211569) (lf 134702925938750) (lf 3211569) (lf 3211569))) (node (node (lf 981886983818403978) (lf 139653278367755) (lf 8781587010278994346006) (lf 981886983818403978)) (node (lf 105015911276699) (lf 1144039661758087220) (lf 105015911276699) (lf 105015911276699)) (node (lf 195720049893444) (lf 1103458883646619656) (lf 195720049893444) (lf 195720049893444)) (node (lf 3539297) (lf 6051225685288554807304) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597603) (lf 918820095219302428) (lf 7969669056758351577100) (lf 1597603)) (node (lf 15369281669) (lf 125351037141016) (lf 8191246172719034187814) (lf 15369281669)) (node (lf 13893165251) (lf 2080954) (lf 13893165251) (lf 13893165251)) (node (lf 132506990543024) (lf 1103489670912180246) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 7526974222789667537028) (lf 100064618528822) (lf 6493974571253223391252) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 1144019868937879580) (lf 1071971072872398928) (lf 130304007577741)) (node (lf 14027448523) (lf 123151745466452) (lf 14027448523) (lf 14027448523)) (node (lf 3293453) (lf 134701315325990) (lf 3293453) (lf 3293453))) (node (node (lf 46732801122309) (lf 125353386082388) (lf 7305649325995941199894) (lf 46732801122309)) (node (lf 12550824083) (lf 123156845821996) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 1080990369036763238) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 134703731245130) (lf 3277119) (lf 3277119))) (node (node (lf 720662262378037388) (lf 2080779) (lf 7674737332057157451802) (lf 720662262378037388)) (node (lf 106115691405487) (lf 864791189650931766) (lf 106115691405487) (lf 106115691405487)) (node (lf 1612349146718330950) (lf 1103500665089097736) (lf 1612349146718330950) (lf 1612349146718330950)) (node (lf 3506545) (lf 720650714149552136) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10000375941) (lf 864785695783780396) (lf 7305658327697637818380) (lf 10000375941)) (node (lf 12282355879) (lf 1785880) (lf 855785095679164458) (lf 12282355879)) (node (lf 118760544960648) (lf 119859653034048) (lf 118760544960648) (lf 118760544960648)) (node (lf 16712130791) (lf 114359544709146) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433735) (lf 105565599621184) (lf 747678908983590932) (lf 1433735)) (node (lf 7449468967) (lf 1035913683047989276) (lf 891820485338775620) (lf 7449468967)) (node (lf 14027448525) (lf 1117015860944044116) (lf 14027448525) (lf 14027448525)) (node (lf 3490073) (lf 1103486374122078256) (lf 3490073) (lf 3490073))) (node (node (lf 47830836387863) (lf 126452897726550) (lf 7969759134248457289750) (lf 47830836387863)) (node (lf 34638307581975) (lf 1080966177230815284) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862863) (lf 1144040764222521440) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244363) (lf 6124949611188743929864) (lf 3244363) (lf 3244363))) (node (node (lf 35736342749209) (lf 10469212184) (lf 855785095008075808) (lf 35736342749209)) (node (lf 175926223028256) (lf 8486529194683838267446) (lf 175926223028256) (lf 175926223028256)) (node (lf 66528037642343) (lf 1103486371706159116) (lf 66528037642343) (lf 66528037642343)) (node (lf 12483354635) (lf 747672311913824264) (lf 12483354635) (lf 12483354635)))) (node (node (node (lf 9739988966106397196292) (lf 102266662117428) (lf 8781541968785162420236) (lf 9739988966106397196292)) (node (lf 101166882275492) (lf 1117019159478976536) (lf 8781623050071129653290) (lf 101166882275492)) (node (lf 44535388921925) (lf 126456722931776) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007277) (lf 1103503965234642976) (lf 2007277) (lf 2007277))) (node (node (lf 10805715085) (lf 17047175307) (lf 7969849205141493235732) (lf 10805715085)) (node (lf 62126769446957) (lf 136349911810076) (lf 972886378143219782) (lf 62126769446957)) (node (lf 8855446076609906966672) (lf 123159932829782) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162407) (lf 134703463465030) (lf 3162407) (lf 3162407))) (node (node (lf 48929945329673) (lf 136354072715384) (lf 8781505945485701529622) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 1008905279020646452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025179297) (lf 17047535718) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424597) (lf 666607518621007880) (lf 3424597) (lf 3424597))) (node (node (lf 123156108116112) (lf 1035926877187244056) (lf 828753601907441700) (lf 123156108116112)) (node (lf 5033746499) (lf 1080976073238118476) (lf 5033746499) (lf 5033746499)) (node (lf 62129856897071) (lf 1103472078591655956) (lf 62129856897071) (lf 62129856897071)) (node (lf 105557411430411) (lf 999900281473581064) (lf 105557411430411) (lf 105557411430411))))) (node (node (node (node (lf 1204357) (lf 131950724382744) (lf 6272559594774731063308) (lf 1204357)) (node (lf 10773132750418740527108) (lf 105558888153112) (lf 8781623046772594769956) (lf 10773132750418740527108)) (node (lf 13758931077) (lf 1080987068354396256) (lf 13758931077) (lf 13758931077)) (node (lf 1657386792662138960) (lf 87970996813846) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 81000833945388945089052676) (lf 12080734260) (lf 675621314945531924) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 9150395794262824747036) (lf 1071964475802632260) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 125358016593996) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3482023) (lf 130852890460196) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 1008918476045942860) (lf 6125039690877872898070) (lf 12013756563)) (node (lf 16174817457) (lf 1144026467081486380) (lf 16174817457) (lf 16174817457)) (node (lf 48934106603545) (lf 16643981398) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375413) (lf 1103500669115629636) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236557) (lf 15436177510) (lf 999881587628425238) (lf 18143888236557)) (node (lf 104466155454618) (lf 1144040761269731380) (lf 104466155454618) (lf 104466155454618)) (node (lf 1603338648727093284) (lf 1103469878763061256) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3506533) (lf 828747002958528520) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409359877) (lf 85771235803164) (lf 7674539165976971395084) (lf 1409359877)) (node (lf 125906229436549) (lf 136347495596056) (lf 8781559997477323096102) (lf 125906229436549)) (node (lf 14027382981) (lf 112163071557696) (lf 14027382981) (lf 14027382981)) (node (lf 2007219) (lf 1103496267982045206) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 1026920779927552054) (lf 7969714097152671875092) (lf 647185)) (node (lf 1062946280693907596) (lf 1144026466007744540) (lf 122058139566174) (lf 1062946280693907596)) (node (lf 13893198023) (lf 131948912230484) (lf 13893198023) (lf 13893198023)) (node (lf 3244303) (lf 96768432144426) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626131) (lf 1138772) (lf 828753600967917590) (lf 99516339626131)) (node (lf 20669964308) (lf 125355869110316) (lf 20669964308) (lf 20669964308)) (node (lf 122060489179290) (lf 16644784248) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440961) (lf 1103512764549021776) (lf 3440961) (lf 3440961))) (node (node (lf 87971467526284) (lf 139654083960944) (lf 972862188887408666) (lf 87971467526284)) (node (lf 140200686117039) (lf 112162400469046) (lf 140200686117039) (lf 140200686117039)) (node (lf 135805726941383) (lf 1103512759717183496) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424633) (lf 7305649318299359805448) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 94567328825388) (lf 7969786150348663422988) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1035951066443415576) (lf 101166479114282) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 139650862334016) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16577781943) (lf 1103473178908606496) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 12483354710) (lf 7969759133148945661972) (lf 1187857)) (node (lf 12819243183) (lf 8486511165991677591580) (lf 972885278631592004) (lf 12819243183)) (node (lf 16174948559) (lf 1117018059967332436) (lf 16174948559) (lf 16174948559)) (node (lf 3244315) (lf 108863462883376) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279848181766) (lf 131950455947350) (lf 855785094336987158) (lf 84023517546408279848181766)) (node (lf 170427993604118) (lf 105565196386356) (lf 170427993604118) (lf 170427993604118)) (node (lf 139652943790286) (lf 9150666047623862812768) (lf 139652943790286) (lf 139652943790286)) (node (lf 3391821) (lf 7453115184498247565320) (lf 3391821) (lf 3391821))) (node (node (lf 53330676293661) (lf 810742494416699416) (lf 999900283084193824) (lf 53330676293661)) (node (lf 106115691389105) (lf 8855473083357955145782) (lf 106115691389105) (lf 106115691389105)) (node (lf 1621361843598311524) (lf 1103496267310956556) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 136348502523915) (lf 7305676339897124077576) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1188963496839159814) (lf 918833289090400308) (lf 8781623033578455236620) (lf 1188963496839159814)) (node (lf 101166882259080) (lf 2080792) (lf 101166881767472) (lf 101166882259080)) (node (lf 1495239061920104460) (lf 136352327729216) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773386943) (lf 1103473179177041956) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14026940553) (lf 105562176667712) (lf 7453376399873705295892) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 810742496564248620) (lf 7969930299621600002122) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 1026943867054456918) (lf 48933972254741) (lf 48933972254741)) (node (lf 3309863) (lf 14497022040) (lf 3309863) (lf 3309863))) (node (node (lf 10330573015638421454856) (lf 15033171979) (lf 7453376400973216923670) (lf 10330573015638421454856)) (node (lf 106115288719541) (lf 1116991671688151092) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709958062240) (lf 17047617648) (lf 123709958062240) (lf 123709958062240)) (node (lf 3424599) (lf 6124994647185017716744) (lf 3424599) (lf 3424599))) (node (node (lf 1335331) (lf 139650056749080) (lf 7969786163542802956324) (lf 1335331)) (node (lf 15235326147) (lf 123157785346132) (lf 15235326147) (lf 15235326147)) (node (lf 132507192058031) (lf 134702523645972) (lf 132507192058031) (lf 132507192058031)) (node (lf 9328820248) (lf 7453340364479616499720) (lf 9328820248) (lf 9328820248)))))) (node (node (node (node (node (lf 155653) (lf 14630871064) (lf 891787499989942280) (lf 155653)) (node (lf 11476967587) (lf 1116992771199516696) (lf 972878685588357156) (lf 11476967587)) (node (lf 15235375299) (lf 125356808634454) (lf 15235375299) (lf 15235375299)) (node (lf 1144046262788341966) (lf 1103492969312894996) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 221195) (lf 98965375336500) (lf 6124994653782087483412) (lf 221195)) (node (lf 102815948431523) (lf 774704903452196892) (lf 8781541988576371720240) (lf 102815948431523)) (node (lf 130305886871749) (lf 1008918473160163404) (lf 130305886871749) (lf 130305886871749)) (node (lf 1148553160883421374) (lf 1103486373316771876) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1204243) (lf 1035933476740448320) (lf 7969930269934786052116) (lf 1204243)) (node (lf 132503030849709) (lf 100067101294636) (lf 8781623067663315697738) (lf 132503030849709)) (node (lf 1531272257522401300) (lf 139653009899606) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3309867) (lf 134706147819630) (lf 3309867) (lf 3309867))) (node (node (lf 1270031589404983306) (lf 15301927012) (lf 7674755344256643710998) (lf 1270031589404983306)) (node (lf 16711622839) (lf 123157382692916) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 16443015204) (lf 15369789635) (lf 15369789635)) (node (lf 3342687) (lf 7231799291609604079624) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335431) (lf 774704907143184412) (lf 7969660049559096819724) (lf 1335431)) (node (lf 125905692565667) (lf 139650862153752) (lf 891813892429758502) (lf 125905692565667)) (node (lf 56630687883331) (lf 139653279072356) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507192107185) (lf 93468555034646) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112710479126669) (lf 139650057461812) (lf 7010456383720266088468) (lf 112710479126669)) (node (lf 97318390292645) (lf 12483526684) (lf 108864000032838) (lf 97318390292645)) (node (lf 7449747535) (lf 9150621000632472748108) (lf 7449747535) (lf 7449747535)) (node (lf 3227913) (lf 104464745218086) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122323) (lf 1117004866834595916) (lf 8191075027137100775446) (lf 46732801122323)) (node (lf 12550840499) (lf 1080958476085788716) (lf 12550840499) (lf 12550840499)) (node (lf 53332287332377) (lf 15034171488) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522869) (lf 1103496271203270726) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305635340) (lf 139653412905062) (lf 7305658335394219212826) (lf 1279039888305635340)) (node (lf 35738356211759) (lf 1144046258827952180) (lf 35738356211759) (lf 35738356211759)) (node (lf 9003074083391570215076) (lf 134702523547656) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309929) (lf 6493974564656153624584) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630618117) (lf 1080949681536499740) (lf 7305631306099873546252) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 126450683002904) (lf 972868785957175334) (lf 10847144907794593103878)) (node (lf 14564253833) (lf 1008911876090396736) (lf 14564253833) (lf 14564253833)) (node (lf 1859763) (lf 1103512760656707606) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 1080963975187660854) (lf 7453223277486374420500) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1035913683047972892) (lf 8191246185913173721150) (lf 3288719399)) (node (lf 16040845519) (lf 1785940) (lf 16040845519) (lf 16040845519)) (node (lf 3227925) (lf 114360618450986) (lf 3227925) (lf 3227925))) (node (node (lf 98966046916740) (lf 17046757460) (lf 7969741119849947774998) (lf 98966046916740)) (node (lf 99517816152213) (lf 17047060524) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690001951) (lf 8486529217773582450784) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162439) (lf 1103512765085892696) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 774704900767711256) (lf 7453232291282698944544) (lf 2080595991)) (node (lf 864796144299327662) (lf 1116992771199762486) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1108016365720846502) (lf 1103469879031496716) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3187075) (lf 828753600028393480) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 11543863340) (lf 1071957875780075532) (lf 319495)) (node (lf 11879637129) (lf 1035953265466703896) (lf 7674737340853250474026) (lf 11879637129)) (node (lf 120410416439491) (lf 9150593972437638709312) (lf 120410416439491) (lf 120410416439491)) (node (lf 25233924184) (lf 1103486373048336416) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214731785) (lf 1523723) (lf 882806691967041556) (lf 2214731785)) (node (lf 12819226791) (lf 125354795368476) (lf 8191264204709729747014) (lf 12819226791)) (node (lf 132506252353741) (lf 139653412601940) (lf 132506252353741) (lf 132506252353741)) (node (lf 3473693) (lf 118759067680816) (lf 3473693) (lf 3473693))) (node (node (lf 18143619768341) (lf 17046757462) (lf 999900282413105174) (lf 18143619768341)) (node (lf 135802102669463) (lf 119858847711284) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287299617) (lf 131956697071716) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178833) (lf 5903624711100845686792) (lf 3178833) (lf 3178833))) (node (node (lf 87046200935750735069642768) (lf 139649519812632) (lf 7969885240535582031904) (lf 87046200935750735069642768)) (node (lf 106115624272032) (lf 105565599203392) (lf 106115624272032) (lf 106115624272032)) (node (lf 16175177901) (lf 134699570495500) (lf 16175177901) (lf 16175177901)) (node (lf 94567328481304) (lf 7453277314084833198088) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 548875) (lf 125353654517784) (lf 909801898499457032) (lf 548875)) (node (lf 12013887651) (lf 12482953240) (lf 7674737337554715590692) (lf 12013887651)) (node (lf 55531042086981) (lf 17047175254) (lf 55531042086981) (lf 55531042086981)) (node (lf 9372026984762097385646) (lf 118757188632596) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269899) (lf 1008905281637974068) (lf 7010438369321756573716) (lf 1269899)) (node (lf 837765199746654346) (lf 1144008873821437980) (lf 8781623053369664536624) (lf 837765199746654346)) (node (lf 114912724033677) (lf 13690912844) (lf 114912724033677) (lf 114912724033677)) (node (lf 3219847) (lf 1103492970386636836) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 1116998269764829248) (lf 8781623037976501747732) (lf 10134659219)) (node (lf 12953460909) (lf 1116994973712973868) (lf 8781623070961850581072) (lf 12953460909)) (node (lf 52232641372183) (lf 1117018059967332438) (lf 52232641372183) (lf 52232641372183)) (node (lf 3506477) (lf 114361960628286) (lf 3506477) (lf 3506477))) (node (node (lf 120409073868947) (lf 1117018061242564708) (lf 7969930271034297679894) (lf 120409073868947)) (node (lf 16711688377) (lf 125356405981236) (lf 16711688377) (lf 16711688377)) (node (lf 1035953273856082082) (lf 16443375696) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473761) (lf 8191029983444245594120) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597579) (lf 819740903416971292) (lf 6272568601973985820684) (lf 1597579)) (node (lf 15369347237) (lf 5772050456) (lf 1071957877524906022) (lf 15369347237)) (node (lf 12027736550504384708614) (lf 139653413290086) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507124990128) (lf 12349259798) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112711552835717) (lf 864791193341919286) (lf 6051252713483388846100) (lf 112711552835717)) (node (lf 130303739125925) (lf 105563585773596) (lf 1071967774337515594) (lf 130303739125925)) (node (lf 6375989319) (lf 9150666036628746534988) (lf 6375989319) (lf 6375989319)) (node (lf 3178765) (lf 114360350015526) (lf 3178765) (lf 3178765))) (node (node (lf 46730922074117) (lf 14630420491) (lf 6272631657866327261206) (lf 46730922074117)) (node (lf 12282388643) (lf 1116987273641639980) (lf 12282388643) (lf 12282388643)) (node (lf 16644833497) (lf 1117018066544164964) (lf 16644833497) (lf 16644833497)) (node (lf 3522871) (lf 1103512763877933126) (lf 3522871) (lf 3522871))) (node (node (lf 88521223397517) (lf 16643981323) (lf 972878684917268506) (lf 88521223397517)) (node (lf 1432179870104141854) (lf 1026922981836488758) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 61029942616103) (lf 108860778528776) (lf 61029942616103) (lf 61029942616103)) (node (lf 3441009) (lf 7453205256490795139080) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9463472261) (lf 139648446849052) (lf 7969732107153134878732) (lf 9463472261)) (node (lf 11745419427) (lf 17046355992) (lf 7305703380186586021930) (lf 11745419427)) (node (lf 14564335753) (lf 1080969471202066496) (lf 14564335753) (lf 14564335753)) (node (lf 2007269) (lf 93468823470106) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 1116992772475125814) (lf 7305658332095684329492) (lf 1695889)) (node (lf 4228243499) (lf 139648446398492) (lf 8191327250706466537534) (lf 4228243499)) (node (lf 12396716465226540220432) (lf 1035951066443415636) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3293463) (lf 130853293113386) (lf 3293463) (lf 3293463))) (node (node (lf 30238247673875) (lf 123154631229526) (lf 828755799991205910) (lf 30238247673875)) (node (lf 1098977826827436180) (lf 100067638165556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1576312102153994270) (lf 1144039664710877280) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3293511) (lf 5682227753418909384712) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 119857236639768) (lf 828755800662294560) (lf 6375596055)) (node (lf 1581121) (lf 1026940574022533174) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 1103475376589717516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9059893259) (lf 7674593206973476683784) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1368199) (lf 819754097288069172) (lf 7674737324360576057356) (lf 1368199)) (node (lf 12416491657) (lf 139653278367768) (lf 7969903260431649685546) (lf 12416491657)) (node (lf 981896882577490058) (lf 8855464081656258527296) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905708437688) (lf 1103496268653133856) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5436088337) (lf 136351925075979) (lf 972878684514615316) (lf 5436088337)) (node (lf 35737416622125) (lf 8855473069064303984668) (lf 8191291226307494019142) (lf 35737416622125)) (node (lf 15101206673) (lf 1117024657037197396) (lf 15101206673) (lf 15101206673)) (node (lf 3277089) (lf 130853695766576) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233367) (lf 1785995) (lf 7969849206241004863510) (lf 48930482233367)) (node (lf 135802505322663) (lf 1080962874132299828) (lf 135802505322663) (lf 135802505322663)) (node (lf 12986944728738332016672) (lf 1144046262049177700) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3342673) (lf 7305577260705321746440) (lf 3342673) (lf 3342673))) (node (node (lf 123708011454621) (lf 119858847449112) (lf 8191327234213792120864) (lf 123708011454621)) (node (lf 1597507) (lf 112162668970060) (lf 1597507) (lf 1597507)) (node (lf 1080994217999302828) (lf 84672327663636) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 12483354648) (lf 891813890416492552) (lf 12483354648) (lf 12483354648))))) (node (node (node (node (lf 77978150488493595035746308) (lf 196619) (lf 5682263784414951669772) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 136351925075992) (lf 7969903257133114802212) (lf 55528357404707)) (node (lf 15369543875) (lf 1026943872825852000) (lf 15369543875) (lf 15369543875)) (node (lf 62129856913457) (lf 1103512760522489876) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 24740957921293) (lf 1035926879402246196) (lf 7674521155976508391444) (lf 24740957921293)) (node (lf 26941055131685) (lf 8486313007608072929308) (lf 936856486981271620) (lf 26941055131685)) (node (lf 936861435992506508) (lf 1117012568046501964) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3326211) (lf 118758262374436) (lf 3326211) (lf 3326211))) (node (node (lf 10403111059) (lf 112159246417996) (lf 7010456384819777716246) (lf 10403111059)) (node (lf 132504104607917) (lf 918828887621337132) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 1117019159478976598) (lf 1777753) (lf 1777753)) (node (lf 3244337) (lf 130854635290686) (lf 3244337) (lf 3244337))) (node (node (lf 981886983751221386) (lf 139653278687332) (lf 8191327228716233981974) (lf 981886983751221386)) (node (lf 105015911211163) (lf 126455917625396) (lf 105015911211163) (lf 105015911211163)) (node (lf 195720049893412) (lf 1103463281693196296) (lf 195720049893412) (lf 195720049893412)) (node (lf 3391845) (lf 6125012661583527231496) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 85770967351324) (lf 675616916899020812) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 126450682986520) (lf 8781541983078813581350) (lf 99517413499013)) (node (lf 15503777987) (lf 1117024661466447984) (lf 15503777987) (lf 15503777987)) (node (lf 2023669) (lf 1103490770423824406) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 119858982346806) (lf 828750302298767380) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 918820091528314908) (lf 999917876880851032) (lf 130303739076749)) (node (lf 14027448519) (lf 125351037157460) (lf 14027448519) (lf 14027448519)) (node (lf 3326221) (lf 1103512761730449446) (lf 3326221) (lf 3326221))) (node (node (lf 83417800140907063963435012) (lf 126452897726548) (lf 7674584207470803320854) (lf 83417800140907063963435012)) (node (lf 6863008549520194945170) (lf 9150593961442522431532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410684874907) (lf 1117019166055792742) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309887) (lf 1103512764146368586) (lf 3309887) (lf 3309887))) (node (node (lf 87971467575444) (lf 1117024657037197319) (lf 8781541976481743814682) (lf 87971467575444)) (node (lf 140200686117051) (lf 981890284097372214) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407143526599) (lf 1103503963624030216) (lf 131407143526599) (lf 131407143526599)) (node (lf 3252619) (lf 6272631650169745866760) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 94563637493767) (lf 8191102043237306908684) (lf 11074117765)) (node (lf 15503581351) (lf 131956025983000) (lf 891813892698193962) (lf 15503581351)) (node (lf 118761216065672) (lf 1008911876090413120) (lf 118761216065672) (lf 118761216065672)) (node (lf 16712130743) (lf 134700510019610) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 12483354708) (lf 6494019607249497178132) (lf 1695879)) (node (lf 7449600047) (lf 139648446414876) (lf 8781541999571487998020) (lf 7449600047)) (node (lf 123709085573325) (lf 1035953265466703956) (lf 123709085573325) (lf 123709085573325)) (node (lf 3522841) (lf 104465416306736) (lf 3522841) (lf 3522841))) (node (node (lf 47832447000599) (lf 126453166162006) (lf 7305703369191469744150) (lf 47832447000599)) (node (lf 1396149973036613654) (lf 981890283963154484) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 140202699612367) (lf 131956428636256) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260747) (lf 6272523563778688778248) (lf 3260747) (lf 3260747))) (node (node (lf 53330676293663) (lf 1080949679992307736) (lf 882806692772347936) (lf 53330676293663)) (node (lf 1441187619047604256) (lf 125356540198966) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66528037642341) (lf 1103490769752735756) (lf 66528037642341) (lf 66528037642341)) (node (lf 9060384779) (lf 8781397851398063046664) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 9739988966106397196292) (lf 864790093561856052) (lf 7969903243938975268876) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 139653412601880) (lf 891813893100847152) (lf 96768164659336)) (node (lf 44535388921869) (lf 8855473088855513284672) (lf 44535388921869) (lf 44535388921869)) (node (lf 1999084) (lf 134700912672800) (lf 1999084) (lf 1999084))) (node (node (lf 11879456909) (lf 918839886428602432) (lf 7453367392674450538516) (lf 11879456909)) (node (lf 62126769446929) (lf 17046929436) (lf 8781623065464292442182) (lf 62126769446929)) (node (lf 14698569923) (lf 125358956118102) (lf 14698569923) (lf 14698569923)) (node (lf 3211559) (lf 134704134553680) (lf 3211559) (lf 3211559))) (node (node (lf 48930482233353) (lf 17047437447) (lf 7674728322658879438870) (lf 48930482233353)) (node (lf 9076626847213796245654) (lf 1026919677798563892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025113761) (lf 1144046262183395430) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490133) (lf 5682272789415183171592) (lf 3490133) (lf 3490133))) (node (node (lf 123158188531868) (lf 12080021528) (lf 828755800930730020) (lf 123158188531868)) (node (lf 13356277955) (lf 1117004870257147980) (lf 13356277955) (lf 13356277955)) (node (lf 13503521126143398363182) (lf 90169885884436) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 105562444922904) (lf 101164197412872) (lf 105562444922904) (lf 105562444922904))))) (node (node (node (node (lf 1335429) (lf 136348502523928) (lf 7231790286609372577804) (lf 1335429)) (node (lf 10773348927598900822020) (lf 119859652853784) (lf 7305703377987562766374) (lf 10773348927598900822020)) (node (lf 15369543813) (lf 1035953271103864932) (lf 15369543813) (lf 15369543813)) (node (lf 1657386792662138928) (lf 1103472078725873686) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81000834017446539126980612) (lf 1116991672695062580) (lf 5903651739295679725588) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 1144013271868014620) (lf 909835988728627270) (lf 1351106279510458404)) (node (lf 1695823) (lf 8855464088253328293964) (lf 1695823) (lf 1695823)) (node (lf 3514795) (lf 1103478676869480486) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 1026932874555457612) (lf 828750302432985110) (lf 14161240211)) (node (lf 16174686353) (lf 94563772039212) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769431) (lf 2080854) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391797) (lf 1103503967650562116) (lf 3391797) (lf 3391797))) (node (node (lf 15944730714125) (lf 1080990363466727526) (lf 6272613645666841002010) (lf 15944730714125)) (node (lf 104466155389082) (lf 131953475846196) (lf 104466155389082) (lf 104466155389082)) (node (lf 130307497435301) (lf 87970057289736) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539301) (lf 7305604282303086018568) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483101701) (lf 119857237549084) (lf 7969687071156861091852) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 17046339608) (lf 7969930279830390702118) (lf 8412526040113556504708)) (node (lf 14564253893) (lf 9150503900445091135552) (lf 14564253893) (lf 14564253893)) (node (lf 2023651) (lf 114359276273686) (lf 2023651) (lf 2023651))) (node (node (lf 385035) (lf 1035927978913873974) (lf 8191075026037589147668) (lf 385035)) (node (lf 1062944631225090188) (lf 85767679016988) (lf 1071978769453793374) (lf 1062944631225090188)) (node (lf 14966972619) (lf 136347495612500) (lf 14966972619) (lf 14966972619)) (node (lf 3260687) (lf 12349423658) (lf 3260687) (lf 3260687))) (node (node (lf 99516339626117) (lf 131950455947348) (lf 7010510428015306260502) (lf 99516339626117)) (node (lf 169328347742228) (lf 9150611975841031946284) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410617757850) (lf 2080986) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506497) (lf 130855843250256) (lf 3506497) (lf 3506497))) (node (node (lf 2214846491) (lf 139654083993712) (lf 6125057710773940551712) (lf 2214846491)) (node (lf 105015911309487) (lf 100061330178102) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805726941351) (lf 1103463281961631756) (lf 135805726941351) (lf 135805726941351)) (node (lf 3449251) (lf 7453223270889304653832) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 1026915282100977708) (lf 792710507210866700) (lf 13221798021)) (node (lf 11879637157) (lf 15033171992) (lf 1071957877793341482) (lf 11879637157)) (node (lf 1486230763019452426) (lf 1008926176184107072) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1144050661371723958) (lf 1103478676466827296) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1140957193) (lf 12483387478) (lf 765693307493105684) (lf 1140957193)) (node (lf 16040468655) (lf 123155772080156) (lf 8781623064364780814404) (lf 16040468655)) (node (lf 132506252353743) (lf 139653278367828) (lf 132506252353743) (lf 132506252353743)) (node (lf 3277083) (lf 1103492971191943216) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546408279781031942) (lf 131950724382806) (lf 882806692101259286) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 112162266251316) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 1144050659827318880) (lf 1843297) (lf 1843297)) (node (lf 3440973) (lf 7674476113383164837896) (lf 3440973) (lf 3440973))) (node (node (lf 35736342700049) (lf 918828887084204056) (lf 101165808025632) (lf 35736342700049)) (node (lf 106115691389089) (lf 131953610063926) (lf 106115691389089) (lf 106115691389089)) (node (lf 1621361844068098150) (lf 114358605185036) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 17046757387) (lf 7453250292487068925960) (lf 17046757387) (lf 17046757387)))) (node (node (node (lf 1122437) (lf 918833289358835764) (lf 999876090070286348) (lf 1122437)) (node (lf 1400875) (lf 1117024657037197336) (lf 1071957878195994672) (lf 1400875)) (node (lf 1495237412451287052) (lf 17047224384) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140204243271902) (lf 1103475378200330276) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 11879587985) (lf 105562445103168) (lf 891794097059708948) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 98967589650476) (lf 8191291228506517274698) (lf 11216124835161333678096)) (node (lf 186922882998340) (lf 1035951066443415638) (lf 186922882998340) (lf 186922882998340)) (node (lf 3326247) (lf 134705074077790) (lf 3326247) (lf 3326247))) (node (node (lf 10330573015638421438472) (lf 1117015861950873696) (lf 7674737329858134196246) (lf 10330573015638421438472)) (node (lf 12416639157) (lf 14631206964) (lf 12416639157) (lf 12416639157)) (node (lf 123709957996704) (lf 17047683192) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162463) (lf 6272568599774962565128) (lf 3162463) (lf 3162463))) (node (node (lf 2617548835) (lf 100061195714584) (lf 792723701350400036) (lf 2617548835)) (node (lf 13624729795) (lf 1523796) (lf 13624729795) (lf 13624729795)) (node (lf 140203907735759) (lf 12349243412) (lf 140203907735759) (lf 140203907735759)) (node (lf 9060401176) (lf 7969849198544423469064) (lf 9060401176) (lf 9060401176)))))) (node (node (node (node (node (lf 286725) (lf 123154362794008) (lf 8781541966586139164680) (lf 286725)) (node (lf 12013838499) (lf 105565599039512) (lf 101166076461092) (lf 12013838499)) (node (lf 1613893) (lf 1523798) (lf 1613893) (lf 1613893)) (node (lf 1144046262788341934) (lf 1103496267847827476) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 352267) (lf 119858848129076) (lf 6272568606372032331796) (lf 352267)) (node (lf 102816082649251) (lf 8264916049926136627228) (lf 7969903263730184568880) (lf 102816082649251)) (node (lf 112713566560397) (lf 13690896460) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162371) (lf 104464611000356) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 12886007872) (lf 936830093333495828) (lf 1543675923)) (node (lf 12953460911) (lf 102266124795948) (lf 999910174930747466) (lf 12953460911)) (node (lf 52232775721031) (lf 1035953265466703958) (lf 52232775721031) (lf 52232775721031)) (node (lf 3391789) (lf 15973417070) (lf 3391789) (lf 3391789))) (node (node (lf 102814874558611) (lf 15301640203) (lf 7969903249436533407766) (lf 102814874558611)) (node (lf 12953526453) (lf 8855446060660679245876) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 16443113520) (lf 15369789603) (lf 15369789603)) (node (lf 3375457) (lf 7305586267904576503816) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597575) (lf 810733703893778460) (lf 5903633720499123699724) (lf 1597575)) (node (lf 125906229436579) (lf 13690830872) (lf 909828290939273254) (lf 125906229436579)) (node (lf 56630687948871) (lf 15436562534) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507191877809) (lf 1103478675795738646) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112711552868493) (lf 102266796302390) (lf 7305604288900155785236) (lf 112711552868493)) (node (lf 97318390292621) (lf 1080966175620202524) (lf 1071965575314260038) (lf 97318390292621)) (node (lf 5302214727) (lf 131955086458956) (lf 5302214727) (lf 5302214727)) (node (lf 3260681) (lf 1103489671985922086) (lf 3260681) (lf 3260681))) (node (node (lf 29139004497941) (lf 9060401236) (lf 720658410730946582) (lf 29139004497941)) (node (lf 12148170915) (lf 1116987273641623596) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865689) (lf 1035953273251348580) (lf 66526426865689) (lf 66526426865689)) (node (lf 3359031) (lf 1103500669249847366) (lf 3359031) (lf 3359031))) (node (node (lf 1279038238836817932) (lf 16107233392) (lf 8191102050933888303130) (lf 1279038238836817932)) (node (lf 35738356211743) (lf 918836590779400246) (lf 35738356211743) (lf 35738356211743)) (node (lf 1099008066820014244) (lf 1103486371437723656) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342697) (lf 828750301493461000) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483200005) (lf 1116978478555529244) (lf 7453205258689818394636) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 704536) (lf 8781623047872106397734) (lf 10847144912192639614982)) (node (lf 14564335813) (lf 1026926274868314176) (lf 14564335813) (lf 14564335813)) (node (lf 1728691) (lf 130851950936086) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 1080963975456096310) (lf 7674584206371291693076) (lf 1187979)) (node (lf 4228259887) (lf 10469670940) (lf 8781541996272953114686) (lf 4228259887)) (node (lf 1712209) (lf 131956025983060) (lf 1712209) (lf 1712209)) (node (lf 3162391) (lf 1103500667370799146) (lf 3162391) (lf 3162391))) (node (node (lf 810733704834072708) (lf 14630838358) (lf 8191102048734865047574) (lf 810733704834072708)) (node (lf 101716973625493) (lf 9150666019036560490540) (lf 101716973625493) (lf 101716973625493)) (node (lf 1576312652513853518) (lf 125359358771296) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3211591) (lf 134705073422430) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 819740897712504856) (lf 7674593220167616217120) (lf 4228112411)) (node (lf 1144019871287689390) (lf 139650191228982) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1071983720075411622) (lf 87970325725196) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3219847) (lf 7231871349203642138632) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 1116987274648551468) (lf 7305766414088694906892) (lf 581639)) (node (lf 12416508041) (lf 15301640216) (lf 7969885246033140170794) (lf 12416508041)) (node (lf 8043708269824413548682) (lf 1144037463540105280) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307046488) (lf 1103489671583268896) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 3288473609) (lf 1523851) (lf 891813891221798932) (lf 3288473609)) (node (lf 16040452263) (lf 8855464061865049227292) (lf 909835983359918150) (lf 16040452263)) (node (lf 123709085556881) (lf 16107044948) (lf 123709085556881) (lf 123709085556881)) (node (lf 3522845) (lf 1103503966308384816) (lf 3522845) (lf 3522845))) (node (node (lf 13745439023113) (lf 123159933182048) (lf 101165136936982) (lf 13745439023113)) (node (lf 105015642841255) (lf 1026919677798547508) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401457315920) (lf 136354743648356) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211601) (lf 6124985639985762959368) (lf 3211601) (lf 3211601))) (node (node (lf 87046201075363972919787536) (lf 819754091852234776) (lf 8191246169420499304480) (lf 87046201075363972919787536)) (node (lf 106115624206496) (lf 1026926280639807552) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676941) (lf 9396092940) (lf 15906676941) (lf 15906676941)) (node (lf 98965106622488) (lf 7674638242969750470664) (lf 98965106622488) (lf 98965106622488))))) (node (node (node (node (lf 286739) (lf 126452897726488) (lf 8191327221019652587528) (lf 286739)) (node (lf 15235113123) (lf 125356808634392) (lf 7969885242734605287460) (lf 15235113123)) (node (lf 55531042021381) (lf 1786042) (lf 55531042021381) (lf 55531042021381)) (node (lf 1144045712428351662) (lf 1103503964429336596) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1400971) (lf 1008905281906409524) (lf 7231799298206673846292) (lf 1400971)) (node (lf 837764100167843978) (lf 6715425576528734748700) (lf 882809992917844030) (lf 837764100167843978)) (node (lf 130306155323533) (lf 1117004865827684428) (lf 130306155323533) (lf 130306155323533)) (node (lf 3227907) (lf 1103496268921569316) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 1116998270033264704) (lf 999880488116797460) (lf 10403094675)) (node (lf 11879686289) (lf 864785692092792876) (lf 999913473465630800) (lf 11879686289)) (node (lf 1540282755513507910) (lf 139653278367830) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3522861) (lf 1103500668712976446) (lf 3522861) (lf 3522861))) (node (node (lf 837755303000948874) (lf 139653278367751) (lf 8191291199919214952470) (lf 837755303000948874)) (node (lf 1116998273120780468) (lf 8855464075059188760628) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876069) (lf 16443441240) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 675614717875765256) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 102265051504668) (lf 6493929530858903093260) (lf 1335443)) (node (lf 12148056197) (lf 14630420504) (lf 7453376409769309945894) (lf 12148056197)) (node (lf 12027736550504854511622) (lf 16107651184) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1085498367919390896) (lf 1103486372377247766) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 112711552966797) (lf 918834388870463542) (lf 6125039689778361270292) (lf 112711552966797)) (node (lf 130303739125901) (lf 8855301932278463594524) (lf 972891881070067792) (lf 130303739125901)) (node (lf 7449731143) (lf 1144050658485141580) (lf 7449731143) (lf 7449731143)) (node (lf 3195149) (lf 1103500667102363686) (lf 3195149) (lf 3195149))) (node (node (lf 46732801155093) (lf 123154362794068) (lf 6493992586751244533782) (lf 46732801155093)) (node (lf 12282388627) (lf 14631141420) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 139653279334500) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162431) (lf 1103496271471706186) (lf 3162431) (lf 3162431))) (node (node (lf 86322065875085) (lf 16644137080) (lf 8191210137324945391642) (lf 86322065875085)) (node (lf 1432179319744348190) (lf 12483739702) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 57731273252903) (lf 1103492968507588616) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457393) (lf 7969714090555602108424) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000343173) (lf 819749699509993516) (lf 738667311682322444) (lf 10000343173)) (node (lf 12282290339) (lf 125358956118040) (lf 7969786166841337839658) (lf 12282290339)) (node (lf 118761216065732) (lf 1116998268757901376) (lf 118761216065732) (lf 118761216065732)) (node (lf 2007221) (lf 96767358402586) (lf 2007221) (lf 2007221))) (node (node (lf 1433739) (lf 139650190983175) (lf 7969741118750436147220) (lf 1433739)) (node (lf 7449468971) (lf 119857237114908) (lf 972881980096708670) (lf 7449468971)) (node (lf 12396716473473078771728) (lf 15033172052) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3326231) (lf 134702523875376) (lf 3326231) (lf 3326231))) (node (node (lf 47830433718291) (lf 125353386082390) (lf 7305676347593705472022) (lf 47830433718291)) (node (lf 1098979476296204436) (lf 1026922981702271028) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123710025195727) (lf 126458870415456) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342663) (lf 5903588682303826657288) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 1026906483658555416) (lf 7305676353091263610912) (lf 6375858207)) (node (lf 35738356162593) (lf 14631223350) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454243941) (lf 1103478675124649996) (lf 62129454243941) (lf 62129454243941)) (node (lf 85770966892555) (lf 7969741112153366380552) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1630343) (lf 819754097556504628) (lf 7969885229540465754124) (lf 1630343)) (node (lf 12416589961) (lf 15435874328) (lf 7969930282029413957674) (lf 12416589961)) (node (lf 981897982089117834) (lf 9150611986836148224064) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1121531563521802424) (lf 1103500666699710496) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436219409) (lf 136351925231736) (lf 999900282278887444) (lf 5436219409)) (node (lf 62126769446959) (lf 1144040759659118620) (lf 936857581124190278) (lf 62126769446959)) (node (lf 16174948497) (lf 139654083772500) (lf 16174948497) (lf 16174948497)) (node (lf 3195173) (lf 12752191550) (lf 3195173) (lf 3195173))) (node (node (lf 48929945346057) (lf 131956026204272) (lf 8191210135125922136086) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 1116991671688134708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401054597152) (lf 1144050660095754340) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375445) (lf 7969660047360073564168) (lf 3375445) (lf 3375445))) (node (node (lf 123708011454609) (lf 1008905279020367896) (lf 972865487422292000) (lf 123708011454609)) (node (lf 4765294659) (lf 112162668986444) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 1103469879568367636) (lf 1957999) (lf 1957999)) (node (lf 12483387416) (lf 936849886690279432) (lf 12483387416) (lf 12483387416))))) (node (node (node (node (lf 1106053) (lf 1138712) (lf 5903624713299868942348) (lf 1106053)) (node (lf 55528894341157) (lf 17047175192) (lf 7969930278730879074340) (lf 55528894341157)) (node (lf 125907840311491) (lf 1035951072080609376) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856716849) (lf 1103466581167652886) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 42334217805837) (lf 12080701492) (lf 7969669061156398088212) (lf 42334217805837)) (node (lf 26941055131661) (lf 98966515908636) (lf 972885284000301124) (lf 26941055131661)) (node (lf 1062963875027697804) (lf 9150593979034708475980) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3350935) (lf 134701181108260) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 112159246434380) (lf 7305604289999667413014) (lf 12013723795)) (node (lf 132503030833297) (lf 918828887755554860) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 139653412601942) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309873) (lf 1103490773510832196) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 15436144742) (lf 972859989864153110) (lf 1286173)) (node (lf 102816351084699) (lf 8855473082258443518004) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603338648727093284) (lf 1103464381204840456) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424613) (lf 6272586614173472079880) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 85771235786780) (lf 6272586616372495335436) (lf 1089541)) (node (lf 125906229502117) (lf 688152) (lf 7674755353052736733222) (lf 125906229502117)) (node (lf 15503843527) (lf 139654084378736) (lf 15503843527) (lf 15503843527)) (node (lf 2007267) (lf 108861718052886) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980976582794) (lf 1008906381149601846) (lf 7305631310497920057364) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 8265060165114212745244) (lf 118759604682840) (lf 792728653582860428)) (node (lf 14966989007) (lf 126450683002964) (lf 14966989007) (lf 14966989007)) (node (lf 3162383) (lf 130853024677926) (lf 3162383) (lf 3162383))) (node (node (lf 83418980732527781374738436) (lf 1106004) (lf 7969732112650693017622) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 1144037462197927980) (lf 1482805) (lf 1482805)) (node (lf 122060489244874) (lf 139653413552230) (lf 122060489244874) (lf 122060489244874)) (node (lf 3350935) (lf 1103500669920936016) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 1117024658043895920) (lf 7969903251635556663322) (lf 87971467575436)) (node (lf 106115691372719) (lf 105565330604086) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407143526567) (lf 122054918258696) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375481) (lf 6493992579054663139336) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 94563637493771) (lf 7969759128750899150860) (lf 13221601413)) (node (lf 15503646887) (lf 17047437336) (lf 936849888971980842) (lf 15503646887)) (node (lf 118761216049288) (lf 12885606464) (lf 118761216049288) (lf 118761216049288)) (node (lf 17114783975) (lf 130852219371546) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695919) (lf 12482936843) (lf 828755799856988180) (lf 1695919)) (node (lf 11879702699) (lf 14631010332) (lf 7674755369545411149892) (lf 11879702699)) (node (lf 132505178595533) (lf 15301640276) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162395) (lf 1103489672657010736) (lf 3162395) (lf 3162395))) (node (node (lf 84022336846697872777953286) (lf 1106006) (lf 7674638250666331865110) (lf 84022336846697872777953286)) (node (lf 170428463505446) (lf 8412580087702768582708) (lf 170428463505446) (lf 170428463505446)) (node (lf 123160269373646) (lf 136354475212896) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293515) (lf 6493884492663606050824) (lf 3293515) (lf 3293515))) (node (node (lf 35736342732825) (lf 1116978477548142616) (lf 891813892027105312) (lf 35736342732825)) (node (lf 1441187619047604256) (lf 8855464076158700388406) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13282196226605860044900) (lf 1103492968776024076) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 9060401163) (lf 6494019600652427411464) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1188959098322862084) (lf 864790088797028363) (lf 909804097522712588) (lf 1188959098322862084)) (node (lf 101166211170440) (lf 16107044888) (lf 936849889374634032) (lf 101166211170440)) (node (lf 42336231399437) (lf 9150620994035402981440) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204310388927) (lf 10738270240) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14026940557) (lf 105562176651328) (lf 7674728321559367811092) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 9150666010240467468316) (lf 999907975907491910) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1785942) (lf 14698569875) (lf 14698569875)) (node (lf 3227943) (lf 13960151120) (lf 3227943) (lf 3227943))) (node (node (lf 10330573015638421454868) (lf 1035951068658057312) (lf 8191237156723686408214) (lf 10330573015638421454868)) (node (lf 9076653869361651826838) (lf 12080300084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622460577) (lf 1144050660229972070) (lf 123709622460577) (lf 123709622460577)) (node (lf 3539285) (lf 5903633718300100444168) (lf 3539285) (lf 3539285))) (node (node (lf 1008911880453062800) (lf 1080962874132037656) (lf 7969759141945038684196) (lf 1008911880453062800)) (node (lf 13624713411) (lf 12482953300) (lf 13624713411) (lf 13624713411)) (node (lf 140203907735783) (lf 1103473178103300116) (lf 140203907735783) (lf 140203907735783)) (node (lf 112159514787864) (lf 1071957875511640072) (lf 112159514787864) (lf 112159514787864))))) (node (node (node (node (lf 1597573) (lf 136348770959384) (lf 7305577262904345001996) (lf 1597573)) (node (lf 11611185315) (lf 12885426200) (lf 7674638259462424887334) (lf 11611185315)) (node (lf 125907840311429) (lf 15302344804) (lf 125907840311429) (lf 125907840311429)) (node (lf 1657386792661942320) (lf 90170020102166) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 81000834017453136196747268) (lf 1116991671687872523) (lf 6125012668180596998164) (lf 81000834017453136196747268)) (node (lf 1351106279510458380) (lf 819740899725983772) (lf 936857586492899398) (lf 1351106279510458380)) (node (lf 5436465227) (lf 9150611993433217990732) (lf 5436465227) (lf 5436465227)) (node (lf 3547567) (lf 96768163708966) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 1035940073541779532) (lf 7010483406417541988374) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 119858310840364) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348761) (lf 1117024657037197398) (lf 53332287348761) (lf 53332287348761)) (node (lf 3424565) (lf 134703328591940) (lf 3424565) (lf 3424565))) (node (node (lf 18143888187405) (lf 1117019160485757030) (lf 7305631313796454940698) (lf 18143888187405)) (node (lf 102816283967642) (lf 136351522422836) (lf 102816283967642) (lf 102816283967642)) (node (lf 1099008066820260036) (lf 1103472077786349576) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457383) (lf 7453178234893030866952) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 1026906486276390940) (lf 6051252709085342334988) (lf 4630585349)) (node (lf 1368103) (lf 14630436888) (lf 8191291208715307974694) (lf 1368103)) (node (lf 13356277897) (lf 1144026468423663680) (lf 13356277897) (lf 13356277897)) (node (lf 2023635) (lf 1103500666028621846) (lf 2023635) (lf 2023635))) (node (node (lf 385031) (lf 1035927979182309430) (lf 720657311219318804) (lf 385031)) (node (lf 1062946280693858444) (lf 119857237098524) (lf 130854232637544) (lf 1062946280693858444)) (node (lf 16040714443) (lf 17046356052) (lf 16040714443) (lf 16040714443)) (node (lf 3293455) (lf 104465013653546) (lf 3293455) (lf 3293455))) (node (node (lf 810733704834072708) (lf 136348502523988) (lf 7231871356900223533078) (lf 810733704834072708)) (node (lf 169328347742228) (lf 9150620983040286703660) (lf 169328347742228) (lf 169328347742228)) (node (lf 999919527894007962) (lf 1117024663613931632) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522881) (lf 1103503968992739416) (lf 3522881) (lf 3522881))) (node (node (lf 2214846487) (lf 139654620831864) (lf 828752502127362080) (lf 2214846487)) (node (lf 140200551866551) (lf 119858981929014) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407143297191) (lf 81373255860236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473785) (lf 8191093033839028895752) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1105927) (lf 1026915282369413164) (lf 891813890684928012) (lf 1105927)) (node (lf 12416508069) (lf 1080987063388209176) (lf 7305766430581369323562) (lf 12416508069)) (node (lf 113813212455107) (lf 1026940574693621824) (lf 113813212455107) (lf 113813212455107)) (node (lf 2039929) (lf 96767761055776) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 123157785698400) (lf 828759098391920660) (lf 2214731789)) (node (lf 11745452199) (lf 8855446047466539712540) (lf 999906876395864132) (lf 11745452199)) (node (lf 15101206733) (lf 15435874388) (lf 15101206733) (lf 15101206733)) (node (lf 3326235) (lf 1103496269726875696) (lf 3326235) (lf 3326235))) (node (node (lf 100065692762246) (lf 136348502523990) (lf 891813891356016662) (lf 100065692762246)) (node (lf 105015777091751) (lf 8855355988668131672116) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018385) (lf 126459138850916) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457357) (lf 8190984947447971807240) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293657) (lf 94563637493784) (lf 7305766425083811184672) (lf 53330676293657)) (node (lf 106115691323553) (lf 136351656640566) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621361844068098148) (lf 1103500665357533196) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 85770966892568) (lf 8191120055436793167880) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1187977) (lf 98965106884660) (lf 5682272796012252938260) (lf 1187977)) (node (lf 10994466657705893576714) (lf 139654083772440) (lf 7305766433879904206896) (lf 10994466657705893576714)) (node (lf 114912724082885) (lf 9150666030031676768320) (lf 114912724082885) (lf 114912724082885)) (node (lf 140204243271870) (lf 1103478676735262756) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14027071633) (lf 119859653468224) (lf 8781541973183208931348) (lf 14027071633)) (node (lf 11216124835161333661712) (lf 9150395803058917769260) (lf 8781587038866296668234) (lf 11216124835161333661712)) (node (lf 186922882998292) (lf 15033172054) (lf 186922882998292) (lf 186922882998292)) (node (lf 3162411) (lf 14899675230) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 7969885235038023893014) (lf 1269787)) (node (lf 136901614297269) (lf 1080983769416859700) (lf 136901614297269) (lf 136901614297269)) (node (lf 1013431976446263456) (lf 1144050660901060720) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244383) (lf 6493929528659879837704) (lf 3244383) (lf 3244383))) (node (node (lf 2885984291) (lf 100061329932312) (lf 855785095276511268) (lf 2885984291)) (node (lf 14161600707) (lf 131953878499412) (lf 14161600707) (lf 14161600707)) (node (lf 140203907735727) (lf 1103486372243030036) (lf 140203907735727) (lf 140203907735727)) (node (lf 9328836632) (lf 8191210127429340741640) (lf 9328836632) (lf 9328836632)))))) (node (node (node (node (node (lf 548869) (lf 123154631229464) (lf 7674755336560062316552) (lf 548869)) (node (lf 15235063971) (lf 112162668904472) (lf 1071957877390688292) (lf 15235063971)) (node (lf 46734412128323) (lf 131953878499414) (lf 46734412128323) (lf 46734412128323)) (node (lf 1080995317645164718) (lf 114359142055956) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 614411) (lf 119858847449099) (lf 6493929535256949604372) (lf 614411)) (node (lf 6862972516324592599178) (lf 94568469331996) (lf 7969930285327948841008) (lf 6862972516324592599178)) (node (lf 130305886871693) (lf 1117004865827668044) (lf 130305886871693) (lf 130305886871693)) (node (lf 3187075) (lf 1103489671851704356) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 12885426187) (lf 8191327227616722354196) (lf 1812111379)) (node (lf 16174686383) (lf 119859251085356) (lf 1071967769371410506) (lf 16174686383)) (node (lf 52232775720983) (lf 15301640278) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440941) (lf 1103489673596534846) (lf 3440941) (lf 3440941))) (node (node (lf 120407060603027) (lf 1080989263955099748) (lf 8191264178321450680342) (lf 120407060603027)) (node (lf 136902151184565) (lf 1144037462734798900) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007363) (lf 2007224) (lf 15504007363) (lf 15504007363)) (node (lf 3408225) (lf 7453160220494521352200) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 810733704162213916) (lf 6051207673089068548108) (lf 1204363)) (node (lf 12148121765) (lf 1117004865827602456) (lf 999900283486847014) (lf 12148121765)) (node (lf 12027664488512300269574) (lf 1080990366889279590) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057660081) (lf 96767089967126) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 95118293049477) (lf 102266796335158) (lf 7453178241490100633620) (lf 95118293049477)) (node (lf 130304007577771) (lf 1116994972639232028) (lf 936859785516154954) (lf 130304007577771)) (node (lf 6375989323) (lf 136353133035596) (lf 6375989323) (lf 6375989323)) (node (lf 3293449) (lf 1103490771497566246) (lf 3293449) (lf 3293449))) (node (node (lf 46731190542357) (lf 9328836692) (lf 8781370837496880168982) (lf 46731190542357)) (node (lf 12148170899) (lf 139649520140332) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769369) (lf 15302606948) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408183) (lf 1103503967784779846) (lf 3408183) (lf 3408183))) (node (node (lf 1279039888305586188) (lf 16107044875) (lf 7969759136447480545306) (lf 1279039888305586188)) (node (lf 11732417495893667069982) (lf 102266795884598) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 1103489669972656136) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7010483398720960593928) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 1116978477548142603) (lf 7969714092754625363980) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 131948912230424) (lf 999890383721447462) (lf 10847144912193109417990)) (node (lf 14027366537) (lf 1035933474257272896) (lf 14027366537) (lf 14027366537)) (node (lf 1108019663920054450) (lf 1103469879971020826) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 738671709728833556) (lf 1187975)) (node (lf 7449485359) (lf 1080949679992766492) (lf 7969903271426765963326) (lf 7449485359)) (node (lf 62128917192781) (lf 136354072559700) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227927) (lf 134701583761450) (lf 3227927) (lf 3227927))) (node (node (lf 98966516703364) (lf 14630436875) (lf 747680008495218710) (lf 98966516703364)) (node (lf 1098979476296319140) (lf 1144050656337657900) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12913153249393488019486) (lf 8855464099248444571744) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227975) (lf 134706147213416) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 85767544340504) (lf 7969741125347505913888) (lf 6375596059)) (node (lf 1144019871287656622) (lf 12214517814) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1108012517094375590) (lf 1103472078054785036) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3416479) (lf 7305658325498614562824) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 7969876222341210996748) (lf 1122439)) (node (lf 12416589989) (lf 1080989262411497496) (lf 891806191687614506) (lf 12416589989)) (node (lf 927853687049044106) (lf 8486529200181396406336) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905775325369) (lf 1103490771094913056) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957257) (lf 131953878687856) (lf 909828289731313684) (lf 5435957257)) (node (lf 16040583343) (lf 1144039660147474460) (lf 8781560015069509140550) (lf 16040583343)) (node (lf 132505178579089) (lf 16643981396) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178785) (lf 134701986414640) (lf 3178785) (lf 3178785))) (node (node (lf 48929945346069) (lf 125358956437604) (lf 1071957876451164182) (lf 48929945346069)) (node (lf 105015642841239) (lf 1035926877187506228) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457315872) (lf 17047519332) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244369) (lf 828743704423596040) (lf 3244369) (lf 3244369))) (node (node (lf 106113677893777) (lf 98961684070424) (lf 8781541979780278698016) (lf 106113677893777)) (node (lf 869299194036617376) (lf 1035933479894564928) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676909) (lf 1103464382010146836) (lf 15906676909) (lf 15906676909)) (node (lf 98965375057944) (lf 855785093397463048) (lf 98965375057944) (lf 98965375057944))))) (node (node (node (node (lf 548883) (lf 126453166161944) (lf 972852293282758664) (lf 548883)) (node (lf 8338730055520019054755) (lf 1523736) (lf 891802893152731172) (lf 8338730055520019054755)) (node (lf 11953940561512599404548) (lf 136354073100408) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1974385) (lf 122055723565076) (lf 1974385) (lf 1974385))) (node (node (lf 1663115) (lf 1026919680147488820) (lf 7305586274501646270484) (lf 1663115)) (node (lf 837765199679471754) (lf 981883685282676764) (lf 891817192172601406) (lf 837765199679471754)) (node (lf 130305886822541) (lf 139651667640396) (lf 130305886822541) (lf 130305886822541)) (node (lf 3252619) (lf 114360215797796) (lf 3252619) (lf 3252619))) (node (node (lf 12013707411) (lf 139650862735424) (lf 5903651740395191353366) (lf 12013707411)) (node (lf 16174686381) (lf 105564659515436) (lf 1071975465952804952) (lf 16174686381)) (node (lf 1540282755513507862) (lf 15435874390) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3178801) (lf 1103503967247908926) (lf 3178801) (lf 3178801))) (node (node (lf 981870491076804746) (lf 139653278654564) (lf 936831192845123606) (lf 981870491076804746)) (node (lf 105015911276715) (lf 9150611980239078457396) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731139018789) (lf 2007144) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 8781325793804024987656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 864776899690758172) (lf 7305586270103599759372) (lf 1597587)) (node (lf 15369412773) (lf 123151745450008) (lf 7674737338654227218470) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 16644522104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507124760752) (lf 104463671476246) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 6346382602072256233604) (lf 100064618512438) (lf 6272613642368306118676) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 9150449837458353291292) (lf 114361558171728) (lf 97318390243469)) (node (lf 7449862223) (lf 14630436948) (lf 7449862223) (lf 7449862223)) (node (lf 3244301) (lf 1103503965637296166) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 123154631229524) (lf 828752501456273430) (lf 46732801187861)) (node (lf 12550824099) (lf 1080983768879988780) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 15436824678) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244351) (lf 1103500669518282826) (lf 3244351) (lf 3244351))) (node (node (lf 88521223348365) (lf 2080903) (lf 7453376403172240179226) (lf 88521223348365)) (node (lf 106115691405495) (lf 139650460467254) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808136231) (lf 1103496267042521096) (lf 61029808136231) (lf 61029808136231)) (node (lf 3482023) (lf 8191075019440519381000) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 102266125246508) (lf 828753600296828940) (lf 11074084997)) (node (lf 15503515811) (lf 126458467762200) (lf 792726999885283370) (lf 15503515811)) (node (lf 114362498449544) (lf 139650862317632) (lf 114362498449544) (lf 114362498449544)) (node (lf 17114800375) (lf 12349292570) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 139650191646774) (lf 8191102047635353419796) (lf 1695883)) (node (lf 4228243495) (lf 1008892084881113116) (lf 7453376426261984362564) (lf 4228243495)) (node (lf 12396716473473078755344) (lf 1080987063388209236) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3408153) (lf 12349472816) (lf 3408153) (lf 3408153))) (node (node (lf 30238650343447) (lf 125353654517846) (lf 7674611229068567592982) (lf 30238650343447)) (node (lf 1499191) (lf 12483723316) (lf 1499191) (lf 1499191)) (node (lf 140202833862875) (lf 8855473106447699329120) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195211) (lf 6051162634893771505672) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 1035913683047514136) (lf 7969786161343779700768) (lf 1318945)) (node (lf 175926223028272) (lf 123157516910646) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500755045) (lf 12349177868) (lf 66527500755045) (lf 66527500755045)) (node (lf 98965106622475) (lf 8191102041038283653128) (lf 98965106622475) (lf 98965106622475)))) (node (node (node (lf 1122313) (lf 102266662084660) (lf 891789699013197836) (lf 1122313)) (node (lf 828759099600830600) (lf 1080990361923141656) (lf 972870984980430890) (lf 828759099600830600)) (node (lf 1679437) (lf 1144039662563393600) (lf 1679437) (lf 1679437)) (node (lf 136905573990584) (lf 118757993938976) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 9731940489) (lf 17047175303) (lf 101165002719252) (lf 9731940489)) (node (lf 35737416605713) (lf 131951865233436) (lf 8781587036667273412678) (lf 35737416605713)) (node (lf 132506252353681) (lf 139654620708948) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227941) (lf 134703329247300) (lf 3227941) (lf 3227941))) (node (node (lf 18143619751945) (lf 136354072559627) (lf 855766399552307222) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 139650057011252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025179345) (lf 136354877866086) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391829) (lf 8191020976244990836744) (lf 3391829) (lf 3391829))) (node (node (lf 105563922071696) (lf 1026919677798285336) (lf 8781623044573571514400) (lf 105563922071696)) (node (lf 5033730115) (lf 13691732044) (lf 5033730115) (lf 5033730115)) (node (lf 62129856897103) (lf 87970862596116) (lf 62129856897103) (lf 62129856897103)) (node (lf 105562176487448) (lf 972878683709308936) (lf 105562176487448) (lf 105562176487448))))) (node (node (node (node (lf 1138821) (lf 131950455947288) (lf 6124985642184786214924) (lf 1138821)) (node (lf 55528894275589) (lf 105558753935384) (lf 972867686445547556) (lf 55528894275589)) (node (lf 15369609413) (lf 15033909344) (lf 15369609413) (lf 15369609413)) (node (lf 62129454063665) (lf 1103469879702585366) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 80999653353768227677749252) (lf 12080021515) (lf 8191029990041315360788) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 8855247889082935050268) (lf 107764488405060) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 8486529206778466173004) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3449251) (lf 1103512761596231716) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 112159514869836) (lf 8191048005539336503318) (lf 14161207443)) (node (lf 12953460881) (lf 112161729380396) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882133) (lf 16107044950) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326257) (lf 1103496271069052996) (lf 3326257) (lf 3326257))) (node (node (lf 18143888236565) (lf 15435874315) (lf 8781623039076013375510) (lf 18143888236565)) (node (lf 104466155454634) (lf 9150620987438333214772) (lf 104466155454634) (lf 104466155454634)) (node (lf 195719848296484) (lf 82472499068936) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457381) (lf 6493947543058389352456) (lf 3457381) (lf 3457381)))) (node (node (node (lf 872488965) (lf 85770967367708) (lf 7305604284502109274124) (lf 872488965)) (node (lf 125905692565637) (lf 131948912214040) (lf 909818391173873702) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 139654621249656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007251) (lf 1103492969447112726) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980775231620) (lf 1026920779659116598) (lf 7453205263087864905748) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 112160655638556) (lf 1071975470918910040) (lf 1062946280693907620)) (node (lf 16040730831) (lf 704596) (lf 16040730831) (lf 16040730831)) (node (lf 3211535) (lf 1103478677137915946) (lf 3211535) (lf 3211535))) (node (node (lf 83418980840616371454885892) (lf 688139) (lf 738672809240461334) (lf 83418980840616371454885892)) (node (lf 20669964324) (lf 8486529189186280128556) (lf 20669964324) (lf 20669964324)) (node (lf 122060489244826) (lf 16107913328) (lf 122060489244826) (lf 122060489244826)) (node (lf 3408193) (lf 134704133898320) (lf 3408193) (lf 3408193))) (node (node (lf 86321998758028) (lf 1117024658312331376) (lf 7969930273233320935450) (lf 86321998758028)) (node (lf 140200686117047) (lf 9150449851752004452406) (lf 140200686117047) (lf 140200686117047)) (node (lf 127008828350631) (lf 134699302060040) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408249) (lf 828752500516749320) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 94567060389932) (lf 765688909446594572) (lf 11074183301)) (node (lf 127005875298467) (lf 1026943867054456856) (lf 972878685991010346) (lf 127005875298467)) (node (lf 1663051) (lf 1116998268757917760) (lf 1663051) (lf 1663051)) (node (lf 17114783927) (lf 1103472079396962336) (lf 17114783927) (lf 17114783927))) (node (node (lf 927837190414745734) (lf 12483387476) (lf 7674611227969055965204) (lf 927837190414745734)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 909834883848290372) (lf 11879702695)) (node (lf 15101206735) (lf 1080989262411497556) (lf 15101206735) (lf 15101206735)) (node (lf 3195163) (lf 1103490772168654896) (lf 3195163) (lf 3195163))) (node (node (lf 84023517438318590189256710) (lf 704523) (lf 7969786155846221561878) (lf 84023517438318590189256710)) (node (lf 170428463505430) (lf 8486367063997741006900) (lf 170428463505430) (lf 170428463505430)) (node (lf 139653010940110) (lf 17047486560) (lf 139653010940110) (lf 139653010940110)) (node (lf 3342667) (lf 7305541231908302716936) (lf 3342667) (lf 3342667))) (node (node (lf 53328528777241) (lf 139648445939736) (lf 972878685319921696) (lf 53328528777241)) (node (lf 175926222913568) (lf 126456051843126) (lf 175926222913568) (lf 175926222913568)) (node (lf 1621357445551800420) (lf 111060070252556) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 1105931) (lf 828755799051681800) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1188963496369373188) (lf 864790093830291508) (lf 972854492306014220) (lf 1188963496369373188)) (node (lf 101166882275464) (lf 16643981336) (lf 972878686393663536) (lf 101166882275464)) (node (lf 44535388872717) (lf 131954281152576) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204310257855) (lf 1103512761327796256) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805715081) (lf 105562445086784) (lf 882786897804951572) (lf 10805715081)) (node (lf 11216124835161333678124) (lf 1144050655263916060) (lf 8781650087062056714310) (lf 11216124835161333678124)) (node (lf 119860928987282) (lf 136354072559702) (lf 119860928987282) (lf 119860928987282)) (node (lf 3260711) (lf 134704671424600) (lf 3260711) (lf 3260711))) (node (node (lf 10330573011789929414664) (lf 15033491552) (lf 882787997316579350) (lf 10330573011789929414664)) (node (lf 9076653868811560468630) (lf 1080962874132316212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958062288) (lf 136355548954736) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359063) (lf 6051207670890045292552) (lf 3359063) (lf 3359063))) (node (node (lf 123158188531856) (lf 1116991671687872536) (lf 765702103586127908) (lf 123158188531856)) (node (lf 14161584323) (lf 14631256148) (lf 14161584323) (lf 14161584323)) (node (lf 132507192058063) (lf 1103478675661520916) (lf 132507192058063) (lf 132507192058063)) (node (lf 9060384792) (lf 7305766411889671651336) (lf 9060384792) (lf 9060384792))))) (node (node (node (node (lf 1138823) (lf 17046757400) (lf 7453151215494289850380) (lf 1138823)) (node (lf 12148056227) (lf 1080969471201902616) (lf 855785095410728998) (lf 12148056227)) (node (lf 1026932878448541828) (lf 1080989267377651812) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1657386792259289136) (lf 1103473178237517846) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 86321394720901) (lf 1116991672963498036) (lf 6272586620770541846548) (lf 86321394720901)) (node (lf 1351104630041640972) (lf 100066027552796) (lf 972886383511928902) (lf 1351104630041640972)) (node (lf 5436465223) (lf 126457528238156) (lf 5436465223) (lf 5436465223)) (node (lf 3178761) (lf 12349390886) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 13690830859) (lf 7305631311597431685142) (lf 1220629)) (node (lf 8855301943827497320592) (lf 1008900880974118956) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426882073) (lf 139654083772502) (lf 66526426882073) (lf 66526426882073)) (node (lf 3473717) (lf 1103512763743715396) (lf 3473717) (lf 3473717))) (node (node (lf 10477894764999764770828) (lf 1117019160754192486) (lf 7969714100451206758426) (lf 10477894764999764770828)) (node (lf 855786745484361882) (lf 17047126068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1099008066820260004) (lf 1103473177297993736) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178857) (lf 8191047997842755108872) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1409392645) (lf 1035913685262712860) (lf 6272613637970259607564) (lf 1409392645)) (node (lf 56628540203047) (lf 123151745466392) (lf 936839988938145830) (lf 56628540203047)) (node (lf 14564335815) (lf 105558888316992) (lf 14564335815) (lf 14564335815)) (node (lf 2023603) (lf 134700241584150) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 12214919222) (lf 6272631656766815633428) (lf 647199)) (node (lf 1433647) (lf 1008892084881096732) (lf 7453376422963449479230) (lf 1433647)) (node (lf 14966972615) (lf 123159932829780) (lf 14966972615) (lf 14966972615)) (node (lf 3326223) (lf 1103490771766001706) (lf 3326223) (lf 3326223))) (node (node (lf 85771907383428) (lf 136347495596043) (lf 7305658333195195957270) (lf 85771907383428)) (node (lf 101716973740197) (lf 131952938975276) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826911) (lf 139654084640880) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 134704670769240) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 139654620708875) (lf 828753601639006240) (lf 4228128799)) (node (lf 140200551866543) (lf 1008906378532257846) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805189808295) (lf 1103464381473275916) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506553) (lf 6272640657369000624136) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 1035922481624170540) (lf 972878683977744396) (lf 73735)) (node (lf 11208532105) (lf 1117015860944044056) (lf 7969876238833885413418) (lf 11208532105)) (node (lf 120410416455883) (lf 14631305280) (lf 120410416455883) (lf 120410416455883)) (node (lf 206716307046488) (lf 134702523744288) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 3288473613) (lf 125356808921188) (lf 7969786154746709934100) (lf 3288473613)) (node (lf 12819226795) (lf 9150593952646429409308) (lf 7674755370644922777670) (lf 12819226795)) (node (lf 16174948557) (lf 1080990361923141716) (lf 16174948557) (lf 16174948557)) (node (lf 3391773) (lf 114361021104176) (lf 3391773) (lf 3391773))) (node (node (lf 10134634630) (lf 136347495612427) (lf 936849887629803542) (lf 10134634630)) (node (lf 105015777091735) (lf 1144026467618357300) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690018337) (lf 8855473108646722584676) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490125) (lf 5534689829625983565832) (lf 3490125) (lf 3490125))) (node (node (lf 53330676293649) (lf 1008900880973791256) (lf 7453376406470775062560) (lf 53330676293649)) (node (lf 106115288670369) (lf 17047142454) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175177957) (lf 118756651761676) (lf 16175177957) (lf 16175177957)) (node (lf 85771235328024) (lf 8781415865796572561416) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1138699) (lf 98965375320116) (lf 5903633724897170210836) (lf 1138699)) (node (lf 1342097980609806346) (lf 139654620708888) (lf 7453376415266868084784) (lf 1342097980609806346)) (node (lf 130306155323595) (lf 112155958083660) (lf 130306155323595) (lf 130306155323595)) (node (lf 140204243140798) (lf 134702523777060) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14027202705) (lf 1008911878976176192) (lf 7674755343157132083220) (lf 14027202705)) (node (lf 11879702701) (lf 1144013272941756460) (lf 8191327257303536304202) (lf 11879702701)) (node (lf 1531272257522401300) (lf 1080987063388209238) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195179) (lf 16443179112) (lf 3195179) (lf 3195179))) (node (node (lf 10404098780955983101962) (lf 1117015862219309152) (lf 8191246163922941165590) (lf 10404098780955983101962)) (node (lf 12953526455) (lf 8412724202890844700724) (lf 12953526455) (lf 12953526455)) (node (lf 123709555343520) (lf 16442785800) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293535) (lf 828744803935240200) (lf 3293535) (lf 3293535))) (node (node (lf 2886000675) (lf 1008906378532012056) (lf 891813892295540772) (lf 2886000675)) (node (lf 15235342531) (lf 136351925076052) (lf 15235342531) (lf 15235342531)) (node (lf 140203773452495) (lf 1103489670777962516) (lf 140203773452495) (lf 140203773452495)) (node (lf 14630838296) (lf 7453376393276635529224) (lf 14630838296) (lf 14630838296)))))))
set_option maxRecDepth 524288 in
private def p35328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x632a20c6510cd14d36326934ca62701ac989543f891a19caa1ec2e727a150ee2f28672a7d705cc0f14071a7d601c2a1cc10b02b91c263d7870882bb01a40ae5437a86e06640cb901ea86f41140cd90b6a86b0b1407483cd05e9058603481608dfb1bf413f53e5838a018c1a893e4a86715c40f8443780da10daa18d3510aad1cce3c08732a7330b3c03181c5074e1bd49cc542f859e07149cc83ad0deb1bd43d9872ea85b18f433f47578e6a1d5a355c6ab0dab1f0c36a542b8102037c14c8041012d50a6082816302a9509e017841ea84b01ac1b0815ca84700c420f532d811a4cb2a10c2e10c19357e25f85ca8d77163c6af424380c6090a061c6bb0185507e07f84b301ad507607f941b896a035aa0cc30501ad505e18380d683c30f340f054158e861a7aa09c73f0e7a0f5aa08c6d70e891ba637481e4a81f0b249cc540d8e8a1d3e3e2874ea813023416a80d688d3023c23446b580be030c35a87c30d3e01d4002939c862b0c5406b474781f607c235cc0c30d6a1ae43e187b30d3e1d1ca048426a8170da41e4446d811e11b216bc06b05ae035aa04c00700e9000e1a88002a80f501c236476380be10a2347c0e5095616b434744cb8ec6132aa03c02501ad501607986308d7f1afc061540381861ad43e1869f00e91a3e02f868ea8031ad406153ff86320f929ced39d04854d2602b9348a7f3017c9fc53fd8d461c4a9fdc16901c601e602f8078a7f300ec03853f782d2038c1618002a753017c9c946f9879a0bea365c5610999000e02f80030f021be4120800d000a4ea2001c05f0d4e1b2c00147318f4e1cc29d5c01301864eac34447038f021c0a9fac10b02bd4fce16d860c82bf01a40af53f182164f3a3a6c7350e991ade35b80c2a673030c26493390d694fbe16d86288d8300e402f80e3032e01cc3608132a7db4f841eb53eba79207829f4c05f01b6025c03993e78d461aba9f2c10902a94f8e16c83c484fb021413e46e98d8e1ba2359c76b0e6a1aca358c7030f021ac29dcc08901e60abc9dc53e18f721ce29efd3dd13e62da40938a94a7bb4f74092812d15894f7651a812f13a11a6e34d8772a6a732ac2b347b98f761ee235ec6bd01851dbe3e3876e8dfb1bf49a982f4a7b7173c60e53d984b60dba9ebc1eb07c94f562e79328a7a70fa49c8c0f127211b0636087c50d414f4625b80d68d2b03bc34a53cf80d20d7c0ae53cd8f861bf29e5c7b30de94f2637486a38f661a8a9e3c0fd0aea07da9e2c5af0a16343a9e1c337270b4e1433046ad8f8a1ab29cad39505f14ee602980ae8dff1f1437f53af83d60fa2378c06327711a56044804b015d1a463a680c30d2a1afa343c6f10df21a1c348869f0e964eba9e0c6b901851a3e06186b50d721a1c347869f0e8e4ebe9d78074a77f1ecc3a353bd80d20d7c0b053bb8df21e043a553b983fe090a9dbc3f10a1610ba9dac0d7004e057a001c07100060552388c09705ea1ab43e28710a767023c9d8c4b101ad4d3e9a780c28d8f1ecc363534f8d764d3c0aa47158d221c529d7c00708514e4604481af27211b163e186c48d170184345539380e2030c9c9869e8db71e9c36d53a5a74a1bc29d6c7c30de11b5e3e286d68e871f0c3a153ab8f8a1ada373c0e903c2030c9c986e68323022c0c8468b8212030c35b868b0dae05fa364c6c90f4e1bda9d4c15500e24e9e36293a58f861a7a9d1c7c50d814e860749396a73702349cd534b811e4d2a9cfc6910df14e7637c80c30d221af29cdc2df0515064e0458192a73307fc12041938226064a9cbc2f5272b030c38793938f861ad29c8c051015d1eb606483c88d331a643d6538f845e326a9c6c08b03251cae2fa867c8d3b1a74395538b8c9e19ae324838b0cd51a6e34d87bea713075c2b35387814612629c2c7b70e371f1c38d53838c9a4e0a34bc7b90d2e1ce41e7538386420d229c0c6490cd54dfe1028032a6fb1e3434d937b8e760f423e4c1dd07a11c963e48724a6f31dbc3e38786a6ef07641e8471d8e3a0f4434b8738a6eb054c1ab53738dc21dc63dd8770a6e3193c33e536f82a605d29b6c0fd07d11b4634d86d08cd31924334536b83d615fa9b4c76d0eef1f243bb536787320e6c1978288a6cb1b8418ec7bb0e390c2618e830901ad162e016802f0b154d8e05181e903694d8610682e105114d7e0f380a303694d7628e81530a1d4d6e31a8672a6b30b7c14342f385e6076c1eb535785ba0a2299ac56519571ee43dd878899470e641ce808d04060b7c1444ca187660e6264ec3fb2669326e3268385068d325e64b8c9b0b9a174c6514c9b9956173c6504c97993a326c2e88c96a6ab1bc49a9c7c30e1d1cb63e1872ca6a3032c0f847498e924d3e3d386c8a69b0c8c1a34207819e034c0194205840a081c323534b897611b29a4c34502794d1e03686690ca210da9a2c6290c620b6c9a1c4c301ad4d0608884f68ef71f0c3bd533f818e07d2337c5290cdd4cf6324866ea67703ec18f53398f861d8a99bc2db0c154cd604784b908c94cce326822f0b49089611c822500654cc62938662a65f18dc339532d85c20a2a995c209050d4ca633093278b264c963db87938f8e1e4a991c637264317a4339531f8222046c0d9531d89ae13ac06b531b8a3e198a98cc11b031d4c5e98b8ccf0a2e33fa98bc51b0a4232e298ac2f10c3d4c4e10482dd04b1) (ReplayFast.packedGroup 6 0x9f2124c2cb03fe0d441ba8248aa77029415c5539858207f4149827caa6f12b42d48428aa6b185417d553382260572a98c39305be0f0aa97c39326b153aea758564aa5b0ac4a95c0f3016554a618e8738aa4f0ebc1948396aa4b02b40dc552385b20f22a90d52107d152de1d094b6aa4351bc2bf551f8a2a13f2a8ec7930b25546e18583e8aa330e2c99e5517844e0d1aa8ac6532701051e086818c8283051c00c8140aa271b7c3c3551185be0f1aa87c0f509e154362ef8630aa1703d405955098e460cdaa83c323073954163c98590aa07102c23d5501815a06240db54ff863218aaa7ec22f06994d1607d93450aed53ee274857ea9f353bc27e54f783d60f8aa7ac4610a6953ce0c48536a9e315b46558662a9df1dcc3df8662a9db0c641f454eb8f0e1dbc27e54e983ba15b2a73c5850b0600caa72c51b0cc5538e29084fd09f6047c20281b90932073c262856ca9c318f429a431586060c52a6fc5fd0bf6035ca6a94dd89de15eaa6dc5fd01ad536633194d7a7c20f42a6ac1e901ad534e2898662a9a30bc414e54cfa2da15eaa66c22f068d532e1d083d0a9930b84a63c2030511530604380812981531618583e0a98752d437054c1898e11e2a5fc2e9039e0f92a5ec677073152ee0418081297307640d154b7839e0f8aa5ac7b90cc552ce25a84ef01ad52c625e86068dc71d7437151ad80c61d2c9df939f27820024121516d811203c406b511780aa02c2889c46908da0fd424c41c5838a070c8b641c5838a444c0e591ac838b07240e281cd222d45b60e381c522d952be3568744a95b0fc4a55c4292953505403a54a781fa506aa52c0610a161ebc3a4815aa94700f4a50c0e500e94116a508fab01b64112a50c0e301ba3d62a4fc04b0161527616d8625293712dc30354998226063298cc52f2631081632382050066160c11d5497879a52560df8070a92707241a881548d8704340d4818c8d1b03840218477013506460c68191023614d2204c69f00e904de36186ef0d1a102409b5491807601d297dc4b50aad4b7e97d84a109564b7a97dd2fb093e4b8aa47c02f021e044421b946d8b6616e4323539187be4e440d78051055e51b2a34c1c728d1523616c831ea917195c33d548986b60d8ca43c3ff07fa191aa42c4890ce54f969d282428d930d449f286c90481520e2fd867aa90307ec9fc93a5048151fe1908346a88b0b24a22547d8d521dac266547b821205faa3cc34f02b951de03480d6859b0b349e046278c4e19caa3ac5e10ce551ce0e2817ea8e30ca41ce546f85b25072a36c13f028e043c1a3546b87da109aa34c4ab0f75519e034943ca8cb090c0088428a8ab130ca2a5463897e10da9a1c2e726851026204821aa8c34f240f152ffa60612bc97f54558cf25152a2fc47701311ac614a86b0a8bb0cdc38d8737079d516e1598672a8b30bc45cd54578a16056a265c73f09955156173860aa8a700b411d54518272087c019544fa87e02caa17d42f078551361f98436a88b07fca22544b80ea51269d2940ea88f1a8c03a5445a79a09faa21c64d0c920e32a17c2e70cf550a61f68428a83f12cc21b540189d218c29fbc4df0c614fa633c82e7078d4eee016815ea76f00b408a834904754d6e20b85e526b616729cec1bb032e00e4038534781ea122c05946fd852a0b040428711000a1bf2358c0970d6209f21fcc3f907ee191a3e3c0530566123c05947c5838e1cfa380c0df00820a6438846f78e024f2ca0743a78d3e1b540bf4375874e1bda1b6c36d0c7e0dd23e1c2470e634eec21443a78e620e9a345c1c70d151bf616086fc8e23020438847bb80c64e72347c2c30d1d1a1e03286868f67018ca1746cb89421b2a37cc2c50df11ebe25393b68d83041c36047a981024fa23d3c649268d1e960de94288f4701b4a0f47a1837a4fda3b1c49f0ec519be324866e80eb017c03a407780be01da039c05f00e5090603182408137020404d409d810202720bfc08302fd060e041818288570194215442980ca10a204bc081012d109e0328426885f0194217442d80ca10b20c0c0830301091603182448493018c124424780c6091a0adc06102b5055e030815682b301840ac415580c2055222cc08708b10266040809884ff021413f445b810e116a3bcc7bb0ef11ca63dd87288f2b1eec3ca47598f8e1d62382c7c70e091b7e3e386de8d1b1ecc346478f8f661e82377c7b30ddd1b0e3d986c28e7f1f0ca0046858f861a1239ec73f0e791c8e39f87228e1b1cfc38646e58e7e1b92369c73f0da51e363c7878c8ee71e3c3b9475f8f1e1d7a3cec7af0f391d763d7875c8f2f1ebc3cb47358e6a1e923c1c7350f051dae39a876a8f031e043d447418f021e8a375c7a70dd51a263e286888ddb1f143a046938f8a1bb2009c69300251a3634680128d131a2400946858d0a004a038c0e300be01c2a07c063281d4d860469360a6af02349ab5359811a4d62232c08f08c902de04480b681670224059459f8c96167a1a5c64d0695119e047846688d7023c235425980d60962147c08d051d0a1e046828685130234144428b811a0a2a995c08d26550a36046828c8163022405840af811202ba05ac08901691676325859c8b4b192c2d245a18c9616822d1c64b0b450d263268348869b19341a643478c9a0d1a336c6490cd94c660459318831f022c0c7418d8116)) (q (ReplayFast.packedGroup 6 0x169c3058f65248e48c42d492489ecb3d9497a85ab25ed3d962d685af262125d6036806b261a4bac2d6923c911701b495041d3903e048e28980c70c9e583c1c4866b03ee074c09188050fde1f940ec87dd11161592480c015004617942f4823a9117034c03580670f0e1e4438d873d06720cdc08f821104e60ba41e783a10cfe1fac2aa87cb831206ca091c1d30246583c1c1864f0cd60e24289806d00d6019c01080150ad624040ee888b1eca050cb0d90110f9604b44ba8f6f0cf217227b2c06b00d2019c7bc815312912406327960f0cd6074c091838900d6019c010801510e63d9448081432c365894808c06d00ce008400a81432c3604b47b585ad1ee13d96b0783890c9e19ac439838303a615ac091806d00d6019c01080150b92050cb0d812d1ede3d9433c87cb80d2019c01080150286586c0968f5f06a23da22b5c8b503ba22a20e9c123018e193cb07866b03ee0e0c1c4851300ce3ebc0e9806700da3ea47d8806b1f4216b40348f750fd220341a885c90cf23e9a091d60f0c9e19ac1c4851300d6019c09187cb100a1fbc2b587e48f97144cb0783890c9e19ac1c1812303a7074c3e548f58e360ce23e5c06b00ce21f449688f50ad715ac3c387910e361cf419b83d704221e16174827283a7008400a8143018e07dc0e9850d825a37ba0e9c881111621ac2b5878526b9048e01080152c1e0e240a180c70c9e19ac0fb83830a26034c036806901c6586c09189752c4e20440b4816f2126423c84b844509e21554846846f007a52b403a90910d4214c424086ad2022562c04c412381c60174b1788050f961fbc3f487e50ff601e40e9869f0aca1e1c3c4871b0ede1ca43bc8339066e13ec286803902460fb421286852c2a1cfab17c06d00d601a40b4816f2106423c2d69098a12705a40b7909292eb25d44068901112624cc0ee812d0ad60ce418e8788ac5b25240ee88f8ac57054cb14d119224a16b488f562780da01ac2fa85c8ac4b04b47b2562387660f92aeed5db2bb958863c6856aac3f234c437812d0fd558760358069077a0ca41bb561b8fee24b40ee88f4a6d3143c9b484faac3301b4034806722ba3fac0b491d4ac2f01ac034832106e558561d18354ac2701b403596118b02171ab07c64f27011e163bb8784ac1b01ac03483b706d9582e092958aac13581c9b4935cac0f04b4a8f560585861eeab01c687048558063208645041d57fe14795fd86520e62afdc2d1048557e626494470ecd502e171940aabef032c06486790c1957d6083819b02fd57ce32b867c8d630b0435855f18806191a64ec531193957be08b815cabdb535c33255eb824e0f4427e87710e7157a60f684e50af5579e0da81b9021a4e32af2d16d2225578e25e840308cd5786a6a857aabbf057c1bb4ac1abbe2736af089cd025a2b02af0c125025e28c2aefc9ef1522049c5b255dd8fba1fdc09787e4abb7576c412812d1065576e093812510f94ed603493b4abb354143db55c5812a5712aebc64f0cd157562fa95d38caa19eaa0fc451283e1152ae8c4ff0eea1c8c19d55cf8cae0edc33f55cd836a06cc02880b2ab9716042ce55c98bd202b415c55c78826106c01955c5834e4dcc28054278032509aa84c055016d1e6ea84879aab871c6c19d55c1811202342f38235057556fe11382b4a7cb089c1a64dcfa7ca01d2427c84f011202346e78ecf052a3aeaaded25920c20a5493c48f1a702193c47855bb8eda1ddc28755b9824e5622395c6550e5556de08f84fcab6b023c0458538ab6719449c055b182a6458aad7c215067556b629f85ed0d0156ae2058590ab531dcc27d55a7881613eaad2c5550d01568e29295a1825a567242cc15310b140fe2f0903eab3f04bcacec3392b371c8caccc7c10cc5565e2e99328ab2b08ac15a559381120234189909eab23049419c558f8716563c476487f8112022c43f558f870a1fb4438958f105a049419c87210ee6235cac488daab1f21c43f68089011656040f588dd26621edc38d8339023e06daac6c215265140fe047808909c6125281ac08f0116153c29c5019811a40d480c8199033642ba80cd0350112023480c8197207d21fe0f581b4906b20d443f87e7025e1fe243fc127024a21fa41ac7df104e04b441a558ba0fa40440cc907eab13146427e558782a61464093850f26d213f2ac2c4fd2b070ce43918774ab030224abfc08b036955ee0a48356a3370224046957aa13f178c15c50358112023404590352336067484f557d806e52b625294acaaf70c2c15c557986ae198c34e87c0aaef19343395575804e0572ab9c69b09f940e60ce8197207155c6174861ca64f4c9c32f50478336411aab7c055016555b6105820d0c8d55ae323820d073955a604282c10d79503625283f1085e503422d556781fe13c2342c06303f61a127a6c0df01d23d3210cc1fb04315596028956381e60a94059556187260632aafc4830ce5557607d80d6aab70b54151955984060a1aaabc2d907ba0f0a992d4b50e714bc698792430b5e4bc22ccc5d30b324c943305555844e09caaa9d31304e55546aa280d701160e7280dc47308e2406aaa7c61b2a9b1a643de554b80ae050aaa4c5bd04b151ee0e1947aaa8f4f9c04b5545811a0b7c06b448d891a02cc2f184f0aa8702cc2f3841eaa831a24350553f852a07fc13e553d80b600ca1bac1fd052e) (q (ReplayFast.packedGroup 6 0x11e43b086e5034621024abc9370a5226ac40989572d1b59ecb45c69b26355a2643085e713095a1e3dc8660ad0b07ac2bd5683a70219a4b40c5c30b8210ec12e85a0acff59fc2f2891eacff2614b3f88610bd2247ab3fc0850102085414f8707063a0cdab3ec32906dd59ee0969588acf3101422756778ca219aab3ac3b72be559ce32185c6ace3187caa68664acdf03948cf566d86460e62b35c0f50169580e25e82e10c0d467e7d396029837174c2e88c1a9abb174c2e88d5ca08f145c288503ba076411c8cf481d903a1fe428b87fc8f5300dc3d4566980ce03bc9a1566783f60b3c120549f81de527ab32c64707f2598e2c48032acc31484993565f873a0f229abc20926ad522e1e2948b0785181608993ce8403080412c46038c060354302565d80aa02ba9d5c0830212070c9d54137808e04da668c5190a3a147c6684949929224b6496851b124925262908517129157662e795d90cc1201640285150ff557ee2d795faacb7034c06885e10c0d59660349124acaf06ac05856558a6e11b2b29c76f0f0e15b2b28c6f3048555a613e87032ad1593e27b8646a07706740cb903aac9b073c3c6856cac970f5c2b6878d0e7522d625288b48e03072c28581568ddf0a640fd82c30e02592c1e586af0dde4f2c10c8241066a0d3c1c6564b8532025ab24c1cb02a9591e17883d680070724001564582de00e4b21c1bd00e151860de80e328c159060ce96408d1302140ff8688ac83037404c563f80ce008400a864d0286364ab1ed54d0c3151860b4946100e558ee14c809aac73177cae547838f061b32b1bc1fb048158d60b490b4ac671a6c27d563183fe1eeab17c2c906e91bc616486f0ac5b008c14456278bc619cab12d3cb048558761e18ff6a70b4e1419c561b80420054addc64d028556c60c495fca957195cb0e53798cca1edc3b785028b9316042cf4003859e000a2e2c5c90c7617129b4c0c703ed4b0e01b9392a3a7456c0b491d2a087494c14a9272a06f40dc8ce819b208540de0ce8197206d4926aec8664a44f17a40568498a31b0f6c0fb51278caa589a88ed3530cc915ae06980250ad522d61f884589117219444d8215131110be3db871b066d004e009874d085d1a1e06381f7202115ae2f084668a1b0e0ca8a41238ad6204488e81530a1a05940b4888b018e07dc9618513024613140368067004200542278405116a1a1c91388ae916b008400a92271169447628688110ad605940b492c30a26048c262806d00ce25242278925080a1a1e2b393790a0515ae286888b018e20440fb92c30a26048c262806d00ce15ac0b7844f2c361014b1695bb09fd15ae07380d300da01ac0349123224a447c88c8557093e16b43438fa70ad6090a7d3c011000a52aa2b5c2d1059e449c33c911c8a1b143403480671b2d143644580c7102207dc961851302461314036806b00ce14341a7815311f22524b16844f2c4a3ec47d08fa9080a40342d6835126d246347d3450d9116031c40881f700ce008400a856b1f5e40349c08389070621ac45781430a1915ae44580c7102207dc01080150ad6489e920814307064042846d60f103d222e1c5908d27021944806880d111601ac92492268ddb177c2ce440f881e1bb435053fd86260fa2808c06900ce4042846c123098a01b40339311089e10141c592c30a264e04328900d111642349249369917624cc4a8815326d14c46329838127014b2e2f38672a587048c262924780da019c22952418ca60df4b0b51eb8f36164a8e3d3fd05f1048e091900d262146369f485c89f9b01ac03480671f9a450c0b491c6a01b034c8c64123a48e0e2c091806b2586490403491932b62403492380d1018e07dc8f5816907061fa41a8962f25954b0e09195b1258658c48068069018e07dc8918173100a14543fb56318716491a961d247071656c42848123201a05b4923838300da01ac91880d10fd20d44961962fabae0f1a806c06d00d2019c8068f8b0a124002b12c0c700ce07740fb8faeac2b18242e455b192c6193c988c1230cd1491e091924700d201b403592b32542458c91385090cda19444a892498b5a4ae2923c0d30cda46363278556a2eb3fbc0b58f7ea0233d948088f6700d2019c849c1631efd40460348f6500ce3e927b2cf6502d205bc8444f65a166059488d497582d247620e9c06900ce3e2c8ba8fae8247074c09180d3018e155c4ba90111eca0e2c0fb501181a6155c01080152126050c1c3837d2021424e034806721263e2c8bac1631edd424e034924702de425a808c0d30aae42340688069004200541e3856b2022491c0b79093212d404603480671f160d447fe4f6580d2019c7d79247224525d680881d30246034c2ab908d00da01ac03395152b6645d44ba8f650c4a09da8bac0d30aae01a48c6501183a6048c069855700d240448ba95152b66463645d95b112a145d609180d30aae40440338649018e01b403492491f1645fc8c6844509e245d401e838b03ee448c07194ad230e4bd623f8672a493048c069855703a6019c0108015248e49241c08387119e050c0a98f6f124a04b4440524981a6155c0638067004200540fb8faf02c6424c7b75247818e008400a816502d20e2c0fb90bb21270e240a1508d818e01ac0348067004200547e7914502ca05a491390cf2392050c1c381f6a023034c068806d00d6) (ReplayFast.packedGroup 6 0x3032b82c5012deb1dcc3cc56bb88065bd26f0c2d51bc1083610696baae071484b80c51719f95bfe2e8865eadfb105cae556fb8226063ab7cc3a12def1c7419c56f587ea1672b79c3b32d3d5b5eb6b96d5013a5bb6b768d3aade3174c30d56ef8f6e1982b76d6ef0ce65a7c319867b097a11b4b7683f509ca029424c56ef96f6330c56a8d23025e34e4290959caddb11b40129544add7105cb5456e98b025b92b73c7730a015b5e04e96d71a75441e1859106adcb19442e056e395de04bc67256d78c92193c33d84bd08da100420196d6adab5b74b6a56e1ab861edab6fc64f29055b7625e84d5061e18ba3bac7750e7a0f3ab6dc12f15a95b66b659482adab0c3cb6a5529867254a41eb56d78c9e5b5ab6ac09d2da95b5e323838f0cfd5b5623680250502023c06b84e70c611b8e37181a6ada703b426556d187ae4f869f08660ad9f120431856cd8cfe5b2e3198672ad8f12f4316409dad7e0272b62d4ef0a055b0e2908502ad7f023c23080ad2d865b140db853709ea5b1c15e820300ae5afab63c2d5051e006c0a156c5ad86117c2308187015a5b14b6382bcad8b023cb6256c7ad8e0c34a0456c9825a283ab63c02301a20a3ab62c20304525afab61c189264614da655ccab0cc9027604e932ead830c2c15e56538a2a04bc0ec96532a3d5afe14780d100655af62718630ad77080c2cf532fa65e14dab5cc12f15e55ade20c8498ad6b560ca8f5325999a2b146248ce7196e4ddc28d9324ad67076429094d8ad63145cacf56af95e65ab6290959ead3b137cb4e409daac20272b52c51309f55a7620b844eaac35a74047845f18125584b528c30ad3b117c230808f072619cc319867f135e0a0c0c5969cad4b117c047868105c25a92b55c3130c595a76707803309ca02942bd849901f6016c15e409d813a5a7460b56a984561692b53c5210a2a2572a89c7b70cbd441e11582bc9b77577488346af83b2068204ed69d17f65a746048dbb0d5e02726f0c2e10c551abe262808f08be3024ab0817d1bc24d3c5a78aa3025e2fa435781d90ada544c0d056a384120b74147569f8d0219fc32a9602a69f19243394e0d825e076485c4de198120c2cb504dbb80320632604c0c9051e00b40c64a2b8c9e19fa2b1c10d0289027622f856309325a74230846f01391b1e28d8a2a8d5f148428a8c08813b023c339969f17f6027416a96a4813b5584319867f29320a4415e863104065a8c14780d1057e0b740198147020636ec098812d025e37843d4809d0d5e1b1c706934f03e215729a7c43b089236a46d987011b2938367548f09292638e26f0cdd11bb237846e68dbf269e37226ddce0d1c0a37f46dd8e131bee379c25080e1039a185403084caad3f023cb5282d52d3d5a96147802301ad5a7e04795610ce618cc33f86312d465a7ab4ec56308be1184047818b07260a0c33986330cfe26bc70780332d3a03fc11482bcad3b126402d830d05795a6e6ec8de10ac2370a2b1c45f08c2023c2428481015602942b18977182e383e14080d68ac7383cb4d8bfa8abb5a742ae85631ce1558616f95610042035ab4dc08f03160a0c49a8032a20f42e48818561220d383eb4d96a50316043455181f1025e383c70385611bdd5a960c6808f0502035c033806d089d5a8e1708608ad4307c41f2569bad36062c5a7534f80c603b40e6835109424d3ab4fc681173d5a7673685611e795a6e047889500660a0c5a756998b9a47aaafcc0e72bf151461169450a76f042c9db471181be1c42358c0df0d6154d60769534a7d7038c9f5424983920922a52c1cb29491b2616786c8a91f1304a4746fd81be1bf2b4bc643073159a60449668ac770104b1d468980c61a220e3c1c70305123607a848ca8bf0384a2f569585b255729fbc5e127ed4e760b7939c84fb0b2c13e46cb81d61b2a37cc0e90df15a4e254845a8f5f01943d746c182de1b02b20c03f2c813d360728f4cad1f17342c9554985ca5522a7ec38529f91e9603087a4acff0c8c1cb532b85ba4caaab8c487055a52fe2b4895701654d96029823a9baf11a42338031080253cc1464dc184da18ba4abc01b003a225e14480d508cd1ec633d86810c7a0e4c29b478b8b5e467a3afc1890a711c360c4870b8a6e19141ce45698192032c144803108cd068e0d188972cfe021c0408085134e15a42ef8985042a0a7c385875f08f6102c49b46e589860b8406b46e3a6ca0ce22b4c9a70bc621820d1c89703461c343ae87610dca25a46eb88410dc61e2c29f967f08de020c04084c70ad2073c3d889571b82573407a8e509baf020c04081a5024a204a4d5c4c70ac91c364b4870d2cfd255e0c488e28f63020c040808512d2238c0c48e4b055a3702386d4c10dc725e42a789b08347225c38681a30f62238a0d1d67f1082241c0d1897929821b8ca5d41a3acfe020c043808112ae15dc2bc84c5039e11e437181a28f6359fc2378969031214dc29c863d09e6119c25e867b13611c3644b860f2cfe021c04089ab12f2131ca6087610ebe1b9438687b1297e238c4d883b32ae21a0433f863f0caa32841cb81ab2c06375aa5fd68f297d5a4631f8396aae30ecc34083e50bda55c2a5fc0830102021442089b111c621840d183b3297e0a72b47c083010221044d888e303460ecc0e7830b07c926ae44b967f0106021c04089570aee15e426281cf03d6)))) (q (q (ReplayFast.packedGroup 6 0x5d92102c75d2e5e0c0c04782050541165e133863085431d74a9d83032eb22a545438ae3042a0cdc38f87970e12165c20282a0a997073ca655759a82e1d7418197632a765d62bb4c5132bad5d9e10a93d4aeb304bc19c87212d9e1dcc20284fd09be144cbac5763aa76575422f808f171622545c9976314560efcbb2c0d709ce5d82bb1cb9d2bb2173c20286610f7a137c3ce84990d2a18a422785ed084216c2bb0c31b0c612e062908b80a82f505c674575f86320f82baec78f27814fbe9f78630a7e74fcc318441dae5e117c0c4870d0a6e19043228ca30732168c16f841d05125be4badc0232a89081620b82050b3a16940c4969d8c86328a102c41709be12642ce86950c865a740368204aeb3126434a84548a6714cc32342058c96105c24c859d0b4a190431d805304090a8626f93f709320ba404882a0a82f505ca9d8af2ae9f0c649fb573d842a5c6e2178662ae2b0c6c06b56f981465c52a0bc75d173e505cb3dd34f1af5505e09796ad29f2144c28b971b19f94dceac1967a9be7073c1eb4c998636505a3cac4df0c511d76181937319325cf43ca875d15891e6e327867a8ebb0c0cb9e879508ae1e6c5908c8519aa085404a83370e3e1c243ae82a12d2211e23cdd73d16d21e56181937319321e546f98ab7150e2b8c20582150f36165a6f9ca9519331c34b6c8dd68f2b4dcc1818795025e3264b7c8c99032a2c5c10a973b08ce00c4017801d047605146f94c99832a2ce464c80952e76119c017801d016e05146de56bf825e5afaba6c40b012a5d3ab5fd6bf2e995a9629486688f2b575422b847b96b62bec5c58b930816025423d875b0f2a1dc42c885cf173a5a94aeb5373a6e633a2babc053016d5d4e2e28263089d4dce9b9870d2ea62bcabaac215066d5d4eba9973dad765cf2ba9c3032b5d57c620095f0aea3145c594574f825e11ec3ad87710a01225e44b8957297e0624b8a569185d25a42ad7cb9f025e359c654840b2d9e56bc5a15731897a035ab7cc40b2dcd5b3619483af07315ace32c967caac3047ca7c54cf8c7a14da9b9c3032e76119c0188de19bc20a2244bc02d005e225a992c05301610c0e9a796b326e654ecab083032df2383cb6683a1299e4c92b7ccce92d674dcca9d956106065cc470796cd0742533cb5996f9025e2bc455597030cc61edc3e0871b0e7a0cdc1e7821105d20adab7cd74d2df23552ba6d70329f15aceb598b9ca99f023cb6c8467004a035c18a84ef299e0ae2ba5c40b0b9e4922ba4c52129f15d1e2e7865eae6354ecb988af32e8e2e7c09796bf1af55d1e6aa8b83025e5ce6b8094f8ad7f53e428996beae634dcca9d95612e725cc2181c0c901aa0c0c23382b9003a02c2b9cc3132e715d1610885a4ae870c3c99f5731aac254ec6bd8af318f61484b988b9eae730adc15c863104525cde07a80b0ae635cc417497372e715d063b98502ae6f084415b5561a6e65cdcab0573f91ea1cdab59cb83152a5acc5ac5737861e0a0cb638467004a00bcb9b573d88ce5cee25884bd0c515ce6097959aae6f023cae3859d0b4a100c11b8032ae6b09e4b99d49f05795cc629081d927d95b1e25896c6ae5f13d40c58536ac6758cc33156cd87665b32b95c63f19415a9e2588466ad2313143185561a6e654ecb53934f2baa5cacb48956119ce33742e796dd8cc21edc38d93dd06715586b6e840b2ac22bc4b96c12f2dcf0ce4b67d6e70e415586b679560adbb329cb6796dcad235754b95969119a95cae5b49729973a2e2c5ad8b932e4f102caec5719877a5bb632b867eadbb558465356a799d24d3c5cf93732a765a9c6bd96cf8a265c0cb5fc4e90aed5a9e6bd95618cc655843db569bae323522b48cd651a0e5ac457155e587f612e423355618ede13f427d812f15c6102c55b553b83124cba9b9c09d0e1a158a99fc22b056d383eb48867e959f145c5674563813a158c3ebc39d0e1718e433945638ac6063c01796dd08d9158e04e870b0316117c2308563011e1f5a6ddc6df0e6d1f5e49a93728ac7023c04e845f0e16383c3eb934f2a7600542b1933f090236ec4bb533f861e0ae26ddd6a7267e14ac6dd553b811e027422f870b031611849b947d789c615ec3398639072e1f5c06381ee8faf0c543eb82e70c594dce18a82b7057202ac10e80329c1f0c4cb6782b88faf0c54a9d80d6813b383cb5f809d11c61f5c9a793732ac2138cb7655618fae4dcc9a796ed0fae4dccb8682810af65b74af25373aac24cba3ebc7d71c1f25a404e4911825e06949b9951e8faf4cbc1c9845f013a0204047969b090219cc3198dd10cfe5c9c3eb8e0f01fa03fc6e18dcd079a2442b93c39308be023c3eb8e0f01fa03fc1f2569ba65e062c22f84610506027404787d70066383c055849900b60af407d867301025a6c4bc5725adc2197aacdd59b06755be65788c7903b25be2b91c46d09621262b6bc1d913a15a7e1bf836c813b0274b4f8c0cadab00b49c6569fadae0274b6a969eae43047c19c571f8c9619cab4fcd3b2d3e5c1ab8ed4e30cc1138627080d6ae1b0094b8653eda7da198ab8dc4e30aed5c6628a8d0aae2f0c3c15e569f815a12f4236802f003a5c541c9969eae2b050c0db571384aa1712b88c02f2e1f00740a1570d81a611b2b85c1f70369538e3db87bf0ede1e34a71570981fa06d2b83c6730c6619eab6bc09d2dae) (ReplayFast.packedGroup 6 0x5eee9ad97af2f765c044ab8c60af775ebc0c49653163e310c6678cb105e25ee46688a2eaf73198cace87c11be7047c39e8df303655ede624895783125674acc811f0e7a5e8c0d9801b039e5d041e88645074214ec4ab839a883b062420e8538af5f5ebc5bd57b5898a14fc2b257b38bda19eabd8c5fb09b218a2bd7cd391a46330c290959d025a2942bd6c2032e195eae29f867eaf53177c2e44c898a2e3222bd3c5df0b4931fe28d8c7eaf4b14fcb3d5335a66a198abd1c1b3036e03c405957a18bbe5e3abcfc5fb0aa95e7611885a4af3716142c1977aaf2f190c2c2974096e30e641cd9797065e2dc2bccc1432e895e5e045801f2f015e5601684f728255e4ebbb839696e32dc4bbd5791811600a4ba0578fae8208341ce577d8c9e0eccb3d977d26e15e3625d84bd0f355e262e385c104a61822bc2c06700da031c069978496e3034414449edaf1227b428f8b70af170f8c13383e4af13149c28d89e8af0f5d040d981b70036079c059578589e2113abc1c0b303715e061cc839b011a5ddabbfc08b011a0e6abbec4c30aa9560606281f72b015deebbb8033030a5d02b68c5a3030a057cb685779839e4d4abbbc32f066200cabbac08b011206dab79c39b0732023431f96f2aee70774528572bae5659eabb8c3b307c55d160d981b701e207dab91cd7705e22d0224bd723092d5cb617883ceae1b0b5414456fd84621682b79c3b326ce0e6cb71c2e10cf95b4619483bd0cae5d341bb56af81aa1552b4ec39726c2191ab3dc3b30cfd594e32595df8bbe19caae5c53b0976155aa71c3f508cd504e325832f0b0a191a9eec25d27013b7e0f383e49bb728942638a74994b196412a85810b852cfe2ef934e96530ebc19495de912f1674b4e85a48ee31794b7e475b823e567238ec25f0b891c1e3298329072e0e649ab81852bbd0a763838739079e0f5c1d081cf072e06e413d809105391b8e38e83368b470ca41de839888f30ca41de839688d7359c2058ca888d304b453c4457813a115c234840507ea11ac2d189350dc6105c23384790eb6035406584b1097a0c7c3cd8771150e2adc76f8aaa8ee35ab45948c788ec304bc19c475badc65b9a371c405199a5cb456d45a388d611a41fa809d0b46542423384b11aae2bcc6bc8b431952131c6ed45a3882e11a2235c46907ea225c9ad87b108d511a604e845708d2168c49a94e32b9611e43718761025e2ca4b3d875b0ee2547c62a4b29825e5d1458b84c72ca62ca23b0c93529c6572c22b84790dc62a1c55582f10ec25abc57847618a424f74a7c46e3967e5b8c5778ca518ee02540ec86e288f333945908c85158a312423c81d905e2504c3b055cb926a1794ae596d12de65c345788b4118f204bcba2c1d92e730bc4a94570d8a42179433187b70e365d1419b56f395de5ab46bb56d18bca33945908ac51892339c17896d10ba25bcaa71c935199a354c5988adb18c204bc17894e32e723554b57ca2b0f360e84af1945d04221682a71cd530bca572c6aa96fd1a9a17449c245a388d2027422b8d570b4633a46bc8b4315e632a4097847929c61d6ab3dcb0f187211e6263809508f1168e2f28d5708d2168cb3d54e38ee2547c68d45a3ad5e33a2234c09d112e11a40c485370c82191465185a30bca1ec2234c9351a46538c23480d5019612c418f8d37165a317c6488edf85e2131c76f54e38bca572c69189351a6e34e42f28cc30a422cb462f82f10cc61edc3e094e30e0a1c6c39e8091066e0f3c14e8211074209ecb8685a2aedf16042d048979a76107638688970bca1072b79d6fd19b9599632a96649bb702546ed55cbab96193c515867b077e52c249ad6f312695db669b8c5f165a349cbb5c2f1042a51722ccc2150b315d9e0d4818eaeab198c3db871b2eaa2cb2bb2c1d90acd40960a99024aec719642c48646aeb307749a9574da6ae0e5aba0c39d07320b7c144572987420e6ab68c1d92da15c363218396adbf126434a844ea6a74d4c33156d9812a52e2b63c5850442167a111c5850446167a102c51b196d0276102809d19855aee32483290ca6191ab55c5e32d555ace194839eab5f18bc2e2826308a54e1e1748df2813b0814ad796bb040a0274b6f970708d1027610296bb2d66027426f970d0bc25b6423683f52d8e17f40188289270e007424c9405015d5aceb5d95d5040a5accb948d271a725c9cb9dc5cf1a5d5c9eac68b2cad675acc23455af8bbe56bab83c5e1269d4e1e2f086731c1e18e4aa884e7270d5b1e23683f50bc25c340478681077e035c273862d01e6126204ec5e1040a5c34047809d2db20c52b59c5e32d655afe09684fcad670c3cb635505881654122b1c2552d6502762b1809d2b915aee1028d3aab5f5aecb9d846ca82f144c2294dd7824e27e2150c6330c6a1702102c2050ce2178c2ef85e10542375caea941716422da466a8cdd2ece339a6ebc2a119d111ee274862e854308142f085df0bc619c422b82a12baa505c3d8847b1bae2b8c55b8af12e4e2ba26ebd6bf194e3594ba68b4088f711ec54a47b18e1a375c25e87b0a82f193c51596df0cf6119caf184010a6e0e4432349358766383a150c2050bc2178c1508af30bc2177c2f195ae8f331d043a54797ae821e623aec3190c5d0c0e1949527075e194c1c0935706dd0a8644b870c840b1d74a0b82052e0e17f422f808f126a)) (q (ReplayFast.packedGroup 6 0x5d243db811f0f260d241a58211040609ac14480c901aa0b840fb85550d061954b4c8a532d1e293ab4cc1dd1f5a05948904d5386465e441d083bf1a721484ba48663023e1edc3e0834906961dbc39e84fb04d6101462f83d103ba1ffc268845489c3330c22bc1890b460c8c651934d2e82008c00d839d26ae59b41df97910c9a138433985e12f82154c22b93e92a8a370418d827289c3193411284e1176317ac33944e183120c8c651974100460e749ab966d2de6551405181b501ee03ec139432f9dbe035a181c303044a3514181970f065e2ec46918649044a06246f9867309c217aa5d8c32f06065c3c5c18b312e0e354c10a96992cee3532197c3031a465c3c1978bb0a96b0e849ba4bb1a96a2ec2197c30318c2355c1818b312e0e354c17881892e1e2e0c10a96f9065e5ca4a2e570f8606504c6ab567d86525d34b3e54078ede56229b3c08f280d165e096833889c3062462286452e825c1c3ba430389c234ec2cb936709c208940c48c450c7a19141cc839d06065c1cbb9938086070624ba08023073a0e643248673060617ac9af954508be1d7c29f8d1b17be33a4b048a788b2f13845cf936709c2165cb26c1891a75560ea99815d005a0cc4ba0545380ae514aab5c5152b4d52fe9ab85c2a6cf4d9c2708d3aa6df55acba0536789c22ec66228645176131160c495cb29e52ec60c48ca317624d341be951096e30e845b8479183120c8ca884487890e06d2270d58309c10cbe197838f0f211386b8794bf0c9219cc2f0964d044a575c270818919862f34528976d19ea5f3cb0444e18a260cd4ac085e1044a2ec46228645066214eca798569090e14fc0e781f7036e159c064811f0f0e4d9c3b783a109fa1382622cbb106624dba270c4e1161a277451b976b14612c36b9f87c889c331145868c3f042a138419e977d8e361b3ab87d413297e192433985e117362d6457d82f12c9a2d2c4f98b7503ba0f5c39c877916f64d74bdd853f29e55c2e9b884c314555be6b7997912e820e741cc801b004600b416f96f901ad5bce2a9845f0a714dbe2b4974503ee4f1c0a181af0196007420c846d09252ec6bcc974089c32ec49b78a1689a3134427056bb83125d12a5fd4bf2b0737cc0c4977ca97f504ca5a958316f552d60c497bb0eea53cc29d97410aa60cc4233970f2e89504e1c4960e9bb718c4134844e967f521c21b4791a6e20b841444775803600b4be8459786460e1cbeb4569836606d4234c051028510762ef86ed0b3e11142cb4225883a504c5b48323296a0624ba0802308d208942b44469864652d40c4974100460894a5a978f2f2d115ea8594a70369107620e845728262e0a22bd4b503120c8cbec94b50ad2115c28996ba88af52d40c483232cda15a4651834b1be65e8408f83a1083a354c6308b3105e21dd427e441da96a062423494131bb62beca5a8457167e2e6c0c4841d16b637cc2638b5916ea0bc428a87912f81376ea5a818906465d040118225296a15a46ed85230a2a29122b4c3230312328c9a6839d2cda5dcc2b496f329d607da2b4c539297e15a4b854ddb864652d40c497a11bb55e5e29596bb831259b419197a1073a0b7c9ab97410062008c65197972f82154c33b86792aa2170c03e843704e6559c2294ddb831237cc1918ca30696047cbe084fd0a7e1dbc3c385650ace5aec0ee8ddaad7731dc2638c38883b062420e96bb083a115c0c48557019e035406584bb26ce573429d83db0c7a4e02becd74100460892a74c4c729d15dce0c483db2b9a032c2b485570ebd52d69ad9653296953361d9967f299a0a22a5ad413296a2deab41c5812d0552d66918323271e52d2a66c0d505c25692a5ad4cd1a6e330c2908c9118be131ca5a87892ee5533619194cd1a715e6e07e81f6af1f0c8ca66c3892999105611785a0844b0c8c2f2978f030a5f0cbc8979b0b3a167c20a8224afaf328c1a357d583ba159abe1c13b04720d2abc3c3892701504e19a941326b65f0c0c4841d2faa5d04bc3801b005a050abeac1890c8a0cc429d84bb2fa7119c00e97d182865e8abcac38b29d9504e22b97950c9e5f0cbdd94f3282614fc09157bb83125eeabe1d5832f855f3e29f83a11455560e6618cf514a204b4ac19606af9b5e8cbd7c055036d37a60968de8aee75dcc2b657959a76062420e96bbaf2e11a4b5d95110c8a0cc429d84bb08ce00741fa97952f455aee0c484572f2e0ca4bd796baaf9709742e357c98c7e4e02a88c39d2a220e62be3c2f10c355e6600d802d2f315f1620d85a0af87333467e8a5b26e704b49b957bb8c8a5ebe27a974100365e62a09d58103125e5c325864728260cc4ae397452f2b552c2d0564d877a1c1a44bc0312f2911a62f28417112d115e22b8b9d2f5e4d6cb29845708d25eec5b485212f8214fc5ad964d17355f060c487b10a715efe2029378af77115c5cf56f3ab9a53ae065855688d32e0c22bd7af0312115c6f98d7b2f5e115c23494eaac9b131c99a4469831237cc6748521031237cc234959ca9d75ebc0c484571aae37ce1d996f288af593463c935b2f5e0624b29964d2f76339c6bb8ca7098e5c8c68c851508ae1e4629f856529d637cc3c8445788ae14e2bdec3c726cd5eeeb268d54af6f12ec233564daf5e06249ad96532f765edc29089570a4231dc61c84c72b3a198c08f87bf2c9a06cabdbc2052f6d) (q (ReplayFast.packedGroup 6 0x1b4bbd427b84f635ec13d82252d4a18fc1dd8d3a84f75c54b948b9d18f252fc13d573f87325d04bad839cae535da414e5715853a144c11284dd2e2a56ee112857f06460894add951106960624b9480d50ab215dab94c3c7298e59fab8ac225053a5bcc6738d190a3229dab83cb25165614644f05661976a28740a98c54972b173c2e98b94ac5b062429d55bb83525442ab1c28905c20b543175295842209ba67ed62d19f21c1e2bb857f0aa25352355c4db09de5542243c4e908a50a7614e84872f4208943ba83312529121e14e8487044a07ac38f4487844a0a740f587070d5633f4ab186450c7219cc2f584872cc1558e3ba8d3a99fb1c1c355829d1be60624b304bb1844a07ac1d983e51be606140c4839705aa0a2400d8023006213dc5d885eb2ac619cc0dc86332b752ec643f97068d570a7419195770bd65d543558d3a8eeb0624baa87748e3f0e14a7646ab844a07acb94429d853a0c8c38386ab0e3e5982355c707053a0c8cb3086390d551c7e31c94752f751aae5d88645044a5cfc32e86aa853b1c7c14e8cfd2e2a34ea67eccfd1a755c56bcb979899fb06246519795068d1c7e14e87070e3e598438f860f0c9a33f438f8cc2987357543958c39077e52ca61cd5d50bea1cac2a8862f077e5c5214ecc39053a5e86b30870698730a74383871f18715c3e32c85c2853b1c1cb87829cab6f4d7c1a3429d9986317c69b8b2d05e2198c3db87b92b6e0a72b87c70703125e8433187b70ede5c3abd0c71f19d14a560f591ab831215a2383c7072f4246aa243c189090e14ea8d5c6452f8235ea355c32906460cc431c8645044a06540c494f30a76023c230815d2f7a0344bbb838d0ad200d405485710ae6417caaf92ad22c246ac94a945f0d5651eabe0c2252e7e34e2bddc32306621914112818929e614ec2a697d2af73005c0a19774af43089431f96a4ae7f153ca79564d968a08545d04707ae7e1c1cb268d7aaf3306243bac7752e815e561bd9510ac9b08949a785eb2c9a07acbca564dac9a5e621bec65306fa4e02bcccca32e8254443ba837d068d1c1eb9f87071af556de3b795b6af2f178411281892f2e008cba05797831254ec1cc839d26c61534aa2578f870e0f8abb9c53f2d095d3632896a487770624ba6839907765daa383c7072eaa34eabb6c0cb0ab15d560c4839907625daa383d7550e0e0eec69d976baf2208940c4974126c6008c06b845f0a9a1d7abaacd3b2e9b0624a885749877e17f433e56f38a52575aaddc3b32b765bcab9fc71f0f621c7c69c86690a520892b9ed4df0cf55c1e67c96850aa25c1ab94c3b3070a0f8ab91c1cf0af55bceb4e867cadc70efcb71839699f3139426980d68f63193c69c471f844a5e440c4854f07325d043af83bf00461ec49b196f301ad115e28f8cf8844b089438f84571acd533628d94ccae1f328cadb834aa99b149c5204e2b82a638aa38fc4571a76533438f5707862e035ab7cc3a12af1598e2c396628e3f1c7c22b8d56ada306241cc56998a3e2982b3ec37f2ebd5986baa8b7aab530ef432b967caae707740a9911aa97f062469c535f843e08b40194c778cb209542c384330b8d311665181a906911c7e38f84572ae659842908c39ab522d0a38fc4571a761934b30871f2f2255cc22b8189297e0e641ce8ca32e8251d49af80232a8a311422f863d0ebe30e49a185cf0ba631dc6b9566188ae33a238fc4570e3e34eaac1c3c705ce0b8c2e2471faae6115c0c48ca319d21484ac18b430e3e56a6b9e8b9eab07062422b9510aae7115c1818d7aa99b115c3228c44a97f0c8c0c4966d073a328cbb9934c92af178424c471f86f64d3222bc457044a351422b82250e3e37cc0c48d268e3f115c1128b39299a089422b8cd50a4252fc6348d2703122e2cbdc82f11ac61c7c4ab54bf844a349c29094ef0646062465194bf1a0d55a69ab8272a99b115c18182251ac952fe1a5811f2a3d516635984c89aa717d4aea862b28de18a267ecd370cc651d43db8c910ede569a63bc3230c9a4dbc1ce8641297d30e62908b7186460d2c08f8b31aae61992529c1ad0925293e09d822d06951c26160956889c303b430a82c72729115e22b8df30312348c22b8df303121384527870914a614846f981892ea9294e6f9818916f5293e22b8df303120c0c69c44e189c2115a384c3b3064659fca668203193513866f981891985115e2708ccd0e12115c5988cfd042a145cb8d445788ae13845c1470986063552270ca4f0e12115c529852109c25d5422b8709149e294c5bd84e18a42062461c895729f25664270811f0e7a19140d981b70a76073c054846116e20f4261cc1890a422bec5ba86632b321edc39e876f2a3e13ec08f840b03662d6c0e7871f28b20f5a529c3031a72293c3848457060606245ce8b411a3209ec10a85150e3e0cdc6538721081656a213dcb412e460854a2e827b066d293e62f8709149e148422b8a530e3e30e42059632961f0c6c276862e94a72d64587821518ee174cb304a4f860631e2384c45706061c24673471fa8ea18e4270470996d21a0c102971a8d07085459044e183125be213dc3a10e3e0e6c384827b0535115e22b8d2308ae1934181868328ea13845278d388d07115c34183031a72330c527c5212c66102c648468389c2115c19183030a565b44ac18d532cfe34e42908c5f0cc6) (ReplayFast.packedGroup 6 0x5440d81430a56054c0969094b04f01ac0348e20a2e319d472251698b5a4652806c9bd040f18f4063802500420054011864f201a546433389730286207c80881f10a6a4d3c8b48483040d45a62b5806d00ce113c23f9784a27701b4035806922e244ec2d79168b04b034c0688606b04701ac033831904ed607e0e7981eb0431fdcc0fc52126a53ec60b281631f6160761179136881300ec3428408b037039c0758178b03301a4720581780761ed403a87770d3e1dec28784ab0a915506aa08074b02b178c189862ab02702c415e581180da01ac03486592fc6190c1bb56178cb2585ac05c06d00d61712c04c405098a113abe0c94912f724f428a897aaa6b0b1ca9a415782c6055ab79c53f2f815a0e2f396a8ac77037cb1d42238bce088a377c0db0ddd1a2e041868a91831944b4147318b5e1cc4afd4157837a055a188c3110602035a1e9c8c107a537ce1d983e5062237cab1ec64f0cf60b9c5154b0384561722460c4e917b658f458196f317ba174c2e88bd317ae160432a85c304a62302b1ecbdb178e131450085ed2de62f7428f980917ae1744b1e96feb0131804460554d8c3255345da48c1918222fc98e4bb58a3e197a581cb030c9e1e6c2b7866896072c0cc05867a9607602c340865517ae18cc5ed84c517ba2f1c500851f0cbe1ef434c861f3012230445f84eb2ffa2ed41788b02b013154425b84b10cf618f4c04580d8caa180433e580584a6170ac01d49d0d015fd62ef96879aa61caa5e6c59d2d8e571a3d5d6870f550f4e1e9980b0af50f4e46088bf07a6602c33d867f05ce57ac5e68a00abd703f49e84bcdb01615dc5e085132fea2ed41e9867b0cfe0b9c1d081cf118222fc5e694d52bd62a7a5e6d80b2fea0f4c33f867b05ce0f0c06584bd03de1d7c5e657f587a6602cc01867eabb307b4bfe43d3abb22f6c1e9864f17ba2f04bfa86630f6e1dbcc02980b0d01601646088bf0bf617f4a6a8a9f09fa049c50055d98c9e2f74c028bb50caa2f5c31981cf0ba219843e0873d2c8e2c0e58186730bce17a45e98bb9301a5762c07d4d70cc10f4e1d0864f17ba60145da865517ae18cc0e7867307a62f6cb2997f517a6535cba343d38ba219842e887b70f821e4c39e83d31606179c2f48bd317721644c06c40b17810f4e17883d2b00b600cc02980b8a9e2f32c02c1ed0caa18f446088bf0d02536cc029603301314d45e65807824a5672c02c63f072e2eb2a6dc5fb29b5600e1d98bacb0030f84bffc2db2ab95ff61dc80d6aff70ee433e82db27ad5fe60f683e4afef153c2bd53f3a7e618a2bfacbc10a2e2f1ab7ec32d06561964b09858118ee571cb7e95e69fdf43ac7f7816522c15fce06480cb0c115fc6045808f0a754d2e0458089018a4d2abf7c3070bf218babf6c0ef01655fae0f594ecaafb036cabe57e98dae1a82bf3c5bb0c8d5f960f581b8afc719642e357e184b20e3413a57df837206d4086954aafa701640a156d5865a4e3293bc033030a5e02926c1b9036a04e4926525786c6191a849cf651f4a424c7b3524d811600ca8fcc08b011a0e728fac5df0b3d417eb6a8286a0b3495c93b829520bd415604797d2a097412c9269059052e47e2825d04b05260a6482a504ba0960a548fa57dda5f614e25d8c18717615f6e2ab8538afb30b54143545f8086517abebc32306915f4e1fa8032af9f5f3c85c8f6d02d242520abc10502ad5f4618982bcaf9f5f3c7c4816f22415f3e0b181651f595f0625392deaf7b0b7c14757bb82be0dcabd0c2e70c195e5e27a8187040e5edc29d42078a6a14dc2338187040d5e5631f96132eed5e460c297449ff73fec878577b8cb2579c3235769807201ca1f9c3f32e295d6e1b99755822e191aba8c0c90789480e93b92030526495a2c2c59f0c86160c2c2834b2e7f04e40195715864a0c9c01955e78656579a9a3c055268d579e19680329433061c29d420d841a0a3a50bca17143154460568494a2d719141b74ffba2d605947fd410f821e044432354bf865a0dba9a5c1f7036133f605081b4988b535406b80a12bcd2ec627a853687630ec406b4a3d988a0d1a50cd34b1899285e50b8517142e149450c47a3aa22145c2928a3c8eeb53cc3af84e589e6119a1ddc015004a019c036841f08a109ee14e851304f608940f585790afe134c27284e30eea0eec112887f03d60ecc5d883e50c7e190c16b867d05b6181c3d185c68eeb08940f585790afe134c43f83232eaa15641d983e52cfe0b5467e43bb8ab206243ba81b50c7250fa13dc29d0a2609eca5f83bb1a75565e25f8452948b2914acb54bf865252faaddc51f146d285e61f851f142d5446516851f195d52fe0c4839d2e820a14bb5536799d629ec28c8d1ca697315c28c8a2087770ca4bc8822508f20ef4af982e119f909ee14e8513044a09ec2f084e328ea15fc2bb86392f2e0eeca8881ab22271254889845d26950eee11294750c725e5c0f4863309c61784ba4855126ce5cfc0d5849484f709ec14e83bb168656ec13d94bf053956ee13d829d0776089428984dd2b750eee1dd9714ae53009cbdc5715a97e2c6eba88b1b0a3e2772a5fca45297d565e65b851f146952fea5f8b61149e32e2522c5170a4a2912a5fc51f13ce28dc527c2152b2d0eee28983232f22089452784dd0aee15fc2a881e92e7e06a41a4834b04d6087c22a84530822))))) (q (q (q (ReplayFast.packedGroup 6 0x52523edd7cf2636073cb1087be8e631cec0e9834f0cda01144bb80690fca14740a991612bae226c398838c8e77074c33680450a56048c29f867f07421ffc4a488850fa221bc0228977018e59ec0fb88730f96077439d87da92931ffc0a98045024614fc33f83a112ee0d5c393871b0ede581c3e8892906720114091853f018e576cb0f967b03ee1f2a3ffc045024614fc33f834f0fa21ffcb3d87ea8fff25dc3ff80d1018e01b403481f70fde0f0c3e587dd2bba076485a850b20fd243e10888d180d6019c13a48bf874219fc29f850e8e634c6c3da87770e6259ec43748a987425eaa452d35b2f09224e29f85668e6314fc9ae41d38cda25dc06381d30a7e048c44981f70a561cc428e88a5295623a428e931b0f7e1e34bea88d0914b0e3445481dd23ad224e33688bf06fe58320e9c66d008a2294336889312ee074c0ee88a9295623420e9c1d3018e07dc449806d00ce008400a890f0a163ea40b281432169243e06381f700d2386239dc51d00da019c39b873b0ede1e3443e84fb301215b2452d67b2b9e2292449c7310cd9074e33681d30e631fa4a5587ea83a7048c33681d3118e52ac47441d3912625dc28e80450cc6074c398967b11491cc60918977018e0e3445481f70e61074e3db871b018e573c0fb972103a5224e43594ab10dd19b6336889312171974295489392c622843e8881f00d2224c0a98de91285224e3e8881f008a224c4de41d380d2074c48590bb02d2425a485c16502de448a449c8cf11260e0c3434893870201ac0348373065223ba336c04512ee01a403387d11126242c336881f0a3a3fba336c66d12b9242e034806712161fec2938fee921701a4033851b1fde207a449c7d11142258c4bb80c700d2019c40f851d2f9e07dc1c589bd0cc61edc3b7960712851f46010801502851f3e0c4864507311d6e9598509254101164bb80450eb6193c40f851d12c51d6e0228949008a25ec4ae43a38a3a206a103c63f0c7a0624a5e94f2808b0114103895d0c9e258a103c207008a0e8c4bb80c700d21d6c4de8657118e206c0fb838d2ae51dfe0368069253e142c8b0475b840e01141d1865312ee193c46780c700d207dc40f81dd02a6446c33391208747242c327890e808b081c02287ef10e619744878657071a1d6c3434045808a1ffc022877f12ee0e8c33187c10e7a1974103806b00ce07741eb82e9071a1a1c08f92952b351dfe32b8972847f14acbe74045847e18f429f804512ee07740ec87dd29e61faa022c23f0746081c02246af842209ca022c9770cc61f0439e83d107ae0b140e6863d0a7e1edc36f86af0f7e1e34033805d0ada1284076873f0d3e5c6cace804500ea4da46cd46afa9761dfa1d1c23f0a7e25dc31e805d0f9e1f4443586630f6e1efc3e086df0f1a1cf444085430a82221444983a310de53cc41281d90ada4fb407686b70d5a533c0be94b90d5e00fc29a88e108de132cb23809a91c3034c012846691271f6ca79886e8fb74ddc41247d18cae22823c2c785079d19de8b189751fe108fe32e8207047e19dc1c687d10d0e1fea3e8c23f0f9b047cace88808cef195c4b1423f840e031c0fb897701a601b4035806900ce08fc32c86571342243c2ab88a10fb6207c0ee9123239247947d793ed029a16b4211816501ca1024b92423f847e081c06381f70cba25dc069838d0cee243c2ab881f0e6307748ec467792ee081c33187bf0f1a031c0fb86770fca1fbcbb287dd2b3a047cb5d87ea8cef197433187b50eee0e3431f8021002a404409e8efd0cee4d74b6888a48deb12b40fd8730847f081c4bb865d01a6155411f8657071a3bf211fc90f2eb2207a103c7cd12e61f344bb8207047e146c4b1423f81a61f342ab823f12ee081c31e8963103e4c6c3df878d27121bd23e6c7cd040e224c4a4866301a615543e887b70e3638ba3e8c63f0c7a1f44b1688e08fa314c465088e08f9b238432a863300425cac1d986810f9a063c20ec0d301a2181c1d4d627044908fe4498977040e08fc20e83a88f9b18cc31e85350ce615ac49a477f8f9a53cc3e8441d8efe146c20e477f8cc61edc38d877f1c5f577419c48bb8ff61ccc41b477f8cae14fc3bf88b30a7e1dfc4a281530ffd1dfe32b863d29e623643f5815311490ea61d489628e67149cc0343a991de081c4bb851b12e614fc449863d29e62124ace8125103d08fe29f889312ee081c31e823f12e60ea440f851b0cc61efc3688733024a1bd2399c17503ae1bd647794f310910ea64b1823f92ee081c1d4823f083b149c3fd423f8cae22c432a89510a7e0f2c33195790f7a1ed41d0879d0e4a1a041ac85ed083a08fc0e684ab0a960eac399877e883b18ec036806922fa45742d885cf0ba2253420e89588753195c32a889312ee081c28d8543075222ec33195790f6e1ed438d872506b20f2c1678337075607ecb12872e875325dc2a182070a36224c1e5806900ce198c3da87bf0e4a1e341d483592af208fc6cb959d075600e439786a300ee01d40b780e70ad90ea628d86630f6a1ddc28887b70e360f2cc1380690b5e45c40348e2f066e0ea437a9666912722044bb88a1040e146c33187b50e4a4034449865706b221aa449c7770a36224c288500d8cae21ac0a987e49127195444985ad3031081e103889b0c9e2282103c207201a195c46397c192ba5f0449e80690042) (ReplayFast.packedGroup 6 0x202c1c583890706057412c8f851f8e16ac80281df0d163ea44a981f68d17009c00b816302863daa0efc08d1fb207fc164802702ba3e140458f9b01123d5c0478fff018a1b243f989531fee07dc40393e91f5240040ef8199094e1a2a405c653004e202c32980270b9a0e0c0ae8819118a3e140a9895a90170e0c405815d129e22e40a98f8492a700ac00b84e9207e107c2274653ac1e4e0406780cd0052194c3068259117b40142d58fc6901f267c013850d117a203c0ae8f8502a6254a9a7c5e3269d610e0c6853aaf27610c1419792b08700cc0c59780b083117c2a68534860317a4180831119f2117c24a583f857603cc05857d5844e0ada4f2c6490c9a2e84bea8cea938b27944fd812f138960f631c91f911c960ee3388630b073173c53758378c961934c1acb95171217445c647e98c9a22bc3f4812d10d560ce07380e51db960c60fd8336848b07ec122582f83125b32b55d6ab04490cbe188832eb05b03b417a49e98a4a27a2c15c30f27ed60a60f58578a3d708548f5582785a20b0c774481d903a363aa0ad41500ed608625095f8b03f121420f40ef88a2114c07791178916445ac0cc4391e396006325864919c15ffe2e88a66aec3332c2938a3294b314842928a5895332b240968a98ad0f047c32697751069338666c8ceb0b9a33829a2c5fd0c552de63258b790ba2174c6694b798c96290666b85cf19bd28fe33884ed2ec12076324864d103a2de465d812d14912076b4385250c96207452085d3148d2076b4385250a42144c3248a3f103a1fec9a256878c9619c46598927124a174c2e78cb9196a5a1c65e53458ce213a4a00934529f55fb62928a40afd313b431857d5825a29eabe0c5f90c5503be07a80ef08a55edebf88554af6b14242838f26af5719641bb575ba45245941a89290ae170e14baf537187665c2cbad9370872b0e5498c969caeb76004bb85759877a0ca42d1852d98ca0dda200c4010a5a11b2b95c10f00655c961b9975b02bd5c861db94c4ae0f0ecc1f056c585060e7211ac5e7046a1722b48c22b2cff179c2cf566f81ee07c2b28c4c32ffd58961c68270ac43192c339848f0bce55bab0fc05f00c201947c255eb873a0d0419881428097012cbf655db80a6542a299c53307392c0e2f38b02aae7130c8ba550f8bca1692a5ec48100a2542aa5cc10d022214daa3fc37b28fd4a3e04682e12bd5487e94785ad243d344e6898a710a3233828b5c63d22d5525616185ad0015515e0fc8288a83712b43c5440f807a0fbc23a840f28112c5e14b8475162d502606d8074a60f180c30384c30cfd48e6170828ea46f0dfc12a8270a45b5ff433f50a98aee03f42bc509da13a48dc97285af260d427684e922d0b5248e284ec5ad0b564b9a80ed4092039405e84e9016a047408c85481992171502685a81992149427684e81992159262e4c58867042a227aa01c83d10ba0a5c80c517585ce18228b0d17502e605a48b052b388fa4aca9f5c16921314ec62d6919ea6d30b3c39f52fd87e2129421452b38962538a83ec7150df13d8683e81691ec14636164918c866700c4017833307f11ba60de86e902a94a8616082faa53f488c1a8928ea35b2b644e781dd15513196089815e95c301340a14ab181ee07da530c4b907f610da005d1ad0852002c00887ba93af275c6328a2303ae2ac24ebc9d715c2075453049d783ba07644eb5295966614ec29b85a107ea5eda8f2c4af094615928ecc5df29fd464e030806306b146363449650a2e3178c15b51638a9e14da891c12d11e944861d8967f28120f8285dc0e5238e01d284bc12d2d89403602d942304753fc629f981e9f5f016c11d4f89871208bcbe483469dfb5fbc1e14e2f8b8a37a622082769667190429b853b08065eda567d6910ad925ee25d8464929325244ef852113b925d65928b330a4627824a4c5270a4a2c7a47ccb1b2e0d22ee07e862e910b111c1394873959e2afa437d5eb07c91ffe2de84508fdf59dc1c59311262609c23edc37927051f661bc947e8fa30c4c1f247cd8902543a3bfc4a7094212bc97e475b8b5e16ac951473b858659ba05ec281044902ee04580fd2761004e06080bd0176004a398c05f2805065e01c8107032e038c0bf97e900e519b607c80672835107625283f1084d0e8e0dd817e83a7157c0e093ea8263072ca2b4045808a25dc09887fb03a62574293806900ce1cc42958fee808b034c33683a3008a04c40e9897712ba1fec293873b0cfe155433e888100da01ac45d88d903120e6431c86430b8e107239dc95d110201ac03383d90d5f1abcb8d473192ee04c43fd81d312ba149c3e643a38262074c336838d295623620e9c13111021fec336804512ee048c29f867f0fa22494096960f03a637bc29f81dd11f259ec46c41318cda1cecaeb813083a7031c8c6413192ee0e8c0e9873b0cda011403680670262054c40d86630f7e1e3439887eb08a65ed4b3d473192ee074c0a9881b07461cc439d834f01a6031c03681f7071a1fbc8eb877f0eb607642aa959d0fba1fac08f87ca8747146c1d141318cda074c1a780690e7645841c6806b2286019c7c4806d22fa01144bb9195026219fc8c983a107b2150c8ab95790fb21a3a098c06d00ce1cec22984c503a60d3c0349161071a0f2c7c4873112ee008400a853f02865f0484a95790fb61fdcc108131025e)) (q (ReplayFast.packedGroup 6 0xf1c2c086550b8217d42e3818127d20f0c02083a1011e022c22d960f04ba14e459686538112023432986691e9e0a4c7aa4669852a0a5c7da445b8112023444f89b710ce0bc47ea8f55052e517222cc9a301270334067860d0052096404988bc885b033c06696e90c12177c21640938b5a024a216c5810ca2171c9ee85c886eb09942e3418181120234aca400d801a037c0c089ac86d30ecc47241df8c7e59ca0c0c181019e03340ef838928264e0499e863f0ca2112c306862f04d20d1a0efc1810c1e033c066802906d2583c9c0933d0cde194422582590c1a4fcc3ae862f2b02178c558826903bd0da6013836915c25dd21b4c08d04da022413582b5071609940c080c50c1e07bc0efc835002e009c09e815d03be20ac41e882710461f7c41c821504fb054c84041df8112022c80c9017203a16b437885db0e6a1bea0cdc017004e04f40ae8089011622b448b88310fea21ec0a9960a8303023c0448027011a022c0c0864f2bae583c335826d04d60e24b52844b08920ad45588ae1092606c441a81c70336071449088f3123220c43fa887b0c2e075ca9441c78112022c0d8808f218643cc2c79403203d0716044901b0337023c0448493011a071a0c0c19b0ca206020cdd3810cd219ac06780cd0112009c046808b04da09ac1c48265056a066c30496a5089611245588ae1036220d44d1808f0112124c046909d038a406c0e3d0c521ae408458b90f481bf143406f4181830226620e2c91b0b9a24820c0c9bb0b9a264a06fc9c101be004e046808b03890036046808b001a004c0c081c5877a5aca0c0c00d01bf1434476401381be0036006801303bd024e06680cf0c1a033401482591fa616a44cc4013802616b44cc4013804e03340148259002605747bc4013819a00a412c808f1f920fc4252808b1f2604240e181830dba1d5c22d400d819a02340458013001a024c31f86592cbd024e0068013019a02340458093033607142e08643030107160098093019e0334304419b819e0334b0a4093801a004c066808d0116024c321965f01bf14344e040938336037c049800d0026077c06680170052171c0e283652b060f24ac980412cee262c11d89610a163ef20e2c08d0b8e003400980cd011606020cdc013001a0334047808d011614ec31e86410c8a171c0c0c2552cbd024e0068013019e023c045809301be155c29d863d0c8217044a9957281bf004c345409381260034013815d011e022c32c835f06d25f8c320853d270225c2049c5a703be023c7c58f8709560fc404984590e121d42049c08f1f0e02247a4802b002e11bc23a841f1f05003600981df00ca023c044807f011a022c3d787ed2aea206440781c501be3dcc7a48f7b1f163e1c25583f108b60b2c3aa87530eae1c0c36d86bf038e0604049800d04f9037e3f695b32aea20642d38089004e023404580df1eba3e7c7ee82cb085a1d1437f86d706ea51ec7de819503364d247b7442d811e4bf480440df8392169c047808d0956142c4058fdb059610b4047808d1fb602247ac84ab00ca01fc3a293bf0dfe4f041ba80df1f76099c7f1480b8b4e202a40cc5a7011e3fe44078f8110163ff2407d74d019e155a405c50b28191fb632883830fd91ebe00989c08d635dfc472401380261ac43d789ac8fdb09542e3864306dd1f8e046808b0736563a3d7ca2b2c1e0234045839b070614fc3f688a72e9a237446d960911ad1c269df84288d6326b4b0783890716031401388772e9a0e0c0fb888d02ba220c3f3886d03ba054c7ba4013802607f6b0789ac8083023404595068027077c4d680130766563a009c6b10c9219542d380cd0112009c046808b0e12004c1c183c30082097413082b502ba07f433c96e50c82190c9b741fd801a022c3f181fd1f223ef43d78f768fc702340458f951ef63f743d7c7af2822071a384d5d700820984364c0890d923d547a680ed278e3d6a364c0df01c203747f293c71f45010632a870880271ac41f884a500ca0224013808d01161b247ca8f530fc6004c33c85c51fbe09747d98261008205747ea8f7b058e4eaa009c08d0d621b240458f950fc602247a983f1094a19542d38065004e3f74384825d1f6601040ae8f7b0212142c00993aa8fc7169c1a7835d06be17147bd8679021252947ee46c98d620fc425295d70a2619542d386c90e13171c32180cd011a022c1c1839d07851b2603280cd0112009c046808b06ba09741e1826102ba0ad43648f971eaa3ed47be8041052e04249d587e3109a054c00946c981121b2414a82931e9d1b26013815d018a1f8c428884d10ba1c2414e81d1029e07bc7ba46b1abae144c06680c5011e02240468f591fb61b24405835d04ba3eecb3b8261008207f414b83c3056a3f8c3f1885110ba1ac40ea829d03de3eaa405c08d011e3f6c0458f9d0b4e01fc7e485c5059207fc33c946920111b2604780891eb20384822900707b64f1a329cf531f660a647ea41df83be194c4d6468b819e1562329c651270219440468fd9011259dc1c483830d16098412e86531fc20ad47dc82930fc51a2e2d3808b011a3f64066801700523f1c2e381ff0de2190c37986ff0d163ee411d8291073a09f4b0e468b811a3f64044962f1ead194e013838302ba3e140468fd90112098412e8fe1056a3ee414988591099077e06680c5004e00a440789ad0ca6) (q (ReplayFast.packedGroup 6 0x3601580890116003400f81b0801b00ac006807f104e20d40fe887710e20034bbf83b3114507f600f87e703aa37ba0e3d03b2045005e28994fa801b005c00689390a4a205200bc00d00560cd400b80270286022404581b1106a5672015c02b12d507162f391068337005c014819a805703140478027002e022c01581ef027e14ec32291f9038a563c1a440cd819a0f2435841c5818a00ac0f781c507b61f8a0e2c0c5005607c4045808f0a72009c41a9433206a005c09f800d104243ac28f8525124d00ae013807f2f71007e00f80890056009c00b8029027e49340a1419b861e08ea006c00d1359037e2f08794819f033c047808b2fb5003600680cf005610dcb3b80df08b2037c22d80c503ee005c01381430112022c0d888350112022c0d88deb1b7a37bc0cc882c81bf19440668089011a022c06f819b10c6024cbbf839d078e190cb0785c304c2097415a419b81be010422d80c50112009c00b808b03ee050c0d888350336010406780cd011e0234045977f073a18241d086790c8a14f444488fd12ca2c34401419b8bea10b443440df8082003422d80c5011e022401380170052022c148819b0b66510421f843b03ee050c24981b1106a07f4376823b038e071448d88f30fea20c443d821501bd07f6044808b0082005c013814303620a44066801f018a023c015808d063e024c1ce97810c8a0f1c33c853d111223f441d880312da0bc40fe419b8522116c00680cd003e0314015801701160c0c0fa80932f02066c1e3843f2bad194e14b82952181066e0208651019a007c04780890056009c00b808d0116024c1ce97810c860f1c2e1960f2bae230412e843b027a20d4249819b038a071a22dc00d019e00ac4d6974d086d10b6187842c801b003402088ed08b30e24478407f80822392006c00d00fe26b2216c089011a427a177d1d102d2456203fc459085a14343299729004e057406680c5002e022c09e81ef00fe0f1c32782ef0fbe5a94403883503b2426a177c06f05de116a03fc017004e04f40ae883500fd0bbe0b2816f221d01fe047808900fe022c1779013214e428c852909b01b600dc16581bf094a1cc2329c0270a1a0574216845900de5ca43f98877018a009c00b808b027a07bc417812508b73d8484d442dae52116406281ef08591166066808d01164c4433586b10c7e193cb2f442d906a005c013813d085a575c22c884b0112009c045902302da05ccac590b30706057222cd5d7104110b600b8027027a023c044808b08b2116ca1b842d0fce14a43fe87f92d6a201a216c089004e022c216815f11063d94ac5838302a621b2216c42d0112009c04586530a52057c47d88f711fe3d94ac5850b2c120e0c4554653819a022401481d5202a42cc06d8037070652b42d385ad04b242b222cc017004e04f4413882d0a1a1f7c013808d0116057441582ef06721c64392845907420e7c32297f11075116604784590ca6038c0b483532122423c16484a5233d194e0478089216a4054abe90b688b30d541ab85ad2c6910b60139311071605747b242ef811a4064857908502d21f7a0fec1d5024a42c206fc1d5024a42aa006c0df0019024e046808b28e1003600681fd01261604b4888e5085a0334062831f05de5ea412d8668885b160406780cd011a022cbbf83b32cbe18fc18c978885df0334062831f0e5610b2049c00d0c960314066845903fa024caef831e812700340fe82ef011a022c35888e506d2024c1ce4459801a179c0fe82ef019e0334044808d0116441cb48830f0c8618ec303839d078619f422c42ef811a022c177969104da190c31d839d0d910bbe134826d019a0314177831f0bbe167c32086430c76194c364d38111d9194e066808d01160e7c1e3960f2fe234e2177c08d01161ac41b488e5073a5f244e041fd801a0334046808b0d6207f447282ef0ca60eccb2f863f0cd626b2329c8e5030201041d080cd011a022c1e386532bae583c1358449073a1a2e32185a08ca70334014825901120234465889f10ce267cb12821104d60cdc38c872506aa16b42ead04320b9116e81b901c85df003435881fd11ca194c02080cd005209641d0818104e6084422d88cb113e219c4cf83370dba1c6417787252af61b6a22dc00d03021ac40fe88e508b60ecc32980cd00520964047807f004e023404595d702ba1b2436d885f0dfe17547f08fe31faa3e5c7e08f7d094a0b240ff81c30f751756b0f800d0b1a023c03f808d01160bac14a82f10d163e547ed8f7b0baa070c252975c8dff023c044807f011a022c7a98f591eae3d2c7aa8f511e9207fc25281c32c091b6e04486dd0db63d5c2d68f508dbb3f842d68fc08db7587c06780cd011e01fc046808b0d1616a42d68fbf1f923e4c7bc8fd3052a0b0425281c30c0e183c9ca468b811a3f6414a88628ca7033401481fd04b21ac41d0800d01120234020845b076622ac43b8903030209cc4288211066e1c6439283550b5a3f647ab82951fc1116e0fe86b1019a023404583c72cbe024e049863f0cd6267a0fec6b1001a07f4334818111ca116c329842d885a35ea329c8e507662434428960f04ba194a334c0cd011a022cb0881df0caa597a22dc581019e0234045825f04ca5ea41ce863f2f925e241d9890c83fb00342c086b1019a0f2c1e386550b8e116c13281fc88b7003435880cd0796) (ReplayFast.packedGroup 6 0x2da40e784c50a262ed43db87b50f7e1dbc3bb86d11f2a2d647cb8b4b02a6411c0bc842100de59e427d4f978cae19fc1d095ec9f2b073cae781eb16962a540a9812702e93e467c88b4b2b9e195c5ac867f0cf60e841738b7513e6225444c931b0f821cf41e881cf263a15ea7c8cb750f56144c4f986630f6a1ddc0a985110f563e542f689f302a63ddc5cd85130cc61ed439287bd0d3210847c88619074219d42e988f106a62e2c11e96109f2b3ddc5cd87ab0a261a04ae98b932dfe1ed439289f3296a2dd23d5cf770aee13143d58b5913e62dd47c88f9387662d3a7c8cb9b14561a045178b9d0bda23c4aa647ab8aee13147bb87ab0aee42a444a8899287a3e443cd8b9c9f23226444a90a90aee50f4ae98f771f2223c49f04f91a99615e23d5cb9b14561a045178b9d0bda23c43d54f8b96062e2a7bbcf6f09d23ddc5ce8b9f2baa3e2c5c985df0bc215dc5c58b5b16d2144cba54f8b9ede2dd44f98b691eee2e74274889511324fbcbd895e1152a3e1e093968b00553dde2948f769f074fb45ac4f77abae2e7a7b7cf6f173d3dce20581272b893dbe2a78b7a9ed7179c185933e9ecb3d2c98983969ec3496c831829524f50bbe1778fe69ebb020402f80db25851f0e25685af0f853d6e32b97ba9eb313a42954f57896e5d7ca7680fd11813d5665e852514952c5e170860a8f772c5c3dd902a9ea70dec0a04f4f81f607da4cfc153133d3d368df913902d23f0a7a5c2e304b13d260ff918c924f0edc4934ea796c619fa6f5c3b316c659ea3d5c7ab0c31375e10a951c8d2301943484d0186120f92664d1f123fa0d4489745598ab2332468081b50cf20b9cbb6818907920dfc6e7c31707d115660da8d01037219e417384c32c3615641f486230c11156600a810d0cf20b9c261855903120f241bc81429a030b9c33c81b509860f140c48558999355fc9a14cb182d2590a311c6230ce5065e0b78196987f19542a885ff0cf52f3620b950e96c70f8c1f096510cf90fce03683f2962f02443dd912b05324522586c01b005a04fa57cc2e307852a3e06481ee950304ec09c966294b30d14aa546698cd22964093812f13e12966519812516cd28be32a867e93b350bc33f4465896211924e7c1d32792217a425c2cf1095270e0da805103652706a54841c937704340c749b780a25cda4d1c0f101630144058499f824a05d4bbe8338933306243e5956503691d4e31993208d231d4c25686909327539c2d0498b898e1862119c13b046525d62f182292e2d25c609d88aa86e30ebcb66811306fe0dc24b5c307268925965e696c729ce571cbce495b8bc60c4c318468b8d164e3a4a9c5812f89253e3ec80570fb5252e1868272929319940ba86d10f7d24be113947e924f0c843ec837927b20f82119c233115524864908127025a2a5a490cac7024a2daa48dc91b157a04945b1491b824e04b454748ff99a223fc292852719612466047806b05ca5cc248bca592ec1243604784bb01ad22f645e905b209a0a4c82b48ff99a223fc680490389ba126247fccd10a4632ea47ed15f21d205947f646c78d8e297c51c8515149123ee19496d491ef3fbc47b908902e23dfa47bc16d02ce3d9a363c6c72e0228ba363c5210d8d23ce18983e091e32e4c2e88b9a900f0b2440347e7a2c21f9a476c5172b4d23762f4822491b703d405748d7a0be5f5c0869766919717a4a8848c58c8618ec1b748c185ce035a43dc0e910f522f645e924f052e47ea45ec299052a47da45cc2db0c4a0c7a456c4812a160074b534485890a55ba455c3230695229e34f872d075505560aa93a727f1228e28d8521187d227e01d80750d3e4f34a9c4889a8fa2062441c245007620aa43dc2c7278121de161849f0b5a203c3b393bf27965192431c49f28511ad607f88628013002435a4871a9420014120474986a209022dfc5a714c116de2db85bf0c8d056e0ad8749083916d62da97e690db128c16993c090cf0cb408b925690c70b6c9e8485f81c605cc03948598df64eb43a6869f0852001c03b46db85a21b6a428d56d051d213625087309097039c398483d8b7a20ee2608436907303eca3b483585ca13043034831a6aa503a417c6152da520b608a975490574e9403a4827810a0b2c9e04823a74a091a410c3f92a79206607380748f331e64214480f81da185c266480b85c212f4b0184670062589c14447998f32175a200c4bb0801201e04296308db716ac36d8009800200246e7480381ae536ca4184b50c591ff618d863101f209e23fcc3472706015c09f47f58a4a149c66447f38bc60c3cbea47ed840209e23f3d1d71f4a05b488d47df82da05c40b9907e8f771eec14b829320591eee813829522591ebe4a489748f2b116c51d475d8eba1e54541812d15011e56092812715f11d764ee89c3025e27623abd1d31fd11d5680d90f488eb1d5487f847520411d5623b8471203d05660b481588ea70fb4a9b47518aa2520a384cf471e5216bc758470380b6107a37fc0550c961bfa0a2c05902891bfe1fa981e8dbb192c00d94228db70b4435a419b83360aea364ce331e4a3804bda881c884f109c2d585ad1e55109e75985a91d4d003e00784268cd3273c561812d1525116eb5c8dd71535046608c818c88b3095413b442d885a145c290894a885b249c28d892e83fb131c2b6402b8a2e13f200fc12709f9)))) (q (q (ReplayFast.packedGroup 6 0x345a7ffc3f5082e119a7fec4a30c2a13327fcc0fb07ba0c7a7fbc67f0af23e2c2bb4d1da62e356468e851519d53fc603a8b83007236f27f7c5172b753fb625e84669943062c08ec4f502391a3665094af0d191b9604686e48f8b020c3e24391807657e208cc39102313f9607291c7294535d61d983969adb019c026972a979336f486c829521bd2f0e2a795d2940724844e9812f13e927f6ac38d1c93f727ec5e18a030a2e27f25e1c5190a4a2f224fdc9fb1776147c5e1482f894620ba329c6531b79356e9858613250d2d166ba8d7d0b9a35b259eccef0a46356a59dcb3d168a173459d4fe38cfa594433f40738072038c0b7807296c7573c1db837916c53f862718fdf8c6212540798490846f179c11b82232b8d3f761bd93828f2f102c3cb95aa9fb718fc32185c289231254b2e84909fb3195c2a7867e9ed30f04c0645678e36159a3c3c4c70c3d159e3c3873703ba1f2445485669ebf08ac18797a72a1a2da415e4a999ed205b4845479582d63d7a2ced49f056908de11b859c8b4b116c3ca8acb024a2dba11bd4e7046e16924f5c21d045200ca48dc91b145a04bc4f549f793ee2a64093812516d927de51c89d5025e27da7ead0bd1f6244927e0caf31aae5ab46744fbf803e2a8c0978bfa9f7309941bb4c618aca318456d81d514b53ed6af1853490a318fc31c864510a13ea608a815c9f3b190c31f86452ada5a8c91c85c29f1703f4a1e4371865a0dc2345c22f0d1506ee161953e832f06ec0cb49cf807a273a3a4c2cf0e9105660de815886d30da43584f8381ca01e25acc02d16b109ee2c6827a853b163414e4b4b96961caa6a9c5e92dd5328624f946a973b17a4abb48358b7a20d245cc0ff11712e6e33c957297270dfcb904b7996f260025c5c31322e12e0e01b94088f9b12c43e6456b8ad660925bac5e32fa1268e0d789a296d303d488b44e1894613825adc06127552d6600c9796947b0c8c51e4b4ba24e354a57dc0e529592be600c93b6959f179cba14a9586565d8a3f6c7ed04ed27ce078965691e3015c9bf47c385a21f0a449c5e509ba105c24847ab95f21caa2b2c56503ae07745554565adae2872181c40b0a42492200fc9f311322e6c5cf88f10aca007c5ce87ab17060c0c5ac852716ea4c6c3df878d112657545c985cf1716177c56793ec91271eac5c1801f173a149c5ba856526361efc3c6889291e32e7c5a787ab17060c0c5ac801f173a15945ba851b223a14fc44c8b9b16f60274c0783a129c219fa2b2c30316b21eac2b28b828c370bb42f8861a9133007c5ce88990f562e0c5b4852116622d3c32f87bf0f1a2dec08f88f103fa2d6c3db876f09f610142b684c51f6a3f0454a48f186062d643d58b83039e07643e58a949133007c5ce87ab17062da4290860f06062d647c58f8315f62d6c17884c7169e089454a81d92c9515960ee89f2875355ac2e696f52b55007e32487ab1706007c5ad8899098e2e6c2b283a9169d22665b487ab1706007c5ad8f9d06062d644f98b7503ba15b43c3876f2ad613ec27e8b8b080a049c54a8b4f112b5a0c112401f803e1eac3248b4f0f134c8411245658f560c0c0f989f316b22e0c54a81d916d205041c0c1271bdd007e54a89f316ea2e7c00f853f06063ee45ac401f8f562e0c7ce830316b25d943c3876f003e2da2181cb9f16ea1eac5c18895113223c45ce86490c9e3e745a793712cf60e0429f8b4b13e60c0c9ae8b5b0ef21e24339938911ba2a52181c9f30f562e0c1818b9b098e3e742b287890ef223c45ce8b7526224d745a5452f8c8a18f4b3d852f194123c63d5890b11e13e4e1bf8ea69293054c4a448f19f7e2dd43d58b830a360c0c5cd8fa916b6131c478865f0f7e1e347ec856491e30c0c47886551f2619f27d4c7ab17062dd428d830317363ea47df87b50eee59d45a58fd50a7e4d744f94fd98a7e3f567c986809f7f2dd43d58b830a360c0c7ea8fbf0bfe130425b88f10cbe1edc3b78b6909f610142264fd58f562e0c1dc82db05c22da45a78e0f1fe20f927dfcb750f562e0c28d83030c0e19544f986630f7e1e347df93892f4a2d3a7dfc7ab112a226454a8b4f044a0ecc1974f839f0623c2437c31703ce0fa2181cb9f06062e2c8ec8899112a0c0c5c585fb0bfa177c18c86311f4a5ff44374fa58bbe5fa2181c3031f3b3e945ba4303973e3e745ce8b750f562e0c1818a951f7e57545c997470f6e1dbc5b4951f1f83049c4f94fbf9f3a2e743d58b83112a226429f8b7b169e154c1d983092ef20f927abd8151eae256a7cecf9d0cd50c0e3d583030a7e2dec7e085e31f7d3f06a9d8b4e86072dd41818f93173d0c0e18193fe9f7f08945a74303839e3e943d58b8326a62e749a78303169d3ef610192389f77154ca414fb994560e843d58b8303ba0f445a787392e321ca49ba8b4a9f6b489c1124fb389da3eae22a944d08a53e0e7c18b9a9f535bfc32f8f8317253e963d58b830a3a27ca7cac5812c223e542e04fa383ba148c2b34f9585ca3e527cfc257041d3e763278b9e9f375484a7b4f6f84a2095430347ab9ede1eaa7cbd54f0cc13e5626186089f172e6c47885d31f153e460938b309f07174c3b88b8a8f571eac5cf4bb58c964b2a3d5c7ab176a14a45ce4bb596ea3e44262857b13e62ed40e787ab0a263ddc5cd8895113223c430b8a2f187e57647c14bb58f56) (ReplayFast.packedGroup 6 0x1ab43b584cd0ba2591c04b861b205e1f144f991148fa71e141d28513120a198c3df86d102ea05e401c87c10e7a05340ca80c700da01a40338025002a16b4b2c81f7278e156c8c7844f01ce127c40c95f90d421aa423786ad0ed6107c26696212c8e025c819478590220aaa0a6c3a5055605343e9878510891f4e0a687dd106e186441f80c703de0aac036806b00d2210caee87d306f658ac4144843829a20dc3ee931b0f6e1dbcac488328fa71f74034806702de058c6cb414d8042005409f8619074a144c42189770a52053440d880d0ff61fdc33187b70ede00acaee87eb070322ac108822f27aa20220a6c3a5018e07bc42189770a52241430c806d00d601a40ea8381126624f44929629120a4c6c3df86d10c3224cc3e98021002a04fc06381ef074a144c155806d00d6019c0a9814d115e0dec43e95dd2b3640747b190ad216a108c2044381920a075406381ef0042005409f838090870e94155855b008a0e24295461985561864408c3a513521e161c4904c8c331e141d28619224e258a30cc9630caa584c4a6851300d601b42e285ed12b2174c33287b70f7a1e4c34c86188f0b01ac03685c50bda0e9428986630f7a1a643db87931022449c32a961310921e14a5588df11ce186603680670ba61644c0486188f0b0e8428989050cc61f0439e87bd0d3203440358067078622843c282ab0cba0e3448282271086261cb96885a90870aac32e838d044e08444829327053a174c42181d529b12286155865d071a2414035806711412126035806d0caa584c89385c50bda0aac28989050cc61ef434c865d00ce60441c688491143205c40496f105e20ba4aaa87e09093144c33187b50eee1974295867f0a7e153c2878153116520461d288110742604433b85131286233c477881f02a6198c3da87770f6e1dbc80d850f109214fca79897290230e9428986630f6a1c943db876f0cba207c4089375119d204640f806b00da171428982ab01a60344033837b114218247ac902d12850e96036806708a62654036806b11d20e944c086552c2617142f689a512aa2044262931b0f7a1a6430c85d31305265647483a51302575c4d4498181a201b403585c501a61822474c8e913290e96474890500da019c4c091272bae20344ce8453074a13144bb81dd0a4e53c24c0c8e9055601b403389811342207c2288453074a602c31292b3018e07dc4bb88e9120a07744d785270a3a25724d7c06d00ce3f347d691e323d2473c252873a93030e941c48044925b01a403387df1eea059c7b148e991d201b403384511252257449e881b0556008428c892d02a6231c1bd889b2fa604b4705492d80da01ac034914322d245f2494d5d7135d23a649488e9102217442d380d301a2181c8429042925324a43db8663207e0e9449649298ede1b6c2028929074a25dc3fb852109f524a648280c700da0e944bb81f70a4e07747e691e30b5a47b2474c06d00ce205c228840512761494b19484b8a3e07544a446db80da019c228468f8ba22602343c5d30b9a267233bc6410c7a01b403585c68c3b02b42f482bc890f1484a7796c2874b01b4033848685df08bc13a42ab85562042152c2a5063d0aae177890500da01a40338021002a0aac1d2814311ee424c34385710c3a226c4ae812d2112439428590ec8c3b01a403380150042050c47b85130c3a56840338069002a00840a19093039e01ac33b461d80d2019c00a8021028623dc28986630f6e1c6c2cb8e2b11010e96155890500da01ac03480670042005430e887d02861f4c47b9093039e4f1c47e892526361edc3e0871b0e7a0f441d0836d115e0ce40a983a5025245747bf9139093e212a33bc86b11020db498d83a129ad1876177893c85570bbc48282ab11d2415c4a1806900ce1f9c28986630f7a1a6433b9619095614fc3e9806900d6019c7a687e70a5624942bd850b098a13a47bf911b1276459407181d10d1e1b6c30e467780d2019c3f386770a56153c494505780d2019c15587e711d2415c80848e985de0aac808895d004223a41a1806b20fe231c7ad89bca0ff01a471548e985de4d3447442ab85de0aac4ae82ef055624f483f811f039e241403580692102054c463836d07424dec3b99588a10314640e78175280e1b3a155c0c703de41fc0d4811f039e193406890810ce642148458323269a0e7415594c6a117198c3df86d102ea054c46c5081a0fe047c0e782ef120a01ac034908106da0e84a6c90858a4a147c4925081916222bc4fd905ea0ff031c0fb806900ce23dcbeb9383069215c431f89d911dd418e1a894d8a0bf198c34d802aa0b7047c01550578a2655823abc06900ce1d5a826c52900890bbea8a890501a2031c035806900ce583c1e3866f12ee233c40f81f703ba3d341778351223541162f19576a08701b403592f0a07f01b403385130a42114c2748976a0770e8403580692eb540de2e68590a05b04b4227840509fd33f60f38cfca0570164bd74b29a932044c5949532a0470eccbbf8deaa0435ff4753501f85be214280ec1db27da03940bd411b82365e8a80dc1270055406601780211fba5144a3f50178c22185c94550158116035a359c67b0791056e285815a8137127423984c90d66026a809c5e328011b1e47f86c6a01340248bc84a722fd402625584a5230d401e323900589ea13cc01950019fde)) (q (ReplayFast.packedGroup 6 0x1864000880d07021e12000c14d0556034400a8001043200240e7816302d258fc094894502a20dec16483230f965b440c483c72bd606d42a786732ae214e2164c12911b10546010801502861f2c46c41298002054c09488af11a652ac4a141298f0a0e9428986630f6e1dbc000800902c65622004c2ab074a144c3c286630f7e1b443db871b000205440a982ed115e0dec43e8009025205ec01d833c8013002448282ab074a144c3c282190cc61f0439e82ed000205440a988af06f621f41e887b70e3660c43a493ad0d3e0f5ca5082c885db00040a88785074a144c10c86630f6e1dbcac48165059301b40338d9b1b5615c42858db482a30e9428987850cc61edc38d892502a2165c44042a5a75a1a7ca5042198f0a242c1d24151801200043c283a50a260aac482837b20c622c2004c7850cba0e9429580010f0a18641d2806d00d600249e3856f09d205440b491c1059247220a8c06d00d6019c7e38fd11f9e142c4a885d112b10026033806b000205440b483a502c63f2cb1f890503b600242ad80d3004a19cc10c8fc9054a11bc23342a580d6019c30c86731f9215ac7e9806d1f8e156c2648767277e0a9448e88632abe3f12152c06b00da019c7e385a91fa10866035806d00ce3f1c10c84c90eca1d3c45a4219818e01ac0338025002a11bc23884731f8a550c7a84151874a0004004814d0ab61e14155890500d6008415282c9099e059410c91c5215a039c52c91bb007657e440c846f0d3e1aa43a1876b099a23848e1841d02a2021c97e87310ba20bb42f88f96843306540358571219e06a40d791a520a6070c10c44cf80d6019c7d085711f9d0b261d280010012156c3c286190a26072c2858951124a198c3db876f0592047c096888111b222ac108822f27aa2532164c5470efa4efca3584fe854b0654036806b00ce3f1c8e081650ae2432c91881a9035e072c8d19051043304241d38b82801301b403580670012086424f84a11f8e48c40b4857123810866036806b00ce3f2c9178169095647142b8923c801301b403593c70ade00240b491c109564722004c06d00d6019c7e784ab1f8d00061d2890500da01ac0348001227e08640ee8977001212ac24f91450ade4502004c06b00d2019c0008f790556241410c81db00420e940ee897702de420c52c9129007601d4354876b0d3e1d0c3c285130012198c3db876f054a450426685d1228d0a96036806b00d244fc22284e9228e44f42e8946b2b1224ea10cc785074a144c48280090cc61f0439e87bf0da21ef434c806b00d2019c0008f7900da44fc0a68195018e017400a911902ea07dc9e385710072156c8a091451032039c24f869f0d421aa4afc86ad0ed611bc26685d12c8e025c30d90290f8a27cc888400980d601a403380011ef201b489f8619074a144c02e89970012086488c87b70f7e4f1c3b786d1228205d449980e7093e00e40908fa72a820fb427d40098c3201ac034806700023de4036913f120a1e141d28513055600840ee81db03a205bc8418a5912a244a4c0b866280031e1430c83a50a26000400489511266198c3da8777208e12ac28742198f0a534c1d24009800208640048619120a1e141d2851312a224cc33187b50eee411c39d93ec801324143c283a50a26076c0e888110011090634b8662843300043c28619074a144c036806900ce3e1412089510cc61f043da86d30eee05dc287811f09560862120c785074a144c0bc821b8da6566210cc06900ce36540368f850002053448280d1018e073c0ed81d10016201c16182d11ef63df47c78623054a06e2000c06d00d2019c0008f850b5a3e32000c3a5120a1f4c0ee897703a2076c0e782ab0f0a144c33187bd0d321edc3c9806d00d200840b78001043200ec01e821b211e2964898421b80d216b421282c90b2a44dc42b822b129908661d289770f0a144c48286630f7a1a640a6819500d201d435086a90d5a1a4c3b5821b0a9209042678219095610944b189450a9e466210cc2ab00da01a40108015211e29640a19131066a0862267c3a512ee1e1428989050cc61ef434c80c700da01a400a8291016611bc26e82c922f6128cbe384ce8a93152404b421b8f0a0aac0368069004200542e785ad211e050c19a8a59226207ec10d454980da01a471a82c98b5e1094be38963128a256427497f6848301b403487d480030e9415587850a26241433187c10e7a19740a6819500da01a400082410592152437787d5a05e16b481946ef81021bbc39882cf079d15260368069226216b489b42c98556090403a86a10d5a05340ca890500d2008452c8dbd04ce020404b908705d61cc2120c2ab00d2008401d80371b7a29648134001874a1e1428989050cc61f0439e87b70ede1e4c16485ad0a920004002803b007a16543ee87850cba0e9428982ab00d201749e093cb04820d3c1c6981d09fe24c22a4c3a50f0a144c33187b50eee01d434f877b10521cc43ea85490a1d20a61d287850a262414408c6630f821cf43eec2cf05860f3a164c14d05560344063806d00d20084719908f14b206b489891150076020c39882c305920b448a9914d2302188c15247d38f0a0e9428989050cc61f0439e87bf0da21ef434c814d032a031c036806900ba00540ba817900721f4c88f81f7278e15c42ad917b22fe039c25088192bf21a7c35086a908de) (q (ReplayFast.packedGroup 6 0x546033806d029600540128045083e008cb0d8673091214ac229414f80ba01ac0a6814b002a0094022841f0046586c0638021029e054433987890f8e120c0da965b271a19dc29a415180ba01ac000978b00ba01ac0a6814b0046586c06386730f8e15620a7c14b002a0094022841f000200840118143070a0534159831929ee13745cd968480bb053402280010046586c0f5805c80d7005400080210046050c1c288d0808b000400a80210046050c1c2806b00ce0bba011c001029a0acc18580c7002a0114bc180450046052c0a681b9091e19ca022c023000205340f5804529fa017629583a4808b0004022814c80470534000864d004601160f580448047005432682b300020c2c011864b047601ac033805d07b209d202ec0c705660004185814b029a06e4242864b0c9a101418c806b00d2019cb4f805d029e0544155881b102e1f8440485990fc905466f68e6306a21fa20a7c0150c9a0acc000830b0046192c11d814d032a0f2c035806702fd052e000814d032a0acc18c83cb01a601b40358067004200540a5838507be0f641bf82670286113c22884c50a26053cbc2950f03720f1c24684810ce601740a8835102ff39646cf8e79007632c20a8c0010566052c1ef83d9002a00841c2814300ce01b42278319029e5e140a681b90902034c246867300ba06541e58e631bfa59146d2405d80da01ac034806700ba38dc70b8de71c6636547168087094a038c01c816f037e4e4c1678e1e829f019c03682b30296113c00a802100020e140a1814d0616031c26e80b32fc9052e159800106160344036806b00d2019c011814b22ba44e47bf916522b60fb42d6803d0512452c37886fb275a1d3434f8429017201d20a5c06d00ce0acc0a881df08a2144c22784c500021a2c18c80d301a201ac13e8ff31fd23fac7e185ad07da052c1e387c30432585c3058ff48297019c0358fc300da3fac0a6819505660004185802302a60d440a5814f08563f9c3a2874b0dae4e7c3788fd72a5e05fc7cc427d80da019c1598151121e077c13e84510a26113c26280010d1619340a6831900d601a40b48165083a0f1c0a984c91e9a488c91090c903d64e4401e86732f0a413c23f80db13824892264c1df00020544345806700da0acc487827d089e1314228851302d210741e3814b02a619340a6830b06320344035806900460d4426494f72eb64a7c9469785243e0fb401e878908560a1c3a2868924a1132615981df00020c2c068802307ba1d5cb0c91db007a0fb42d6842b0e8a1a2414491ca883b0acc000806b00d25a7c10c961707ba26f41bc91da878f0acc000831905d2231c45b88c30ba659c213ec001029a0acc18583cb01a201ac034806700460d349a6912f23e23edc143816923e646f41ee81a923fa33249cc91a083bf00040a882b306320ba403680671036205c264844f08a21314289967082a31b6c28980150042050c0a682b300020c2c18c806b00ce008c13a82110476054480881eb1149054640d971b0fc9053615980010616077c13e8151029a133c42b414d84fa01a40a6806b00020acc00a802103be04f40a8901100ce23dc1e388fd0a26031c18580af2bba36f42a48547083a09d22a4c09508ee209484b88328a8f245443c968d1225054613e81df02a1053613e81df029a05460a887e52bba56720a6c27d00020acc1ef80150042077c09e806900ce133c41b8881300e04940a644cf899e2094b468832899f4c6c3db876f0a3e601c80d887c84fb005401081df027a031c1598001061602bc034881b10ca21144ae889b024a36f404a8923083a133c1bf8bcd118e222c13e44cf90360acc000806b00d2019c47b90110a26073c1ee836d133e231a20ec2b300020c2c00a802304762404b8f41df8566000418c806d00d601a41c2841d0fb653f41a481df099e206c4da895d118e262480881530d0e0f7481d916e899f0acc0008385083a0d34035806d0692077c10897d729fa1f6c1bc84cf07ba4a4481d9329116d133e80887ea89930acc0008319102e0e1403580670ba609d41178808883b008400a813e87af0fb437a43bb8a3e25221d2c06d00ce114c228948507750de6117800106320e941bc868f074b173c2e9899a86f3000418c822f130d0ace035806704ee26a4000837f00ce01ac139838106f20f5c28980450aea198c3da8725056624943fb88af074a4dd2159c37909ba00541c080210286144c00080c709925f9405982b30ce618cc20e44c98cc61edc3b795dd09f9107628986630f6e1e4c1bc84e907020844036806b0ce618d432585c72e36223cc1b859287af0114036806708a201ac1398025002a137420f864b0b3619ca1e3c0c70aea07c21bcc381078e000420e837906fe21ac1eb87b70f6a1dbc3bb92470fca14ac000851310fa220480d8153104a5dcc287447186fe09da20ec3c700d6019c92385130d5d0f5e0368067282e198a1e3c3811136206c0368067089e101449e812d2dcd0e961d083e4870300040358067070a09da1bcc06b00ce09da19ec9ab131614fcbd942ed829e0734abc42c9aee24e32155c16902c6364a10cc00106f258320a8d0850ff6145c3fb414d8fbe1e544964129864635d2004c51909f5000615587850cba0004004838d0fd652ac40f4009800204a408f80090fd504a60008785074a144ca7c87f68013) (ReplayFast.packedGroup 6 0x7749f682e904e601bc03d81790e8a0524bd5442f8422300c21794e4928b09541b68659297e057a4a1cc230f73115c3dc83af0ba2158c4a147b988ae17444a28457001a09543dc893508f2168c63b89548f73115c4ac8255065229ac4a881dd07a21ce43dc94e51a19256612a800d18ee31bc49a84790b46255611280bd030a20cc06b894b80fa252a4a8c3a10732253663297aa928b250c1de8d60928756c469248d7a99a29ac0ee94d888af307446b8d470ba2350c4a284568ac70ebc1bf856288af2dfc52b845715ae601c52b48d791ae00344a1837b129a0b5c6b5494d95ca31ac0ec894983e639824a1c8d7171a250c572494586f620224a1c73314cd235e5718c1d0ba200344a1837b125e202446b82d71ac1235e59b8c6703b20bc47308ecf11ae4cea4a1c01f127b1ccc5324809a69a08b4497864d0652003432c825506e62be40a88809290e5f8a49dc93518ee095432c807b00fa1d141b78373078251da49ac4350bfe5c4a499cc7704aa19640068321125e0dbc1b99751293207d41e293e305ce116413897130d2a110c383810b038d24b619087db125a042c1b94931801a1232496c7070fb124a62e88d60924f07b46e749258646326c1c28923845a247665197d7122b043409f491386460e14a8b490f8a4a3e42486c339003d1eb63d681f092171784b5e4905815a06d2480c38527c920a60f5887f105260a247ec03b28c123c6b7d837691df3194b3648e983b2239e04a8dc491bf575446f872a872b0ecc32b95cf2cea0e54a9348e183ae14744cf488fa60e19f2435c86b111d210e421867a91bf5abc1e148d985fe0c3406b48d7819207d2469d48b0d012346951906125724abc8b28045252d233e06581ee918f079c2aa800103120e6a158c3b305620ab4b1181ab073520de1ee8836918723943e748c1a71a06da45bd38d03691cee2a883b90e7522ce08f88b2916b193c421879a916754949c3861c916316f413948afaa665d120adc1cb020a056a452d7f90f850dc6586834a831f053c32b96cd06e2063a450c3b32efe3b7c45082070f8619f2450c3b32efe3b7c3e195a50d0212d4b55489b8a5e24d429a488f870a5c1cbb8831703e1222ebbf87df862e1f7a440d60710fb1a6ca72487983da035a435c86b029f153c0a7486b876659b40948323070a5c1cbb89517060a235a432c0f301691b9610885928003000437248638002405242dc0012041215e00090069093000480248458002408a421c0011fed20fe00088f0906f00047f14833800227aa11bc001046d20b60008f8a905300047cd482580023a9a410c0011bd5207e0008f569037000464c48178002264a408c0011219203600095e090130004b31480780022a02402c0011a01200e00093b28ff7000441046b580021ad23fbc00111811fae000880286030004180432f80020cba3f4c0012f251f96000977a8fc30004a7347df800250623eec00124591f5600097f48fa70004947431180020c423e7c0012ff91f1e00095d88177000405d47c5800244823e1c00129b51e5600089648f0b000493b4585800216123bec00120a90ec600083b08ecf000461c476580025cf23abc0012e291d2e0008cf88d57000435547458002579a39dc0011889134600084d08e0f00049af46fb80025dda37bc0012cc91bd600095c68ddf0004aae46db80025512357c0012aa11a5e0009694862b000418a4693800245b2347c00129a91a3600094de8d0f0004a5946778002529a311c00128a1186600093428c170004a0e430980020c2206bc00101ad17c6000931c80670004019459b8bc62d2a2ccc657077a5c64ad8979f0cf9165632694748ad7589c14e45678002153c103973c8a9300043834547a64209ea272c54f22c6139429c44cfa9c205fa264c0010cae5cf224cc1910a71123632b83c6891317b429f95d2890b000432a8c3f2459120e262972288ff1494164442b8c3a5724101841d851e48e416f867c878f00041db8f92874b1544b4243818cae249a1bcc5e9015a0aea177c0010cae57cca37867a85af000432b8b6285935414a8942b38f9e58b213ec12f166108ce04a8de48433047c45541df825e5b3a0ddc0010a9e40d47fb817f8a9e19ea0aac233018d054600095b6829f59ec319863d076628bc3408e0f0a6a19cc49a85e1101505360a98e188297153c2bc4123825a148c069c567067103469be856c818f000438694f305064012036c5e5093101ae0d481ee80d306bc0a0406781ca055202ec6f703750116285868c804b000409d973e8047095cb87402181fe0b5a00ac82d02bd00060008023071600540118045209a504c4b140158046000400a904d2a31005600080230c920344010801524820094091853f00ba5e3c1f48067202204fc034897307921e244cc870c80d3583c0114067a11a008a02ec02300ce0174a09881e80cf008c9209413119d017601181532826008c00095b301a603444d098231f120e044dc860b131e0f742e6903b227501164948022804b008c294933d00470004036806900ce009401080150296008c0a18385008a107c02e806b0a261f9c22987f709ba2012035c05d00d605340a58015004a011420f80010042008c0a183852c36031c33987c7091206d40a8814f2fee0b220a7c015008a0acc011814f301601ac1088021028626f41bc9327131d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efc3c687b70dbe07749c4856d27da0f4425080ed039a0b149ca84cb0d6e0254b6c86d7034e041c0c1498f809e173c6a88a730a4e197467195a117320dec4c4c52b1df1261e0f98a9306f6475a4c0c00d0bc60c5431840b181620af24a2c151128a25de1d7967c92bb518c2274959896e13b44314955803202ca4a2c94512930edc6184945acfa054249dc6690b9e2b02499d3f506d924b6c21810d0a7521f600683092f82035a011c25700464cb410747c989b213b406b446188c218ba3dcc10f069516d614182b688c360ec2da442f89e613d4233818d0a710f162f08fe086df028c06b4217842e279c28f8b60842f145c4f4404f842e0544217804f06de2e7a10bc21702a210bc0278c4f144631643dc8c6e842f0544217880902a210bc02787c9103e13a4bf7836f08c2085c1e2829d14d621f466d481f861e404a404cf550a2e147c51d44ff8d1e53ea10bc60f09fe198c3df86d11012207c51d8acb03aa04949f696f702f6085cacd481fad725672404ca6b19b63e1c57344ff9496568c65e446182a210bc27f44598bee10d42e2404f801a0dfc18c881f246e1164027837f04aa196463b892d08c208ea217c255001a17d4aea872b0782171425f8b0f01ad0dbe12a865906420dec404842f06dd1f2663d87c9126324c46818527149524c628d969891af3194b4b47c989fe0e846ab86630f821cf43e48a788a5b235c6a544ff8cb209542968c3088c300b419597ba885f4f8c1e284590bf25fbc220971285af52fc0af836c831f0dcc0af810b270505460c785cf0ba610bc6888a6f02a22bac7c38cde82a31974217818f12622e541bd83210ba6173c6888a6f26361edc3b7851f05ae00347ee83472032054408f813b19be087c4768d3109fe325c4248461080a1374529853a9263063c2e9842f0b9e3444537851f1262337a440c3290cae5b8c4a847b98a3e24c22b1c5f108a910be0c785d30ac610bc5bb837b1012301a217c7b90ac610bc0c785d313120dec4048f8717f91ee62b1818f0ba627d41bd88091421158e0c785d30f72158c4408c068f7310bc0c785d30f72291c4998525197124ce2e99807148d1ee60c785d31fde063c21785d312665ac43318a370f7e1f0409281d50da21cf4acd93ed07a205ec10bc217042a0b1485d442f885e158c0c785d305ae2a9400687b8885f063c21785d304aa196460397591a3d10be16b818f0ba600342178aad13a64c6c3e0873d12922a5c1bd894507420f3c1748459127625724a4c5d313a6147c4988ac6885f09540c785d3085e22045a886592eb22e8a440c18f0ba63fbc12a88809267287c6258931825a198c3db876f126122062e9888119da19644aa493192ee566a440c6630f6e1dbc4c042d7831e174c2e7800d1102353c688851b14de24c40ca81d7300e2e541bd894905ae35ca498c18f0b9e174c4408a6f1a9e34440068aeb126231cc2468d729263063c2e785d3263634c43e0873d0f920e84ad88c269253573c2619674910324a40c785d3110233fc6678f8714b922060c785d3125206544408cb9148e075c09389310ac6301a498c65d0a564c5c0f990b91ea6475a440cc7704aa063c2e98659001a24cc1bf8563126224b45d185d317fa174c4408a10926719742958255031e174c98b8929032a196400681f3130e2624190837b10120dcc4998c6512b224ec7ad845902164ee40e3498996d63e1c4fa4987832a0cd40a08987146e075c49090b8930f22047068a1e9307146c4c0c4fb0b1e5c6a4bbc58f09fd24a60c789290ba62bba4acc255001a24ec13a49298cba063c2e98d1d085e095432c892919da2556bac8bfc9253095432c89292eb22d3cad08a7492532e8c120d5a314f9063e120892912b235ac4aa8c6b031e307a4aac24112b235ac684800d12a9258e2a78d2692b324a412085d112c635844ac818f183525662e889631a0a09044ac8d6092c709040068963187e3da44bb83b701ae07b41bf831707cd25de4b18241125225dc693439f86520ef41bb8c6502be0e7c01695fe92ef09547b48c3f0cb200340bf854f128606ec33f81cf0d2e1fdc28983a100fa1164139837b04222b0433187c10e7a566c1e88b5492e70ebc1f1496392c6158c61149658a3e145c51849639a1a24a4120895d19b6145c560905e92bb0dec40489452ea207bc9f183c508b20b9cb898441088615fa49aca911f0e27ba494c241001a24a424689351a1231ac4aacd290cae153c33f83a1078225545334935926a174468282411252256669285d118ce195c006854f0cfe0e841e08a6312ab250c98d81cf29ad24a649a89291ad524d6120800d126a30fc7b4868f1286349a4a8c5f10a91250e2f897f68f7307ac1bf83e3076a1ee41f4493599b624d453547b9862e17c43dc80d6926b10bc43e452d865214b41cc487dab462e423dcc4352d0a1864b8944578a9a14d4c20968508c65a9a120c2411a89061e1de95b0823b061c08e442f8cb20c84006901906f60954bdd432f89860cba120c24108ae307c21785a31ad510be0c48d288483115c12085d1001a3f74a3f811f0c4631dc6698d050ba2298c43e9588848309043dc800d091a308a120c7b918361ee44a18be5299a24d412a87b9001a10bc1d083c101ae2d3c03e971b042209cc1748240885f53343dc8b4f085e300c50694e50f7e1b4463b8255001a) (ReplayFast.packedGroup 6 0xada3fec63b0ff924662a781190cfd1a1eacc873d18d235149bb8ae28613003432a87510bea1cacaea83b906121a1c31748fb9a8a24f457148f180462f4a451c1271b7922069c688438a9e2762305c211080a5dba2bec1411b790f1e00f839fab3a04bc57742ef904a216c3e38dce844300342cd404f83d60892011c023132a013a011c0231146195c027800d05de266c1cf823104420f1c1e083bd181a153c0bf8849296214d21e3c04f11460bbc4cd80230cae19fc33e888f0a9e0b84128857d2d66228c177804f1336008c1cf8211078d15f663288fb06ed0f1e33689b8873f013c5da804f11460bbc4cd860b077a0e7c1bf800d078217c44218881134201f422480d7078e1544467857c91033fe4bfb8c0c9087013c45182ef0c162f341de86570b4230343fec6410a9e3ed40bf460b809e228c177899b0046195c006867d111e0b8416d82510c16210c33687fd0bce0ada421c6570cfe153c194888111e25aca3fec8a305de195c33f804f179a266c011888f0192094433e82db04e601ec05982e10c16412c45182ef0a9e2cb2305c04f11460bbc4cd80230cae223c128867d05b609cc03d80c90cfe2f3400685130ae211242d09683131e02cc4f7439f809e228c177899b00460e7c1de860b078e27a4336c1830ba23fbc603460b809e2ed42898023009e228c177899b073e0edc1de800d0782195c305807d0892035c18f85a10aa209c4320867b123214d4606460b8046013c45182ef13360e7c1db800d078217c432b864b134209d418f824d06ca032c59f844f08261bd402788a3179a0f044f343c78782195c0068549108619b430589a0873f195c33f867d111e15447b787fc85df0bbc108865d0d8e26e2177c65d0d8e228c02783c707420edc1e083bd05de179c10689b5056d0bbe1cf802305de27c41e3865d11460edc1de83c10d8e258c4cc89af169d26d617489b493e32f3402749999562012c0dc496392c626824c4c6c71311258e4b1831e878f0bbc32e86c70046228c32b804f001a0e7c4cc85e50bce223c33e83c70192094416d81f704e6012c4f7c1b913d127aeb99827293d326bc00f49e791460a2400f847913ce26ba4ccc2ef009e167c32186410046228c32b888f0cfe267406a8c650aaa2f3494a4963819603fc4b1439f8cba047c363839e8ffb0b6c13842ef9146013c00685df05de17ec3fe87c31036543407c89a08ffb228c02785df05de17ec8fa8643133200343fe89e9276a206c7d249e98cae0ddc1308fa50f85279e5ac8c0c8ffb0bbc00687fd0f85266e32b800d13321d444cd80d6932f458c606439fab3a007a011c04f132a228c0278ca50c02195c12a961100460e7c4cb843b037630324cbc00d1146008c0278ca50bfe18042f880d700fa5dbc22a82110a2626e2011c65d00461b1c10889b88047228c0278ca50cae0954b088b03001a160432585c90bca5794b7e80152f560ef433c8023132e30324e9c10f027d26f60298057037126e6b8d801e85df003431482ef0c5526d6acc873d079e2fa24d7c33513534f7cace49a5922e174498b49a184f20d74139499f81ae0c6c7d2499d8cae0ddc128888e9337206c277950c93330f042fe95f2928b4d3461848a3933217446b888a3009e095400696fd128926664518d78932f00342d0841b109214d24cac22f28fd264e18593ae932308c41108032928b160432c864b2c22170c21a8944926b5dbc4c884452ede15fc49a857a93235dbc2bf857908723e524c7c6430c761f84085837692c714ac7d549458cb245d400a97aa926b10ec7ca48f3aace4db427848a3aca6013a3fcc225186119a62908c888b3320ec31444e7ae362dba26ac8a318a6145c62144c9a64a0ae20a8d81512b620b4479410789ce135406b404f801a05440278945020e166432b8751103e13a440d890b0c5e1f0c03e8fab0cd21fe44b184c88ff301f4274983b0cae263c08081cf0ae219fc1d08c690ff22b04b7b8b73126a2d92334c107009e16640a886570ea213a4006881b0c5e1f0c03e8fab0a2660ec33484c90ad6153c60646698b9e041c027859902a2195c3a884e9001a206c31787c300fa3eacc1d890b103e25144c8898f0202073c2b8867f074219a43fcc37b06421fe49c1858b021d19a633496f71eed26462e78c708b3316646b3496592ca5fb4659498faa12012c05a80b7089e2c3c00e883a931b542402584548b330544083881f009e173c2cc818313070a746184183830632d428f8a328b33173c0278ce30b9e2bb468a8f8714e5060e29285171485041e08381510306260c2cc8c1c9307041c0a88183009e173c2cc8c24820f041c4c18d44930f2984b6f4983820e2b8c08394cd0306260c32b86630f7e1f043c6873d0dad260e4a2810718d122a60f9852b1cdd041e02785cf020e3532448c00d01be1ade9fb85fb1035041e2e781830cae05444a2804f0c1e197448b81f30d6e14ac454810706f622448d68986912307648eb4107932e27c4448810715251ade6238aa92d5a2d5c1bd86b69153173c36f88a929ca1edc3df87c10ede1e3439e89830dae2b0a454ccb52d5a2b4236fc51b0a4232d236bd76511524dda35bc92f2b522f9a0c1c98f0306352a296c4b50c51069e40d82728307263c4a281510c1e31bc4c8898d14d6041c573852d074234b4ad88c22820f149c33187c10e7a)) (q (ReplayFast.packedGroup 6 0x5c6c30584fa8cdb21cc44244ff80462f542e78bd8878f029c98b83c685ef2e7c5798ce92d62346a124d80307c9071612481c509fd092638584d709fe13ac1e58291014e008c00682210f9e23ec18583e5028224ec2b985750be2058434082bf05ca0b84707866d21e2425486690d905ee174412442f7a1be43c484a90cd21b20bdc1a8883091f7135c27587cf301a17c2385c4ff0e160716b418b69038921ce2e9871c8e17029c058870b0ba6174427f84c504421c745bf8b890caa21ca458c4b5096e1aca439d3350a7e59ec5a6471d939a5672385c0a701621c7227fc4ff09ba354c43944ff89fe008c32e800d11622c0cb41969104562da438582ff0be2527431d80a72ace12d433d48b19162357444248b18caa21cc44285d31446144c0dd8d26910b1c74053900090fb335c28b8d0890e7029c05887d18e3a174c47d88988e3b029c1e3c3c719c913fe27f80230cba0884111822b2d062da4223870b05fe5f82385c2b52626589227fcb03044113562258276899312dc3044221814e35e42e98d6681634c5c2e98682814f13fcc1584ff208a13fc011865d0162132405340b1861e178c581822b2d522b3c26a9313110a256a053c4ff061e029c2f18630814f13fc05880a7103e0c3c00684c509b20884c0a870b107e1c7450897a10cc61f443df81cf0f1a15b44f8471d8bc622841d894210fa20e6c4f982b88e1713fc11085e310f9159e1d88c308443088450684ff09b202c42b380a7103e00340638a110aad159e110856689ab589498982b6844313fc26a822118611b7e220871c89ab136427f80b1061e008c32e800d01ae17e4129828111623f6cb128433073a061441940a7814e25d2058c4ff0162132606584ed1301051e22984550866107a058c0b1305613fa058c4ff028e13644ad85e32f6202c20a3c02309fe178c0068963028e2d2cc15845b103e132434185cf09aa1b7c67d88732d62332a22dc30f0bc6116c3f944e7a93e09ca264c4ff0bc6258c0a3800d1696207c4ff414789fe051cc1580b088b74c4c11389ea816313fc40f865d0d8e30c427f830f0bc6116c191822701620d2a22dc4ff103e07cc32e830f0bc6008c1c681412e6a084427389d708b642ca0a3c81f061e178c006981512b65d3c0a385f9099228cc91c83b112b21c2c1cc4a3380360874c0944c98bc613245c54a118bc6003418a87c30c55051e00681473029267e3a085d691db0e343f6489189b217ec3174567ae76349a27fc4ff03be177cbd8800d12d6267a0efc1df112223b427f8a0d142200342b38d269423173c0c1829c91db077c4488225141922460ef8a1109fe22444768a238cc61edc3b78a6519aa2b8c80d8d0691db077c2e786630f6e1dbc64f8d0f11da3372508c9650b9e060a506d3db184927fe00f971b11f6173c2c7898e93e3304c2e78c1493d3198c3db876f09f6330a4cdc9ff0a4a2efa41fc9170b9e1a0a27fd65309fd1b8e66d852514d515566a5852714d513fe0ef8554828f5e840a34331866213fa2aacd710b9e359a27fc22f2e82043445544d597022d9a235c33119410c2618c820184f209dc10082e307c1051e0f88804823304640a3834883eb27a4116821f13cd077e011800d03ea077c18489b483bf594c0ef81f509d2003423585132fde13fc2fb84352b5d11ae0ef8c3108b30a746b341f583be008c006822508d615540fa8655169617d439587ab0ce20e841e184590b8a170c40d97ef0866110432088df04e62d6410895db0e0e20fc0dc81cf133613543718b4e93df197436349e9868e0d3409d875693cf00943ab8348933753645f4455583be08942aa8c30916300342e2862f04a61f2243ec87d0bee53fa3eac3192ebe0f242fc82531c5e5fba391c0c90196079c1e4880488d700342f08b4b03eb1fe40efc1df004611ac343872303ea1cac2fa8b0f001a195419197490f921abc317826108b107d60068023136a17d458795d50e5607d429f8b4b0bc2195432e87ab0786170c2e297ef0c825794220843f098a237c0b0892d0d8e5f3c99a8a5a8e471cac2fa8b0f0caa1c8c1919749269a5f5c3578ca31f7626ea391c72b0bea1eac1e185c505b237a4bf7468795e633a468d8f8714f111ae0ef80230aaa5c2c38f846b124a1eb21b8c32506e111aeb8584e92fde0cde49283c883bf007c235800d2f5208443ea81df2e3633a428b8ad283bf11acbd482112c72101400687d5066e077c6744683a99a35122aac5f513361caa235c01f08d62b142358023001a15542fa872b0742266c4da8687066e1a0c66a46878e361cdc624937719991556674846b88d6007a280c8b1089d11ae011800d08d614042fa872b0742266c4da86870aaa5c6a343c52115b515563438215150d1406579846b8a02008c32e800d0e461d8438c872508d619542fa872b2baa2c3c1d08355133608f44da84590b86171440d80d70c821624af29625077e08ec2aa8019308511ae3b0812f0a0211acb6749b9881630f2391c023001a1c8c2fa872b133626d4acf8521179d26d639584e90ece3bf24cdc00d06320ee44abc7c90c5d1c8e0118bde8a0300342f08b4b19d200342f08b4b15e6007c3b0812f0e421c8c3b987c112ae1014280495789be255c34a94d308a9255e26f8956931b59ac4c648a3812a228a4c7c6630f6e1dbc27d8cdc92c7178c7af493d8992) (q (ReplayFast.packedGroup 6 0x15fc36340b189fa0fdc1c2807f016207d411285870866029c61843fd8d8e1a72053c655104a17041dc8b9b0bfe035c0f380a687ef0fdc27e83fd148a11621fecc3107ef13f438586550c9a01041918225187e19ccb7185eb2ed61a3c3a580d700fa4d8c05181850372201c32384f707fa0fdc227470b8caa1c2a38ed357051a0a2c2c4866c8e17002436b86f79086303236bc65d0d8e1abe2958f4089fb13f4492851a8d3b14ac95a44fd89fa146a34dc3bf0d5d13f624384fd0d0d1a2e491934c89fb0c8c0208655187e5b8c0b085f101ae01f409580090cc21edc3c9876f1c82150c2c89329080a084422a88ab0a26047c27e8cb702a628d22a1c9651445149e1ba844e8a3700245518bfb121e283a281c0091e01121e00483d383e6318473a420f80661c1c127820f265a170a1cfc22b061609e211cd0171ab508d60f597e5021a06d208dc647021e046a110c24f0ec1002e2f489168013008c004800b02570f4c5ef400b8016008c004839f14022f04ad0801e814f195433d882507d217fc18b88c28017008c004812b0ba22f5c0118009073e002c11a8239044a2eb2005c0090256174c47840098256174c0048d5d090e35146938c1d044217440538a650a4e4cc468395990f6a054c39e869d0eee143c288835706b214fc2a18541059e226c00582f318d1121e11086551a4e1f442a785131a0e19fc53281532df1071661f86550a9e1dd44ec40b1870a26f40f581f529ee4ebc26e857b086610445cd97528013071400484870162007c2818b03044a301428d8c168a071604b8d866304221edcbb7967f0ede101411284fb17f5121e0e285810012197411a84870d8e08e2243c00d044a2fec60b822f135210541a58405023e121a11cc2390b02192c006865d045e26a420a868b080a14ac0f989e91cde0dc44eb865510ad071609585d1001207140588c250a0634ba0e2c0a702561744004800d045e26a45e6938f134a198c3df8d4d14da327c638878d29d10026004869b038a008c00686f70f461b5c40446f7803e0714011800d2e36198c10887b72ede1dbc20284fb13d21b5c674466d8caa19b236bc771187e195447d854f2ba619fc3ba860107851a6e004812b0ba2007c38e8cdc8adb30fc272400982561744006822f135215b4be1834b0272205c20286f70dae346c674880914f2198c34d80088def29b466e8525131d1b5e00688170826192c38586f7101a13da2b6c00d135208bc5e6812b0ba215b4581823106960dc409f810d066230340068849252915b65368cdd15d23e1c6874503844a0624b488d5316650bde6b585cf1ae504ae0538ce5014e04ac4c08a748257008c0538a7517b6029c28186d70cba14ac98b8873014e198c3db89a70256169c3df878d0f6a1ddc3b782f71a2e198c3da87770f6e1dbc0a9904709f61084202858f08a23a4c1358ef885ef34246358d4702a6411c27d8fa307da15043cc412b8cc61f0439e87bf0f1a1b443db876f05ee258c4ac951f03ba3e8c0a9812b27da0f442b681790a860b14c0d884c90e7029c36b865d0a564c5c1c28ef88daf1b5c0538a7510e62602406c54f187e574c300880c90e7003405388730a06400469b8d79185a358c2a78155053926f61c293af0616266e2f595769303568c00f4503814e140c4c08ce491f7266c0f585810caa30fc47d97fb0af64dac06b831707ca19e4b40450390e600344d497c3045e0d2c09c8817080a047c05390010cc61edc3b7850319c926a63218325064e1bd420a499b8ee207ac9d7899b0b92254ca9681b9036a04340a1499bafbe26f4157c2af2a55260600f80a72b4629d24bac8fb263e5fdc27b468ba9fa4e3c3458b0d064e1bd2177c38505dd258e63585cf18e5256668485cf1a2124eec1c8a66922f0e1432682270616244ca8b8f9d056d2216017846685df195461f82ee90e7029c80080a719ca029c57780a70cc61edc3b784fd024e29d2418c43308a108e611c8952838b071400f47d19ace148469347618506083a0e2c1c5110a174466e85d10e3b568c53646d7814e3392336c6010b8507164d481c50cda271c28f8aba8cdb145c29289c8838b05044d485130cda2c0c3b88231016e02c40e286d7025e14946de87612d9e381c23b8a248daf33a42908cc2846308c44a9466d910a21cc44285d312c9148632a81ba816302c400f43c7876628ba058c3c70ba202c466e8ae92d5a3532058c0b113de1604325800d2e365674331959904223f043db87bf0e7a5dbc4a98fbf0caa1dbc3c6840508265e5427d89e90c8e3334562852f0dae31221cfc99b0a4219b2058c3c70ba6029c058871c85ef351c2e78d4e840b2bbcac88a74838b007c0e284dd040a0bdc3e883c70ba22b642908ac285ef081417b839f0ba22ba21cfc0a7073e2b1a102c1c509ba08143e883c70ba2245a3e8c4dd014e1dc40584205838a137417b83c70ba2081217bc1c509ba1dc43e841c5803e22142e889af10620714561851715a1071617b81c5135e20c4289865503762b52418c9af110a17440c189af0a260bdc0e286550376330cb588cf48e17160432a800d2ede10e42e0860b8c0217c2102d59f19b9071600f860b038a0814666466d8a362eea0e2c60b110a0714b35866d158a1744b8d821119ba3214590976f012a11146ef460bae062214acf866d0ba2198c3db876f15d2) (ReplayFast.packedGroup 6 0x1934020832310ad0a8e15197ac8b6300e401b8dbc8b3f09dc7a583e083cb038c0f2459387d21eb41f0423984724c3c94486152611161628592a48acb155c287c0d507911316952922b0b5a4af2241c5cd0f2d10963289786881b195c0dd438f8cae0e3c2a7817f093212f423384e5077700bc0c6438f877a3f621acc65702fd0cc6172867c86432e9c5d48bab06062e92186c20f0caa30fcb7180d685e7131c4c581fd1356187c8f282c703821b9a15dc08d01120aea0cdc5e3011a02240cd82b8846318fc91c838f0cf9084e63f8c8283b7032c7d941d180620c3c41985e30b6900ae522802a82f31a748d54177a44e1df44654155ab46283a09bc5df2d8e0cc2095ca0f0b2e2fea090ca03124228da015c30d00562f045008bc71f0e2a7c090822f001207445d6412180562f1c5e08a011f0e2a7c98d87b700122f4ca828bb902420a745d64121801202b42f4971d025500ae0908cb700560024186865f0f6e1dbc38e86d709f633d40ed8d1a82430c34004800b0cbe1edc3b7802b0f7a1a64090813702ee05e440a822f02a9076e20287fd082905e6004865f0f6e1dbc80d822f02f2161455141798012197c3da877702a6411c28784ab0a7e1c9411787bf0da21ef434c817903a230b458497c706b216bc61241d1808222ac4b8811f02725efc40b4177845e24240aac9a90e1504de1178009146a24e46248b2117f622ac08f82310776073c0ea8ac5027225c43f091f519ca4c5467484c52fee330a090c30d0056179cabb402b80120c3432f87b70f2600ac0aa81210012341c993821116e23012090c30d0056002432f87b70f2605543b7812114ca4c9c50782110b090486186800b0012197c3db87930f6a00ac0aa84250f821cf43bb87bd0d321dbc19a901b02a6411c28780650956164c0908ae315d2210454381db15de5414179856503a2186c99c93148243002432f87b50eee054c287853f0f821cf43de8699024230746b18b39044a591c24193148243002432f87b50eee054c823850f095601943db876f20361f0439e87bf0da21ef434c879306420a746128c2d11c616449ea861b2c8e0bc498a97c705e61034109817703a20f3c4368121026d164e004830d0cbe1ed43bb87b70f2600ac0aa8153208e143c255853f0f7e1b440bc44258012197c3db876f143a3154634901b15560a745f441558012335451a8c49196e164c1088bfb053a22ac562811f109500ae186800b0012197c0aa87b70c9a10940158d072a0a4c84645402b861a002c11380090cbe055421287b70c9a4c843b780090056047c4558c1d2a0a2fba212c0090cbe1efc36887bd0d321e743db8793044e335449b8a35196e33745fd88ab023e08c440f8ce50c3640dcb47804902ee10942f785b082ab1ed43bb87b70ede3124b308a1d18aa406c555850f17d214fc0aa8c5e843357042f3859f0c86086238fca8f0d251c761178bcc8663010419887948e17416c1a546e58f9218c22c2d05b115505e60a9817902c246520bcc60f0cba14ac7ac855b02a615ec0e783bb02f2058401c918f3036222210cd7c30b09076e00486e5043105de0a983bb02ee07440ed8730843300244e88219154504ae0958bce843308641dd46f7a06a2032379c3b31185031eada80c682ab56d40aa46c181da3ff227ec64109f9083e31f820e8d730b647fc469d805e2d621c7c38f203d0d9e1b38fa88d0f019435c45c9858e20ba2cac0410f89140e161887089fb100cb2a41838306344a1f9c2d128350f4ebbf87e886430a74584430d8cba0e342814253a87205741938348846300246668bc1146a07741dd41c58bca167a053c0a70a2e149450540a79412147c5fa400b814e2e740538227001622ac9a683230082197411888070442009418684330082201c191864d0caa171c2e083f904a607142ff85270a5613ac06b430d814e002c1188913125e1e4469d4231814e089c00588ab06462c0c326830d0bc60c3c15e8051293e26dc09f823104e50c360538227001622ac489832300821934004868707a619545818c3f2dc617c406b830d00fa09cc118813f00b201442278455020220d42b8867a84630444a138230851f00245988cc281630af415d82ff051d002e05382270c9a02c41c2890119360c2c0058f9d2b7e268c1f440b1816230c400486d70a423032118c5b7089d083e322891922c50716127826510620092087c059083d037e25b80d6816330c432a80a70cba14ac49786f6814f02c411780a701be22ac08f8581082a10140048ce910124de206fcc31014f02c411797a90b021054326865501be0e14a7e938f00fe2084087805907e6029c09f40df8caa02c411785c9132a17942c084150c9a08c420980df064622ac323810f027e13dc0e2822481bf02c432a88e50b0210542098231045e19344d487b9041d02c619080b101be0e1403f83190e3e5d7c24387d5147a2492230c1f101ee03f42308276890f17d4aea83b90cee18ba06fc0b101be121c02085950ece00246748d6710120b24654448781be02c461888e51369037e05880df044a121a06fc5a7001219744f78c310bea1cacaea88df0f561c742e283c30aa614ac921926f08665fbc98780df0de2119c21c86f326024b643a783ef2d2511660b29194816302c4190c321031f19641bd8255031d0fde8dc910923da1b0480741f58a26)))) (q (q (ReplayFast.packedGroup 6 0xe04005838500fe0464493811129ee0ee43e785f1074904461c2800b00fe0464435814704a608b4383875706920444086899684a7051c005838500fe0464177864d069a326c31f8643064a20946b683b90f45051e005886b070a0464017801d027e0d241078c0c8253154c373411980fe002ca098385068e087c11681190caa094c09489e70d8e14ac1f3859f060a0c5c06b92b526a200243f38a7682530e1408c800b0caa0d1c113822f00fe504c326812910de14ac0a3838707ee0ee41b7414786325d7c44887ce82530e1400581190c7e0d2432a8347044e087c117807f0c9a0f9c18486730bd6167c182831701ae117417b411980160e141a3821f045a08bc03f94130c9a20941dc81190066279c3ab852b07ce0d244e981110b1604a42688453086a16dc3e7831704ed04a6a13814708a21f2425988f28233002c1c2807f104a0ee41a38227043e0a3409494130c9a00bc08c886f0a56216c21888b1089a10443fd956f068606e41ee889107ef0d1c11381c7845e266a08cc00b070a01fc41283b9068e504c1f3852b02321044268845482330e141a3822d005e04fc1a4864304a6002ca09852b00fe089c10f828d02520f9c47b86c7104a04641178335016e071c3ce83e90f9e0fdc24381da87ef14ac216859e8753292452f8a3914d229c451383a914f5071e41b83f7038e00244ea442d8866051c2e084b711e50f9e03e82690f3a1f3c1f0438790de0f8418282690f890cdeb86935704ed0bde208872a83bf1ee417b4025885a25044bf851512c1002e1c281df00165fac1f38024819b2d045788d6519ce3dcc6534025870a002cbaf831903be13a431782e720265fac19b400b870a0e1c1c281df124e033410f82270016118409c94f7275e07ac43f8025075e0ed413480d70be210c42bd844f0f2e1534ab788b688c3002c1f3c61f186108e61f0825b06d9002e066822f044e087c1c281df124e193403f800b29ee4ebc012830504d20f9c1d887ad0ce5002e0668227124a077c066807f070a1184337826907c2249c28787f7001611242238d7b14f230d411c852519d1002e06681df070a118413483e9045a04fc088810d001615cc2b2400b801603340ef838508c209a41f083e90a1e08b409f8111021a00bc21b844d0ae21592005c1df070a0334230826907c2249c03f850f0fee19bc12f822d027e0444086802f0c9a1b7c2e284430016303429d96550a7e29fc2b187d113f63484677958715ed158e6758be113fa2bd2230c0cd044e2494066822d043e04fc0868227070a0d0c23083e126b2597c171827688c303340ef807f060a11842b183052a465e2c2b995970ddd158e2f8857688c3033411681df027e548cbc5857129723042066c1df070a193464d947f269a18fc32183e713a601ec066838504f103363268c9b0c86077c1c2934d28fe18fc1f389d300f61c2c2308305019a158a230c38528fe4d34a9184608acb14dc6084461870a51fc0ef934d019a193464d86430c7e0f9c4e9807b060a1c2c49383e30aea035c22784350f450f9ea7b9523275d077e1c281df070f5f5c61841df83be0e1c01193111af50e1e1c281df26220ff21b7c41109a21134530843106de124a0efc347068608bc113821f070a0f2c326807f070e5d3c18c94ed2ebe268c1f38195004a089439181a926b2143c3ea87f7061218bc22595190d8e196caf897dd1a82077c944926f0dfa41da1f3c385070e53b418c8347068608b432683e70c7a19044e943e783e217bc230807d0fd90e1e1a382270b2608941a3807f043e164c01287d90c460d0c11683850c9a304442487db0d860f9c1c385650cb657c429a47bb8f76329a3edd5cb0a6d1f661c295b3001635ea395c4d10e56124a2c9c347045a04fc08686230686089c1c28ca30b251f46226948f04711b5e59e8a7e8c4701fc1a386d70c460c5c1828269045e089c32687c58ce6035c3d6c4310bd61e5e20884d1089d1b5e1a3831704d201fc1178227070a1eb43838af90222043436b87c52cda0f741d884b9086a12fc29e8d3f0f2e29547f991db02d245923e2c3470dae01fc3d68707021a044418b830518221f1453094630a791f1621a80d68daf0d1c03f87ad045e08b418282690dae114422984d1083d1b5e1a382270dae50c4bc589250ac91b5e1a38227124a1b5a3cbcd350b9a34b236bc385068e01fc3d6852b2b661c1c113822f15f2096c3cb93370dae096c2d58c2a8f7317442e98d608f5b0d1c116802f027d0d1e3268385069a0d1c31f8643064a01fc3d68d6d00fa19149a687b910b6303423185530a691eee6738d6f090635923dcc385068e18fc9c0852b0d8e4ad40048d7a8f5b0e1413c8385068e18fc9c0807f0f5a20dc4a247ad870a1f6418287a3269a094c29587e70016284a3d5ca0903ae2a823d1c34704ea0c9412c479da6a20fa23cbc50f26a25e3a22cd10908b2403a3aacfd502de4faa23ac4750eaa43ca3c8cfb11f191df64dd97408ec3054c3dd42498f9e09223a7d6cd075e1656632836c82a305449fe428d85120a3406480d50b291b5e36b92288e574ee49e945ab8e5616ac2d692a48e57488c2d4922a8e3b4ef44774387870e0fa2385c05913a51b9e231853c82a3564c0a846d7a546459495e93c52571194614a80448c3f1f6c4a789152d99186e017801d027d17be06481f08b6b) (ReplayFast.packedGroup 6 0x8b410f804108d621242a794f4838f50e40f98a771a322f74630814c826f002c0f982532fae22ac13582670e3a5f3c4f089d5144229ec52f81d906dd01fe9ad801680d75234340401780d6005c03f81c7002f094c03581370646545c9a6822f03ae193451e82250ce635942f580170ad5076eb1e860683af01ac09b83232a2e1a2a03fc50d00fd04de035813700fe143408e41c780d6583a0d3c4bd0cf504dea09811c8223146466c40c7961a1df2035c37b02320e24129864d00d6044408f8345068204ec0eb8041018e04dc0e381db208a069a0edc20703120e74599828310ad069e36381a6838f031c035822503ad04de10c8224818f075c020806b022204ec1bd8341068a047c08c838904a6193409b82192c4e071c0d3854f018d071e2898565073a0e5c0d483bf0ac5069e3dd8d3c826f0dec08c864d00d619cc0eb8137034e153c10387750ea217aa0d3c13706f60464326806b03ae01041c48253034e35942b5851309d20e142fe8548834f094c1c48111026e047c69e83811a6604fe2e68d2a826f075c035837b023204dc2ce854f040e1c343af960302fd04761298c2e822301ac1bd81190712094c0058111044e0864455834b064e057408e86c70a5604fc1d48c330b26465488484591562058c8f6413f8bc61fcc4b58850823b01ac0888227069622ac1bd81190712094c005813f181d0446035800b0222071cb5d806b0222002c1bd81c7115e0e2412981a7045e09ac19f811d046208fc29581db03ed08c629586c70752165422c41a780d60444005837b038e22bcbba81190712094c1a5863f064a5d141188999050e3eec06681a6850f0ea429586c72f9e3d3c143423180d60d2cbba89a8838f0444035837b0232002c0e388ab027e0d2a0e3c06b02220dec08c854f0c9a19ccbba822f04ce17ac346847a827f153c5d886450c7e121a088c06b022208942c4411180d60dec08c977502220c8c455821f04ce04fc27495630c5e0e5c34695f70f8504fe08881c711550446035837b0232002c09f822f045a09acbd1938d005e107c11881b92bb60442118d41f0aea15c4227843710760354469413f80d60dec08c800b069618fc193938d11825e8c0d997cd00960074241941e80d70e24129800b00d60cc4118811f0b3a04fc0f981d705de1b1c29583a90a1e1052177c341044e0dec08c85e704465a449998f650c8218ec2c18059129624541e982ef0db6154c29e95e30cf5075e1298389185d04fe2ce8231068201ac113837b0232002c2a790352972075c1b8813f1eca01344a5827303de0bfc4a141d786f604641988227001610bcbfb83710c36075cb53863d125908ce1298d38846301ac198822706f604641c48253001622ac1a58643064a0c9cb48815d0466083c118845c86630dec22d4233871201ac11388ab04a6303a118c2310699075e20e834d019a09cc17f83c3111d033612c8f4b066101ae1bd81190712002c1198461019a0d141a081d7008216741b8861b1eca043cba08915009a09cc183831b2e1a206c0358553074a14aca0f43a5872e1aac2bd41d786f60334a1c834504a60e242308233016e046400585890c36171408781f31842075c2cf8a2083af2fcc0f983a516222abc5db8c5703ae025481243a5954e0e945858095209241042c7903c847f08fc53b411192ba15ea066c253071211841bd80b70016033408845c5885e052c7ac97f6885f153c467842f09ca16de29a88850319120e2b889d888c3594c119c233133510562418c7c846708cc1bd838904a602dc53b82530712002c69c84150d8e14ac0f9850f08c110561bd81190ffa153ca5c8415083604fa119c00b04a60e241bd80b70b6e08cc066c5c515e20754066423394f627845138a7114d227542e682328b6f0e24129837b016e002c11788ab142617142db88ff074a22a22e2cb11155e30ec4518c4c8b6f08bc129838906f604641a5820f1a71167e4f08a2713aa23a452f446183e611822cec253071234e22cac593186511ae455846b0e0d164e61085cd185116261298389181d02debab88650d2a02d405b82730192006c12c4565811a0a044a8452399b2148c6a445638be207d2287c3a51cdd08fe0ae86c7047d11862308b10850f1b1c29583a92f9e06ac0fb80c9050e412c58544879102458a1c0cc931a560e04663448398da285c63a8c3b09063132230caaf1876075c473445d83e61b1c11f83a88863194c85f43f987f2593a216c81b121510462ca8398818b023c06284df09210f9e7ec854f06b20f04a58849884a7094c01183e71e010fde5ea85d117a10f9e005837b00550e960ee81d515bd0e1e1368630870b13a43178dc108a615dc25f881a83af28840eb8aae81a30774068438188165c14ad5436f85e239721a6c26d0b3908862c48220869340049b3411980fe002c1c48118868f1d543c88f70868700ac617431fabde51b207cc0f90fd901fe005807f0cde0462184cbb714422c443b08c5680ff01fc61883232a2e089217bc2db063d0bbec1f82b683bf2904675407f80fe19bc0ef4253801600aa0efc00b0231051e0ef8b4480ff094c113822d00fe0c8c48e407f942a094c113800b045e01fc0a341d783ae0754631428d8b9a29ea129c00b069a4d34a1c8a15028f07cc4eb8c0b029a2eba08cc02b1af504460158a7680ff2be40ae400b8016)) (q (ReplayFast.packedGroup 6 0x2d7a090d58d030102de05b800b2dba226205bc0b703ae002c090938516d614944fa41d78016029c0eb8ac12b3a2cc45b241d7816e002c33287b70e36075c4d7889883af048419c8b6b05922d720e8c317060a0da406b415596362594ac682168237029c00588090cbe1edc38d811b03ae074205bc009103e02dc19385f70bea17e418c837102aa144ca7d898d03da0f6c36d87f72b7a21a20aac327016e17d400580a7028205542d28181218e08540eb8b6e86e31ac443c83e4816f207c18c80b708f60dbc35888a486df17ec1d9867911ca1bcc3e394dc869b18bc27784db0de61a042b983e483a3169419c8b6e805300a40e8412989e604a21a5c4bd09f90d0626188c6867f0e54b6642ef832a246a10fc0e5113d04ae5c593130632139c5ba40b7814e0cfc10f800b016e0bbc095855485df2a2c57f8b350e66278a095c12b2ddd087e19f851305de0c6405b821f284222f45a1433f814e197c3db871b00160cfc05b8341025704ac6f2434193c62a2cac88afe85df34ec19382ef06322c3c31784d9019e159a08dc11b19b504ae6eb812a867f29ac573959117210bbe18c82ef064e5a82198c3bb2d4d0c9e18c847a85df0c6445d83e4851f03d4a85830d00324e3213ed4cf0cf5095e6eb87b68447355c1818ce8841b21fc22b80d68343563459a8b1906062c9a0c0c9e3163211fc593415599b629ac57386e30cbe1edc3b7901b1a1904ae54d809516bd046e573827d1721029e0498b030256024c32c97a90b02169c08d834f00121974053976f04aa329433685c7087610e421e827326760bdc0fa80d9242e490c441900e814f04ac04986592f52160408d976f04aa32942e397f3087a0bdc1394093814e5a0c0498181083604ac12b8657014e59fc32084130bce0a3c3a2822302a9024e0c080a70bce04ac04982570b4606143ca4155981a192c34e97f10341029e0538181001608945a7815517f5029e12b96530256192c177820d014d0bbe12b96530256192c1068c0d0236095c325812b2ca600241068fd905de0e8417fc1cf2bda2fa2177c3591fb25fdc1e0949a855f40d42a78764851f00a404480b0850f0d8413c425798620604095800b176a0ca4bcc8d3a8137038404d420d8cae0ca41de899d11ae00520c0c00b0cba060429586c702824f7c7054181948a0024005812b03020e3c5798ce91f2229e20c0c28f16f65b6c661411b8256002c14381810b025dbc4a986592cfe0834112825727360bfcb9484130c961d1408d86f484af104c32c85810c965ca43a2811b0dea005412b8376841b5dbc209865912a65ea42c0864b03d621fc49a89750fc90606143812b06fe0bbc2f3830b2d063dac0c08223041a08b415742ef82560c9c177432b81ae0c342f896850a9a0c8a177c12b06fe5d7c192830506120a1c095837f29ee1fe2143c12b064e04ac14385812cfe0bbc28d428782560a1cb3a89292cfa181c17095270a350a1e095837f064a0c2c1434327875e2522192c37f07c10c8e9c6895504650c360f595cc8613195c44742ff86563e7a177c65906520ebca9396cd26ae2ca4bd542afad4659fc11197bd11890a1e11a8c3084a7155c97d84c30c5908361da83af041908fe1d797bc846b0ca41d7952726ae1042119c1eb046a22da118c3b70cae2092116c41b08261e12095cbb50012002c1168227044a19843db871b02562d3a116ca450c964b2c113822d046200ac60681eb0766588c445855102fa5a12118c22d044e00ac004865f0f6e002c118811f0e362432118c7fd03d65fdcbf293470b4108be005801e845b34ec0058227005630c411281eb02f1089e00580092dba007a110c01f156e5644512421f896e130c2bb4219853241720ebc65f0f6e1dbc1648ab9191e56e451441c781425c220d0c7e110ad063e2688452831715bc3a583c10cfd05f625b84b50d0104eeade88d08273014c1574137931656b44d5411d98322fc460f830317f904665598abf135612244c5404180823252063d69b19b101665f58bfd17f21eac0fe40418a2a323200bc4dd08c9002e00b80c70646063c08c9413002e046432a80c706460104326811d00b2201c09d800b2da2062442b83bf043e0884112976b0ad9002e32680c7002e046432a8323023a010402c88070c8e04e400583f909ee521c09b82272a2e05f4295837508a105f632a8c3f11b25b8c06b868f014206d415a95310cfe25442b78526826f031c112864d018e0c8c00b86552be200c402087670ce65b8c0be822f026d05f60638323002e1954b71864d0ce601043b3976f026f5d042f581ad0e96124a02cc00b04a6046408e8233038e005c32a8b0d0c36031c191804102fe153cb71972f061a17c4019870700fa5fdc02c80fb0a01047600b81190caa031cbeb871d0466031c455822d043e010400b85b50b0e11aa063c017084a047200bc0c706fa005a063c0170712583c08c407f8e96125200bc253023a005c6bd837b125e56a200bc0170c9a51d400b8b9d023a031c03f8253002e09ec6b240c7818e19349908016818f094c063800b023a14ac36381c7026d031e08c80170016094c08e83230082075c08f94390c362c3406397410a9e062c0be89150e0e016402884dd09265fdc22f81cf151e07bc07d860705121a0418483a115e20f446dd81a083af094c08c811d002e5f5c38e8d391156) (q (ReplayFast.packedGroup 6 0xdfc126825505be0504b8881951326062c9d781eb29ee015c9a0826312e6064c1b2836b046611a42c586471cfe368c72f88fd1c510b7e128824d06fe08c42ad83cb060201f413193af0be2035c24d82df075e169486e90e921de03b430b880f0ed21c5417e92a105224d6486a430184a20b7c2f883af06fe08c4a058255049a156c98883cb069e0c04011830307ba43bc7f99165255e424c8ed810501ce1ba2181d3af05d90c06a05830107ba424c53f43018be24ebc4fb90e90602207c4ab860d04f23ebc260844e860327dc86e90ef0c2e30ca088c1111a150b7e1bf94f704620b7c179c02305db169487742df86fe53dc12a8231262227dc1928319028e43ba159c37f26222622147c4c31abd095e535825713f109ee137815f049300b400c823a847f0034044808d24ce41bc14b920e8473144c41486c683b7076c3cd42358bce0c2c7b594c5124e28cc11f41bb92e604620aac65703760554bfb42238ee2088a04ac231044202549d7886f26b608d4182832a8443192c1104095a62227dc0a08223168e2bdc65680951b7a1a54432975704f108a6b6683af18ca08e2111c4dd1126179420b898684431964b7e82550b025c920c9c19327ea06ca10ecaf1025e339a10bcb25025e2a22109cdbd0ca60a648694205891a3504246982f186d07f611d827083a3153422f849883174ebc182818b0fbd069e5d085cd172d0686656840b19dd00a60148032831715342f89684830319a4109405780ae08ea0bcc6270929055632b818a826f5fc4c2080d6823702b4a92811b036902a605496b68257556c13a4101816200aa05ed3e7170502c6005807f801201fa04fc811034d01fe113809f017a01fc2f4932123365b2c31c80b107665b8cb3d832f0cf902c62f496cb233610ac41b85e9015a54940da810d016101fe095867300fe040432e852b1e7d04ae113809f00fe163446e8155040904862a985ff2ba5046e08697d2817b089c04f807f02365ca42f480ad06165b04ae482110452087433087b7003e570c08f81b70242061405e84d102ed048600f95c32d922fea08ed7112fa6125a058d7df0286006c058411b80fe1fe411341018cba1ebcac689ec8147042c2b4407f844e027c08080a3015a17a43a9811d023615bc03f91128147089c13d81210a9e15440e8823327ae028c379412190fe07acb4295e9090a134c124411b90fe5a14af484d30fb90406113809f0236040203fc1eb015a06d42f4887f060214c4ae493d705be01fa08dc0ad0bd207acbef96c08203027c11381010a2613749b541019306089a04fc101013e089c28989ef0236047618581eb10fe60a49eb814b2c461cea08dc1eb30524dac0a5855103a2588c1478232813f089c080811b0cca1ed4392801f013e047409583b302423242095cbeb2b46281a08ec30b03d64f5cb1183a1140e2e949ba8bec813f027c08086650f6e1ef434c87b50e4a007c08d950502f21efc3c68227023a0ecc0908cc5026e32fa08ec6650f6e1ef434c87b50e4a54140bc8dd70f7e1e341e58227032a06048c9811d17f22354095411d8b1a04720c0c58d064105e6185822703d64f5cb1183a1174e28249ba8bf4823719943db801f1bae046c5898b152d1a276a08dc09f0202007c33287b72a0a375c3df878d0f7a1a641e58227032a2c8c580885310aa046c0958b1e823754146eb8b05029e2c72080c11b126232a404f811b0cca1efc3c687b50e4a1ef434c87b70eb2040414883cb1af2355c4d581fd0f0e53044c584af03820b1c07482f5272e1c3c0308063119a1cb41d58352825726ac0fe878713160bcc25782ed06d104860c482b32da20e6c67e8645017a2044a79411b844e07ac08d81791a75046e080822706164f5c1d088090cbe1ed43928baf142a4dd4605411986460c32080c1210301027e08d8227063204ac45088e5013e178c448895b12d613b43e78118813f046c113831902562284472858d112206841dc87cf0f92079c03e8b0f147e040433a809f040a144c22a8333083d081632f87b7003e375c58441a18cba0c64450975f0d8e14ac0b092cd175a4a248ca835124864cac12e826524de485c10f900e8257089c18c811b27ae0dbc1a6411b8236088c654411b8236178c18994008237046c113831908f64f5c40482e7053a0f2208dc1a1042d046635887c880b3002c02c40b780465c9a02cc01f00b2008cb6e40598056029c2a1865d016e1b1c004800b00b219943db871b04410166117811b070201641c281190616544c32a871b0cbe08143de87bf0d321e3419e8c2c80b3002c33287b70e36088408c830302360e04095822f061602dc38d865f0f7e1e3402c820587660f9410281cf064d046605b837d02322ad4c038a5a8233046c1c0837b070a0df405b8a5b0cca1edca8286650f7e1e343de8699300e046456e4385ab26166a1bec37b0702046c00580b7111a166c1be437b816e0decace8a5b024a2b6a095c11b02560e021bdc381016e002c1bd811b02572e4c0954381801208bc1c08389070a4c9cad1821513b50e261818385a64e0854541980713b90e0611780b7264e0854542980713bd0df6005837b91322e121b8c02307ed0da616393a0864f32ac0fe431780162e7a10bcb8716de0c0c5af411b8012046a05bc0b706fe008c78041d7ab1a2c1a05bc009016d06064fc8b6f08fe) (ReplayFast.packedGroup 6 0x53cae78137012a02d40f587c703da126406b8a2b0cfe1a0416d82e1001618f48b186c3031a00b400c802f015e119c0838119082e01b208cc23b04ea084c5844107812a153c05a81eb029e126481a87c70cfe18f48b1818d005e137423340b5816a5fdc04a814f0a9e0464af4810709c9046605a97f7012a153c0a790350fba18f48b184dd020d02d6bfb854f016a4f5c33f868105b603fc10640b5afee025427586f2812b04dc2a795cf029e035406580952fee12c4269817d096e046424c40958242032c06a81370a9e573c0a781eb03a2126405a84b1097a12e4bc6809f0aee0a2c13e86810c7a0254a9983db07ba00b47a587ed089204ea09bc54f2b9e053c81a8bb50416066c1428137293214d417984b1024212f425c84632f1a0634bfb8681005a00641ed89f307ba5ef47a5841f027704ec1908307801235ba179c19b206a04dc179419b8a9e40d4b42819b077217c209bc14f026e4c82179c54f029e082c2db828589ea0632105c54f22c614e413e84f326463fb20cdd3d702fa0c420c8d3c3003d05e610882de82ef14a4a8c410786620642067c0cf094e12bc97340cfa5c612a497b40c586b60572055c00b071902968f383cd258900a605280290bc202ac0bb80cf12d605e4062810682f317847ef40cf815600a42f080a502ee0f1406793f706360c1c083849082ef06243eb40ab8bc20294abb809d0a621f5a052c5e1014a02ac29886730c9a0272055c5e1005202946f082850416117c046932f02ee10b405541778bc2041c3148679073102ae05285e1265e10043ed40a58bc219cc04685e10c6e18e43198535014a02ac24a40a58c6e14d43198639011a0294055c4e3020e5b8c97d40a58c6e58b401485e1280a1242014c5e10052594c5ce819b061e02ac15e82b7014a0a0400081070c5902ae05585e10ce6594c5ce819b005205dc14082a905e505de18786390336178415c8397014a186431540ab88be023c18a93f680530cccb9795b50a6a18dc2798177015600a20bbc5e1092a05e40bb81068667002c04e426993ee15f2093c127024a2d2208cc6b30232083631e820c84574d6c115413d80a204340d6813c8273543413485df0dda376c1ff8138865f568c66d432d8062007411d41a7b06a069a195c68f064f153c0bf82e70cfd0c9629586c71e7d0c8ea248b8286433a7c3ad84c486271b343a6946a83c303a40f0401b87260a2c91c801b00622ed420f4305807a217a026c10b009a0c12146c28d2ffe29a2146c5cf05190c36239803710321a8435680e1013257e40ca855b03e10c160058142860711dca2c945e8603384433942f3820e1252176c0232b190b7e00493c285af212450c8032845708ac05342cd8c3a3ef4ae4417785020ae2054c5e909a202a40bb42b389a2232a13dd2bb0b0a459a13acac1020227da09bc54f0bd218dc319853702fe19fc17381370e96029460497f701f60ae2131c53112f5095e25a80d6834f069c5c74213842610c211cc65d004602c41c64011895a16bc42c95fb00220014a0a8428846b02141664233acd2156203fcbe100fe2f52114c32923f2002c02e4217842e2bf20f3c80503ce035a033c10500cd07162c081c5014d088e1de867c844330fc7b480d6840b0414b2441fd8b4a37ea0ddc9310dad01060208c8681d712ac0754193858658da0c5c1b9036a0434570416388960e1a09cc599089d04ae004866081d7039416193b0809703b49ca84cb052211bc025400f8d8a1d0c28584ab001e1c0204ac571031a14da03dcffb153205c40b38f8080bb0dfc02e807b0e9e03ac095822102c602540118139012609a49d7814105d9024e5e6809282730dfc914864b069e09dc13a8ff32ab64964a0793ad0d3e2e0c830943b0271058e1bf89931aa608d204ac37f012904ae1bf80eb06fe4c441fe80231af503ae32b83b705ad01ee02e825500f6097c5e6809301d501ee02e93110c960dfc03d839f028203ac01183fd03d6062c493943b037503ae988837f046235ea03dc25100ba4c441bf839f00f6008c87783fd01d607ac9ad886f12e60caa075c37f2622008c1fe825504a21d74111809304b608a4aac97572b7901ee1bf809526220dfc363852b21d608144fb405d86fe4c44159823104c61d3c02e81411266264c0c593af03d621bc08c83b5032608cc3ef85f108d20144b42939b005a040c1968619097e12ec11d83732d96123c03d8d7b00464814914929707ae4a8a03dd22b257a481c955929924b616ac1f780491e9101761bf82630e9e0acc118855b26220f2c1a7812b00fa01ec1da85f101ae01741ee83010316064c0d9938d020635ec01190ef255e476c8b280eb02c61ba202ec49b06fe1d3c2ad9311275e0bcc1bf83cb13ee432486e90e9058603b402e829105ea1c5c3b5880f21dd01761bf90dd21920ed41a786951b7a09c4aac805d21a901ee095837f04c61d3c159823126220f2ca7b94c500f60c642d2836d18ca45ac6fc90ef05be5f6454a814680f701ec1bf94c506da057c01681fc82570dfc131874f056608c4988812b04f60c2c1ee8301031608e40c9909314fe008c32f825713c50c06131837f0e9e08c498882f3186d09ee131847082570dfc11883cb29ee0db4632827b0256169416fc34f21924384850939921a904ae1bf874f025509ee1bf94c504f60db2131c2b30ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4666419b8902542a0c9c39b077e035a0c6c18d02ee26fc0c6801b12dd06360c6800b128e221c4009373125506360c6817f801619240bf418d937e06349c588eb00160ecc297895f0326211c0c4820729e60e6c33e8001016a37ca0c9c89d01060204488893e831b4e2c4be417f834619ca0bec00b003e05f417680b082fb00ac011958d045d056e7028df70c2a384a0aac1510632213c118403380661becb62414f9bf219ca0a5c3b1073104eeaf780c50c8d01ae470806a80c7018c9b44127938a049c54e812d151904e6381941e826f33a400d8cc2813b048400581a7025a0272098c1370ba604c427f4137826e0dc40a98d04826f173c2e883710263054c4ac409d813a077c67081010ba2334a090c28d14de298c08cc5d31add041e005818a81f30704257887a81c304640d588ce81b3008c33040d5837e0782062c1150189032e32b82228127071404940b583d60d0204fc7f50a45026e01d82a5032500860108bcc812b0ef4194969d2632168a036c02d0b2d01ae9b98ccc805b1c843b996be8043105c3b884df0271006e010854f003628bc1d085210a2600b481a806b0056008cb8c82ff02a901ae04d802108de0254036806b0016006c5e186010a9e30fc81a855b01ae1d2cbfb869301ee27dc8768f6721d216c4c10409b80d6002c2a7802d071a5c64617402180362f0c30090350be2027c81a801b187e2f0c300854f145e139406b8021005a02541c7802b2a6201b4035800b0ab65fdc34980f713ee0e3413490e71ece435486e90e90b620a5404d409f803630fc2a784e5145e195404a838f005a276401595310ffa083c036806b001614cc4fb94431bf1025600d90350dee182c5e1406d80362f0c30090350be2002c00d86f7028101ae00d85290a41008607d80ff2fed006e81a854f00365fdc010806d0c9e58f403586210c4a13bc3f5406b8a9e01b400d97f700d6076a036c01b2fee40d40368657064e17c2036c02100365fdc81a806d05ca17c2036c02100365fdc81a86b5001600b41c6801b2fee13540a5402180365fdc035802d206a153c3cd835902fe1a04005863d0a6a29841c6812100420b8c07c880280d7153c25884b7099d006e81a854f003601ac0f481a922c614e431e8327013e0caa035c01b00160502022c0e10605006e036800b00d610342ba8fd906b2153cb8c8657069e073c81a855b012a06545d8832b03d20abc24d84bd098214e429a8c65035618dc279867300361ae411b829126420a9c05a8047008a112420f80350195011e01181a7013a011c6b740cb8196036406a906f20ea056c81940d9a0063e340ad900a81ab036caa38ff0816b15d41a7855b1b7a036422480b506ba03540118c2e81b311d464b804481ab436c86883231ee102d66de90e921ce0c347b3401b8a9e14d431b867309e62ec4b8c903500364d6c6178991014d02be4f08afd025a2c9200dc54f0a72319432b82af00160d3c2ad801b092617ac14880450046069c64b809d1ade11d4023c12d05190116057804521f64b94976906f008e026a022c0b51b7a42648868045220902d602380cb016a46248c7809b206502d608280b481974c1483d809b261902d628581310f061512057d2d725ba43dc8bb815b25a102760118ce08037153c29c840d0a6a195c157800b1fb20e84193851306b25c640169035013a4cb4166801a813b13cc04e82cd0e060ad204ec40509e617ac20c82d7049a5804108809d17fe53645f1409d803e57440968a1329b2281204ac06b005a07bc07d854f2e320f9c485838e80db1434035d0350a9e01ac29488b480d700b4035802b0a9e002c6b7806d015e05fc04a863d0a6a027453083c305c60e343ad8e9e815f01b4005802d00d640d42fd82e70f861a5c07b88ec812b002c016802b0a9e05fc31e86330a6a458c04e8a612a6654c4aab83c301aa0e3408c962704f63d84595406d801601ac81a854f0cfe1a04036863d0bf617f429a91630d1e02740c6802f1216119a035c09500d6153c33f863d005a458c51581ef03120d0a035c0950a9e19fc31e91632a661a0429a960314c228ac005806b016a00b406c81e901fa03dc078838d04ea36f487490d521ba3d9c84490ed21ca020425082c10396142c3434095816a153c04a80c9019603dc0ed80ae812b00b481a854f020e1fdc17384bd012a0f0a083c10705c605fc31e854f0f36002c016853514c20e34090c02b064235ba083c54f02fe18f48b1802d206a041c06b40b5805a40d407d806d2aae1a5c05a817f040e07ba05ac02d0a9e12f404ac75f03dd01b607d854f0cfe1a0431e82db0a6a12f404a406b805a153cb29806d01f62ed417b806a80db594c016854f00da14e429a863d13b20c9c0bf8189119e181a036c54f00da1e6c016868102fe18f48b1802b1ade2984005838d020e02d407b886305c60c8205ac02d0a9e01b4340817f0c7a458c08381190f36002c1c6802b2a6602d42ba80bb11ee0efc509411983561c7a083c0d5119e062446940b5805a153c036879b00160e34340817f0c7a458ca98802b2a66298405a818911a603547ff844e816b233c4fb82691ffe43a486a90dd211243b4872865121c501b6b2984bd00da181a057c00b005a23b204ad0350a9e218c3fb942d22c501b606483270c7a458c2a7963d005a01b40c481ee80db0d0c016d0350a9e) (ReplayFast.packedGroup 6 0x29620e2d5f518ca469a0d8d26f2566002492f818da9461a9c3a0818c83575324ab441a585224b8494081a520da0a6414a920d299249920d2c291115904d6045803f0796129c255853f278e04d421f8c65277a0d2c93f92bf079a477a09ac1a5087e0f2c0d593c7277a12ac8ee849b0a7e319409a919d069e0d840cb91c10f6647320d2c3cb034a10fc0d5c13506c25f8a07dc3cd01f64afa0d2c43f277a129c25581a524fe0f3495f41a587964ef425580fb18ca069409ac1350cce02aa0d2c4ab235249f424d853f069e0d8490d81970f66492a0cbd6ed284103ee1e6829101f622b483240fb85220a6414a920929924972045c03f094e12ac25080c1093614fc04580fb034a4a740cb96f2834b298407c92a681f702e406080fb25be3cb40d240fb81f64ba479a81a58b7216cc00a419d86be0d9c18f40fb81f64a740cbcf2318ca0d2c0b0813390ce057a07dc5a7079601bc2de85b90b6610ec07d803d00ea1a7c35393ad0e8204cc09a827682670d3c099824705e2487209ad443027504ce1a78247247e008c2ed40fb9e2e0052045c29122aa462c8c1917b14c2169c2de914100c64eb434f94a300e310ec8b9406384861bc40fd914f299244ca01fc3cb094e12ac25080b901820a4445c803f00c6460c8bd83fb087620f453091732282169c01e80750d3e4eb412186f103f6453c151913280c70a4445c806f094e12ac25080b90182018c94e92a707f6298421d883d0b4e4a4c74f803d00ea1a7c9d682430de207e419b925480c7129c25584a1093614fc133807100c6022a07cca61086e3cb4017948902b9037630780c58b4e00242ed406398ca073c133800b05b60a4445c93b527ea05840af806301e606c41c1802f02de40e44ea883b003e008cac681c51581022e16d8291117212ac250849b047e482c06b80f320d60a5c0c3926280e3099c16d8291117201c48f0823f107101c645c80c505b64ed40b0815f01f60d8c08b8e6b28da2cfa031d3f518ca05840af90ff1c0a0d2c433403f85220f2c45c84a1255a098491d80b9018200fc1a78267242a00ec4159636807f128414888b909564ba425392f9255a126c1fd87a70155000e07c81c1033a037403986a50dd6078c2b0869f0e5a4f3401f807107961a8c3d4829100be065c099949700c6022c09a81d11c9a000c9ab81a480071cb41678003075a06ac71341d18e5a22e472882611d560b3c00183ad03aa06ae1a79532826b070406e819d0f5201cc34f803f00e20f2c35286eb03c6158407c81970266525c03182911dea22e4767408b852204d445c808b1de904d675c82cb104e0eb413f84ab069e07e40ff8ed92a920692045c29111723b0c14b82671d1d018e9e68f051dd639540318ecb052e0b2c74c827f04b607fc75a40638102022c79d80ff05aa098475a80630936035a099c081032e03e40ce80730d4a1bac0e080dd03c61a7c36287a9052200fc038813305320a5417593a90a82055c09a81ab03a253241018e552a5e3c4a0e8cebd1c96181471141ab9d0a39243028e1c826b3c1474094c91d7504ce07c81c1033a037403986a50dd6078c2b087a9007e01c41e5829102663bd476788b91e0904ce0e0819d01ba01cc35286eb03c61ea401f8071079e1ce43bc87290e6e1dbc382819701f2158435086ad2c82074c9d1869f0ef64eb436283cb052206ac0e8813303b63c2c45c8f12826702040ce803f020a04d4099945d09f6101c34241db81020a441ab940f05360914a4080c10a961444211840902064f3c0eace45117238ea0e8c6c51da63934a228eb92a620d3c1af82051c4d06ae1488355040a06941308e271da6181472641a59d3a3aac45c8eb481f302040e0819d01ba01cc34f86c50f5200fc03886a30522017c257823501f23d7416882d3079e1ce4394819706aa08140d281ab1d464ef471041ab835607441308eb883a30824a9782611c9906ae1308ed2834b3a7c7768ebb1c9e0824a97418d94c2169c2ed418781924eec144409f8242347441f809f0b9a35ba0bfc9f7004609d20a8d51b02fe063418581510fde0ad20a8c30b2a32061cad9960f02a2097c22584430c060c846b9819f833e49ec30b92b0833f18443099274831b4e0431f931102fe5314185818c830f05fca8d93810c7e4c44a8c95b30796112494b94c5061606348308043030d0636b0786490cde59bc339945b03560ab413882e32cbd061e93c829120c2061c7a5820904be0ad20c3ce9f058619bc38881952cdd05fe98895b306160802095cccd1902131c662408780361b1a042c5ef0ced020e0a080ad2fbd02060408083123e05fc3db8759010e24da041c9b1010625e400d89688107020c004812b0102002c00f958d10c2021442094bb148a530a042c08300120204095932904224f84459938481032614325817f0f6e1c140958081010a061ca6896890ce5061eb2989a68257020c0c3812a810f021c0409502830f241c0418187016206345da8984831b020c05887b70e0a0204042898510c20a7c1088092830f241c11488e282ff04ac041c19f031a1fc4005887502fe061c0cf818d0fe2002c43a808102fe049404181a4833f204c117817f010602040ea8125033e061e370831d2b2105fe420817f12de05fc475817f03a223240c389be83a305fc475817f12de06340bf834f010606240558e4e8347)) (q (ReplayFast.packedGroup 6 0x14444a934b2f221bd2028c2ef00622b349b989ca805f00bc018806d14a100c65168bbd157a01ac657402f8c1e4d6cac08895080a08b4b7383a1199a28b409580d08053040469640198046040200bc017095e12849774017a5d6128c97b4015802a0a5c14c8eb6802b39ec14a8e7c8007129c255849b0a7e000c00a806300e2006400b8029038a03fc16d8802805303fc16d88032551005e312829111720f7c1ec87e304ce0dfc1c59533002e00a431c8f2f1d220e642bc932d0f9a3b1414b8ddc805322e431283d90fc60dfc1c5801707be0264a9991e9236a4e74a1c9100802f54cc1ef80ff0c4a0b6c21f80290c7a0574a1c802f002e477c03991ae80531f74304401980320142013c3e52885005e29b80170a550066255853f0936129c00c843f004e00a431e8363011500a629f849b0956129c00c843f004e0a4401488ad0062014c099813a80a712ac29f84a7003231941a540319ba63afc14a8ed6805310fc9b082e1265a0a249ab803108da3fb401480532c05009e1489273004e5324456821923fd014e04785c6804f49cc14892530baa0a4c02991fe8033071421f927f02be009c00c8103022a045c08991af014a0d8c0b040a59e420a44323936124c20a5483480f5268e236ca3392cf032a4afca3986d90d46528a048c569028101ce9ce90f880a3129c14880911e5e4a140529073011203d4028946722024b1c03991e90fa649ac14981b080e702fc06088a700e5014614880a520e603d47978051289d02961488299052a484ca64926a812302fc0528ee11dee0a4445692b31bba0a6404894c91d21029625584a7034a14fc530849b07f602943228c652ca902962d985b90c8e045c0af409987be4bd42bc956680e312bc255801500c614fc25380a5052222b40388099087e49c483c8297052a48649458267256d026600a806300e20a4429f84af0956129c05288ad254a41c49348295052e066c94140718a7e126c25784ab094e0294038829114c20264017815e813312bc25588ad20e200dc05c80750d421ab40c3849b08ce11bc26e8099032a07c48f3819918ca46ca052d2ff087e033a038c08f00e23d0c21f8f2a811f18f432c808baa665954017815c80e30a449ab807107f6100c2e54071a5ea119a031c015095612bc031808b232d018e00a84a700c6461429f81d080c70054255829100c645f4719915d00e2454c312826725ea578c22286730b4217aa038c2910269018e53080150172030424d82910a7e169c2de8063007201c48a180750d3e4eb4378808f05c24542047c6f10486515c8a84071887e0052031c5b9052210fc84a94bd2062018c8ab829505324544a64913480c7023c14888b905b6189407f87dd099100fe52c834528a5005600184a70956128425780b901820a4400a918b230646448bd8a61007e00f4038403f8b4e16f48a0882b00c5005614880150956128497484a725f20fec79a84af26164ab405c8a61033a20f42d385b90b664b2491d8f3518ca04ec8db834f2732220c93694c92429005614884ab0942126c29f803f002a4a74b7980a5277a319496091b102c20d3c1b08197245e4e6493140a59e4631941a580a5245e0d842dd813a814b08f4bf18160802b00fc25384a10172030421d8015254e4a4c1fd8a61007a20f42d38e9f00ea1a7c9d682430de207ec92a94c92401005621d84a7094202e4060849b01f2169c2dc85b30b7a005479692d5246a04ec01e834f104601d200ac49b0942129c07c84330b6616e4632853f2caa18dc00a403f894e12ac25084af093614fc0524003894e12ac25084af093614fc01f800323220296958877f25de03e41fd8c652caa18f432095ef06c2170a001c03f01f612ac25780a525e64adc253930301720304148843925b600f403a869f275a000c08594bd20f2296490c82992516098492294792c6d000e05284af09564bcc253930307f60f2c148910b031a014c83c800323de03f40fb84dd2d4d063625780a5017212ac979843925b600f403a86a70e824c3c03792190b1e063494582f10526175c2ee92710b4e008caa9418d895e486405c84ab25e610e496d803d00ea1a7c9d684a726064adc0608261248a07ec2df8242814b0f2c25584af01720304148853f278e10fc22292a523ce033c969803d00ea1a7c9d6818d279e029494181ab21fa000c4569070835709849199439069e58dc0cdc26724210636255853f019e12bc00c810b033643f4001907081f700fc2579197095612bc045c43f230100fe03784a709560a4429f803f011603ec0c69157230a06ac8a88295052640c40299134831b063421f9152831b06340e8c43f20110636148843f026b04d48a694c9115a44c414c902e826b0a4414a8293205e014c89840fb811600fc03784a7095604d40c681c501f610fc93940fb852203eca64935704dd071621f929a81f703ec21f85d481f7023c1e593c701ea519c21f80fb23a9063614892a903564164901805380a6066a09ac08b007e129c24d8135031a4a140e2926b011a0b84a3b80fd01ea47a483983cd00064b1c9f89100838b3cbc1488295052641cc0d8d213287e576a0c6c18d1dc5000e0b78002831b12ac25381a505220bc40d888ad256641dc8338009031906c6148806f0956129c0d281ab052a06c2048c09120960a5492f94a30d3e1b540e28bc90216) (q (ReplayFast.packedGroup 6 0x441808a59021638fc0b680a28023003c21f8f3f1b6e05c4c0c84f90422192c3248a31265229da007cd87005619c46db8ee71e3a3ca401e83ed00220c040078e3f04ba033435094a0819b00ac77380e51e5218d431985c71d620fcc7a380cd1d8e512c344834f02060572066c4b70c922c5c3e980871ce605bc53b401180563b9c072864b0c9a097401f81411d62296414881952942040c35086890d5a3b1c04b82a91bc5003e79480cb001e0974758400f82ca00ac77380e52ed21a7c0078f450d8a041400894931e8e515478840cb8c6a18ccbe540c7805637dc1a78361011a37d2051c19114ed024632583f508fa107a046c2c310465282044c6330c9203346bd4051807a00ec743402b80a200ac0068efe80a300ac0468671001a0224325864904c209b41338eb11b6e3b1c6f18e95057626b414b832300a22172022c683018d00ae32586490c9a00ac6c3826104ce09b40658091008a05040bf8df11bea37b46c9803b01c605a403a80cf0d3e4ef49d68dfd2cce0d3c0b040458056361c13680cb0122098432486710c9a06540688d99014631946ca816b055636c408681ad0a565f4c6c889030ab6039c6d3844f1b5e15ec0228c9d093a36b2051cd8704da09840688d9f0056366406580910c6a18cc324864d036606d4b8880a301e636540b58db10a56039c2bd80f10b860a3c16d80d681e3192c324864d28c636a42d68d6f1a1e008c11c815317a1039e6cf864b0c6a18cc324843f09d203f46d440d1832a00ac6c3826d0196024413382610c9618d4319864901a2395c72c80f10146385c0b68e6d0a5603e472380fb01ce39ac21f84e91cce03f62e385ad026235ba07dc10903860e9ca4840f98c9214ac0518e170c9a5c4401d81fb032a19c408681ad2fa6370c4818e651706036c2c7840f0d3e1a8473493ad0d5a098c3a480970af6398c14880ff09d20f64a4640f19bda06cc0b28c651c2d03460158d87019605a40b780d1036631946f340d18056361c065817302d2038c0ca826d0122099c32486710c9a5c440518e3d1c3614aca48869f0d421b5435680d1021a06b4be98dbf120638c42c7945f081e38e4b538e3681a3065432685691c2a040c1d140a38c9a319405140918ce219347398db701a205bc71f830118ca0242065cd8f0c9229dc043864d0c96030e11c8a6a8123042c048402b9b0e0984324802b07be02ac31980c32eb230ba061c6491af600ae130864907be02ac1a7826d039e0ba43258087004603640618eb11b6e1edc3e087930e7a03e42ad80f1278e15c479b8f45019612841c882cf08de0f54015859118dd03e6324832481e329140048f3e81ab192c3248c208053192c32480291a8103460b4826d1b6d033e32586490c9a38fc0bf8de681973bfc061826d2c6e36dc9d6803b0d3e2062061ce9504ce3bfa05fca45053902e6584817d183902a600d8012810b021c042801b0f61021604380850c9e195c5ee40858c9e3554327822f0f6202a404280b51592081c5ff40b591c229da054c64f010a08bc9b98a76810b193c68c407b865a04e2020c1810081017602e938b0036021c69c405d87660174340967b1c1e0f1c31e8633101614d4009405d87665dfc005805d27160ecc03d80b50cfa081c009407b82c2021c53b88ff0a560eccbbf800b07961d1cb3781f1010a05044fb80f100f6425486f8f6d2206072416285b107561cbc351881880af4d9402b8dbc810f004c004865d010e006c35740a7814e5edc05440b7927a28cc91c403181da128401840a9814e035c3e1862b05b219f2031c1bf058a03543758062814f17ec2969482810309544a6404b8102012a052c0810d2102660408686811f02042e4408b81021cc2039c08109c101c604084ca80d7020435f40638102030a029c0810e7d00c604086bc805f02049ca402b98de26e46274021a3d6007a009cd3b005e004c69c864f0cd6193cb52800b003e348c62f8cc302462942009c0210026594c01580b11a4d00ae4bb837f02a900860098021016234a49ad80a70422002c16f8b7c804325b42464013981a00c4031800b0042014c01583bd00261adcaf940539a520064029402180c6008469b4063806201ac053802b077a018caf9406b8056349c00580b716f5014e5be8b2f2b1a34a2018c02b1a6e11e41408013077a178caf985fb062a1b92017c031005e08ac69d8031005e349c1178c0d0202174c0298a450ba632441648cc280a711e414082830b460ef4bbf800b00a64f7c9c2402f805e34ea029c185015100c669d8031005f00bc69c40319a7600c4606822f165a293c02985ed00d63174178802b00463e5a035c0930056018ea64847880a7032c0154051869e0402018cd3b045e00bc0188d3902f2024a018cd3b006234ac4b3848d001201445268bcb1a7619843da87250eee33cc28f8153117e4dd2028cd3b0caa34942e886610f6e29348918cc0806300c40588d3880630dfc32b8845181e174c0eb402f8c9e002c335850d2bae5a94289802f16a631446208bb31436316cb5f96090eda14fc39294b5145500be528864f2d4a08bc0178ccd26e633c2017c64f2d4a00bc117850d02c219ac324860f03ba048c6608bbd195e2fdc01881530a8e3864bcd812b1c7500be005801f0c9e5a94aeb8513001600bc60b8a0f02462fda017d6a50a1a19ac44b802f023e) (ReplayFast.packedGroup 6 0x16c15b80b280b3192c2d3806280ab003c015827300aa003c028804301ca363c03a86a70e8202f432580590b4e1ffc06286131d2e3c7c2c7806392ca176202cc00f00a2010c6c7864b0c9219340d3800900b2184c1638d69217608546c140598c9201541a48d8f001e192403180591b05018e2e6811880b72de4324864b2626008c06685191a1501666c7800f00561924325827900aa014402180e500ea1a7c9e680bd08a212cc31c953900b20b74989802306ba308404f839909d6218a02cc0c91d91015605e8d8c80a302f402a92b31e5e02f402a8db100563b840078e910076528434f874308723c940288d8f07e22beca9b85a701923d0a02acd8f08720144044800d0056023402a80630dba016404880e31cb619dc0328ee480b300ac338800f00b24d1c15b8d8f087202f4077819501ea192c031942700aa02340288089001a18d4319864901ca016c01d94a101761a9437580c304ae3c9c36481d31cce51dc3e984d70b82027a061c64d2fa5016e07284390c9a3a2405d80392fa637c202cc0630dba0154046800f1b1e10e402d809100b23a246e380370175016602d867100560af432594270c92193401d94a10d421ab405d8dd3053250ac0ca814500b2085c70040bb8c96192457d89c10b4e2de428c828c8123003c6c78051011200ac76b8e7d00762704a5685090b4e3894143825880c7363c21c8051011202f4006818e80ab0234007802b00aa11bc23e848b1d163b6c0318dd480ab02340078d8f08720144044800d0056192c04880f50dfe01547908e8b1db6107c01d94a107d61a7c3a1953701be3cca048c64b284e02340078d8f08720144044864d0122051402c92b30ce200ac15e86490c9a3a2c76d8dd51c060a6410b409180b600ac0ca80911d163b6c6ea949127ce50aa048c64b07ea024408780ba811b363c21c80510112023205dd02b017606e2044c6350c660b942e08088811b363c05e8439011a003406180f501ad030e0078d9d005636843248671057a364414c88f8817b003c015867100a202f406184b705ca032c15e82b701ea033c26440db8b1e395a06acd9d0b1e369a067c6330c7219fc34d96a2819701449ab805101860b9425b8609018602f4319867f0c92021c25b800f0c72032c07a869b185d032e04386491682005601580151b9a371c1498dca81930b94a4d40c3817a10fc6c7864b0c6a18cc32485c10cf6051a044c24b04a2002404440bd8ade02de324852a80a3003c028408d9b5236c43248637096212d426b8db30a6a27bc2828cf680ef00ac326807510be01dc02d8e5b02e201a46fb40658056039402d8ed71346141440e8df680c702f4b1d405b8056039406d8dcc80a300ac139404380a2369c0248d9c801f003c6c3825d0c6618d421c85c70c92016c0468d6f012e180c31c84b70c0e5b8c021405b9b0e003c12e86330c6a10e42e38649011a35bc04b8603096e181c173867f0c725b8c17080c9005619c46db8ee71e223b1c02d84f10916378c15c82951681016e2228f3f00563b9c072805b08723ca40488f31094a019432586710c9a13742b9900d016e39cc0ca817300c5025e2138708811b361c007825d0c6618d402d84390b8e024401580870012180c7948f311b6e3b9c7588f47304e1294072878a8087192461985cd01a9004612e8d86801f361c31a863300865f2c6c3800f0086032c324864d04ba00440118d6f01a229640a0810b011900466c38649001e192c12e864d012e010c0658011001a084401586392886033c1e58d6f084e034425b8a59007e0504085810d0522071c6ca8e251c62052c06140979b0e003c02184510022084431a86330c92025c6d4825d0b8e039c6cf40cb8c961924065809c812f025c78a82110c6a18cc324825d0b8e3a94073c0cf018f16b46b740978422192c324864d012e510c065825d013a033c6b780d114b200fc0868291018e071c0a040d19c0216b46fa40cf8c9a192c32481a7013a566a063c3cb001a00ac31c86491ade109c25b814b01863b5c2d68e9a8187192c32480e529461a9c38a82fd0b9a308204bc1490c9219340118a7702ca05a404b808d0281025e3248ded0aea14aa046c023001a192c31a86330c72192412e8a59007e171c1bb810d038e35bc21384b70fed010e008800f1b0e00ac32586490c9a10fc6d88ee11e32039401e94a30d421a9c35687150086382412e8a59007e0504756810b052206541618e3d05ea025c1e58ddd015601a41a787a11cd9010e01e864b0c92193404e85a7008638f40b28a77010e030a021c02b1dc209740b08ead069e0232008c00f001a361c32586490a26114425980cd0022369c0218d9309f2207404e816719a2147c6ca816109ba13ac66c82210341010e0158da10c9618cc31c86490ce2193412e8a59007e05046cf810b021a0a440ca82c31b2a071c0b58d99035e364415c80430e221b6c1e5837701550046066802b0c9605b4063825d14b200fc08582911c4a387c1618010818f03340b9817102da192c32486371bfe379c6f6803d019e1b1c1a48c6502c215cc29b813f018d033e0118160819b192c324864d14ee028e11c89648023004438986a31f06528c0b68e308023039400686330c72192417a82f90796184c055802306ee29dc0b681731c8620b470b400f9b0e084432486710c9a003c21f8db71e7e)))) (q (q (ReplayFast.packedGroup 6 0xc7728f1b1e1e039416294a30d4e1c5417d86f9079607dc738400986be55d4a334003800a183c007802f09da13a401586710c56002421c84d90c6619fc0018f071da2398c78880e5294607c400686a703ee079c38a83cb057e0bea001c0050c1e003c01784e9005605240e6803b007a00fc77080e5058a42ec001808a807f001400784e90c9206ea01dc4390c9206ec78c4009887200ac071800930323b5478c800d02e6519c03c8f0720fa1a9a004c02b00123b8479f800d2946519c353907d1e19002601586710c9a157c0b98305139e333400f86a5032a04bc3758009006e37dc1e683011bfa0034a3340378c9a050201ac00f000a0084002800f0c923d6477b402f801e0014324802f1eb236c2017c0050043192427486c6801f0014015983a801307040f240078c2a3cda002c00f000a00246c786171b150016015800704ee0014324864d003e00ac0078d7f30660024003864b00420b0c01783cb06fe0f9417d807f07421c4c351949100ea00e401e833b0e321c941ab93fb1cae37b47329711028200fc08d8702805f002400780071afe001401082c30c92193400f9443069e026c01a802f18fa312450f80d9025a5b8201ac64b0c9a395c739802313ca37b4b88803f0522020c7f287031cc900be326801f005e021c1208cec805f192453b81dd1ab234f400d8d7c804300acc198ea91cb200bc01080750d3e1a9c36287150df23a84324864d003e510c1a7835f1c3e05a43d2815914ee28dc28b959c805f396401583cb07ca60f401080750d4e1aa438a876b05f654d436580c11d663abc26686190cf2156ca7540218c96193401a8039007a00dc01d8df51d4a372473c8143028204f401f8905284d0016015800f1afe60cc00480070c961924326804300420f2c1bf83db00fe014414880051d420b1417d87130d462e0c03a8039005d0016325864d05860bec38986a3279652445c18075000a00e40238df11bfa09241a8815d1bcd0146015983305fa1c4c35193cb170601d40028039005e011c6fe835102c2379a023c64d028250e40d78dbf0e923742017c64d1b9201a46fa40218056001c1398043000e192c0108eb1005e0a44a21803f004627946fa402f8086001c0108eb1001e00ac6bf98330c9a510c01189e51bea05040ca81af1b9200dcaa38b828043010c015800f1afe60cc00482c300420be438986a3279600bc2814021808619343258291049200840238a5913ca3602023c64b010e01646b540218c9a007c10893c30c9619246b4864d0041010e015800704ed00be1a79442803b08e46b5401180020ada004c02b1b09001e003800f0056192c324864d00223b7479b81a7001200bc028801d042a0a4c6b48ec105e24c4c1bf8c6c803b00ac007801d3066001c325864900223cdc017805129221a9c38a825d1dba19c43268043057a0adc98989a1008e3c247029435028206bc735402f801e3bcc008c02b003a001c31c86710c9a004401780550522015c989932b069e0dfc4d083610732016c7738e951e2238fc14c81c91bc604f40708301068e019a02dc02b0c9619243268009008e048402d8e251bee05a40a081a91cb5016e32586490c9a185c6b48c7d2c9a3a0c6f883cd028206a472b405780ae360c01580090c92192c32681a7042a35a430b8d8480af00ac7738e9505263b1a02ac02f002200ac007801d3066001c338805507960dfc98982b700863b9c74a8ec700760b04c1694470e250156017801100560074003864b0c9219c43268055262626841b080570012010c0238121057a018c30b805b18fa37c474183cd1ea606bc72b4063805637dc7128f53035e05a472d405b8076185c85d82c51b11015e015800f3066017c7738e951e2238fc01d82c5039201cc7a396031e62127404540558056001c3388011056e010c7738ec7003a087c74a40438c9619240048b3a805f00440158278803b007412e8da2803b001c6db80090c92192c0158da1001e36bc30b8d69136619340d380ed0ce209e46ce80d52c9a085415e82b70dfe4c4c6d689a106c212746d28d95058a072401740079b1e00ac6c285a7001e007400386130c2e3ce42de800f1e46113c015983300a200eca4894ad0d423cb435684bd0dfe3764b1d846f29c5001e00e85a7001e010c163805504ba016c01598330b4e1e7c39a87430d5201d4a48800700a23a5c3b185bd1d11015602182c70b4e00740078ef3018a3c0c3cf87350b7a1d0c3548ef11032001c3b140438b4e0074007824f04aa193400f802b3066192c021805100aa09e4062878f0e6a1c4c35482f910322e0c148803900ad015601598330c92015402dc5db0bae0166326823880ab1e3c38982fb079602aa028ce8d04ba3bca021c03b294242ec3538215133d007612a800f1b5e185c2d3864b003a010c0438d6b0162510c6d140439b62003c6d786170056192c32486710c9a176c6b4879f0e86368c12e8d9d01aa593421d82bd1b521bfc97e8dac803b19241a4400f8056192c324800f1b1e02f4028801d1b4236c406a827300861ffc6dc861310fa35a2021c00f0056363c028801d1b420354139864b0c9200246b48613019236e200ec0bd1b1e0144228800f008600ac02a8ee11cfa3b542c780770d4e1d0413c827300b200ac73e858f0966192c324867114c210dc0228edb003a1374275840f1b9a) (q (ReplayFast.packedGroup 6 0x2dc2ad8571003a048400c80210c26005400b8e64804300ac32586491c4a3b5c09885a91add005600c8003002a38a47198e3904ca21dc70f40158c92192c090809d026200546b785a91e290076000802b1e8e38fc7738f371e5239cc03081bd058e1b04076849f0ed601aa00cc001000600ac7748f391c863c0c73b8f2b01da127c0de8265292a3aca00bc0031cd6399c72f849f07da16a413580db0f3100560308613058e000c32680e9037a02947918e010946012c08381408023110c0014009800600242258003001238f479e84411e7e00047a18f2505420042004c009002a000401580030892110c78a8f291dae3cac7198f271e46005c30982c700c2072c076807108ee012c6e940158012000401586710c5a18cc33d86371e863b8471e8f3d1e6a3c9416384af00c2072c01886150f0234fc29a8a610b4e17ca004c00108420a840048f431c7a3cf479f80118a1616a468740098c9214ac00184490af6002421080010542000c3248265012e35bc68786630f7e1b4400e8e3f0a163d12004c00100563c0c7148efb1de63bfc7778ecd058e072c07680a48003000c6c3826b000600240158671089618c4000864b0c92361c31a84490c66110c293809d1b1d00260008009000600ac32586490ce2193400a80190042110421e8e951e3a13e45b68cd9042a1b1c592807d002215da010c0010032207400a8009000600ac32586490ce2193453b851916da336403e8e95006a085400880ae80333cfc00ac0091b0e000c00c802104ca0052010c0191b0e000c31a863306ea0094000864b0c92008404e4025800200646c3802b0c9618d431986490ce218c401285c7013900961328002803300040048003088210f40078025005619c4318864909f200646758e7d0c2e3a32012c02b0ce218c40048ed51e2e185c4f240198c96192427c858f19b1003e01586710c62192c3248ee100323a42000c0091b0e000c015864b0c9219c40008265001e3b847488f3f002a110421e863100333cd478c86170b1e35a200acead1e7e18d431986491e4a171c063400f8002361c00a864d00062b84086804d04ca00ac22584430892003c78e8ee71d2a3cdc7588e3f1ca63ca402480ed058607ec1f6849f16b5003e324852b0c6a00246c380010c66000c22584490886149c338801502c619343258649034e2de4026814114ee003c00e91230d9d003e007857a802b000c6c38265001218d431986490ce20c04704844b0886112429380d11add0006289800300561924338864d004a0af400c8141031601f436388f9002a1f4c0008576803319c40158025057a192400c88f8804b19240048a770c9600940138029005e37c42c78110805f000c28986490c9a0504034804d001e15e43634029800619c4326830100d20134739816b1c7d009600186490ce219342238025060201a40fa4027800619346ff8069009a39940b58e30804b000c6c382650a260024015864b0c6a18cc32486710c9a111c21e86310b8e027c6b7857f00d2034200cc02b1be237dc14c8dbc8013361c00481cf1b1e021c001806f0c96193411c801919b629ac5c8812d043605ea00ec0030892000c0e7806f0056192c31a86330c9219c422584430c62149c04e817b02410066325864d01450026043864d0012006408f85a50366319400740198032361c00e80371c12192c32680a3003a00dc3388300803b002400182331b0e00ac338800f004e008c0268300803300246c380030c9a112c00c814115c2042c0074019805619c431880870c9619346fb8e050602185c00e400f9b0e000c01586330c7208cc7dc8026801319240078025003214ac04380030c92193431b818b001206b429b86c71e7e008c0144019801e19242958025023e06cc0078d870032047c001864b0882111c01a8023020254cc3418e3d0d9239b479e8f190a16055c2558312804b003c0018037004a112c2208009005e00d67a28f3f1e52141440e402f8c961924326817e804b003c324852b1b0e003c00c40098012382200cc0090056192c3388ee11e6a15743188f3f0c2e01646a3400f800615ec22585788013192436340058a76004a001c005005660ec0018005005618cc338863709da13a405382528007003c00286491eb2001400780210012000c007800509be00d4017805f0056192c3268f3d1dc23c3479280e5058a073425580530d3e114479f942701d601d404c8ead0072142cbe994251bcd0026002800f09d21364276802b0c9219c400c8f3f004a002200cc00f00760012004c7f70c55000e0078005005619c4315800300120b9c01e8019303100f626f84e90c96192401d8f3f1e8a38fc02280410a0e102c4f78cba807700ac338862b05ce006600687c88013003c002800900423c32004c005001e10e400480211e310026002800f005e10e400180090c6619fc26f84e90c96192400c8f3f1c7e141c0228041081632f200cc005001e00bc21c80030012137c274802b0c96192401d8e251dc2141c02280410816006465d403b805e00f4002800f087200240e686330cfe18dc26f860f0c96193407282c529463f9404586a70522129c3a080dd00f6298474585350b1e34b2004c6330cfe13a426f860f0056192c3248ee51e7a3c6c78782c5008a3f940be81a0800700140158671001e18ac21c84e909da00d4017860f0012) (ReplayFast.packedGroup 5 0xe62009c51d0a323332008c189002500360a081fc801314340004003801605049ef8c611bdd00060018d7b0152000c0008c790016007c00b8af11aaa0034617801100110036001800b003e005c5788d55000231e45c980099a3202d45ee40018032006c19483bd07320204004801b000200641de8329072e0a0418440098006000400b8af1015235540ec83cb0016007c10e80088003005c00c801b077a195caf996ed001a000200dc0030016007c5ee801715e202a46aa80b51a3100660018c2e802f000c61780130006346400d8d550312002c00f8017036e047cb5a8ce6802f000c4d6801b044a001c007869d0032062400b81af2e8900660c489c3036a00cc05082ad0252064a00bc05d056206d2001c0030126084416f80188007006400b80028033021c18b40178202021c00c8017195203643db8793004656aa00cc08719d1005e1178335020203643db80170bd200640569729003a008408f95c304220de430e8281004a57f448286970566117c0094025830a062408e4021aa02004a00ec0871861006600c810101b21edc47a822e8033021c11783350b49005e00b858d0171005e05f8226802b1f2c009400180020252008c001067d003e0008788801b0004b134009803e35dc5a0973918f1001e00086728007021c1978a6a8003000c003800108820a8401586710c56002432483490306025c1328f031d9a184c77f4007801a002428986490c9a001c0a09729089a003c21a801703ea1a3c363400f801a00242898007089a1934b8886490d8e518c2bb40078006000401586490ce218b4004834902b65a1c28986c70aee01f4006864b089a12fc06b8017013a3d1c0038ee6801b000c000843d054200ac338862b088e002432483490306025c132819f1dfd0026000802b0ce218ac00480010006192c31a86330c92003479f804d1dee382413285c301390036001800f04d60032007c0010006110c150864b0c9219c477f809d009a053a006c00308861124000800f001a3d1a007c0010006110c1508449089600ac3258649013a0994026809702b637c435d8dfe801b000c7948f1d1d2a09941eb8eb08013000401586710c56004471e802b1dc200047a1864b0c923cfc30980091e4a0a842d48d6f026224ea004c00900220054736800301ee192479f800d00de192c21e84bf0882035c00b809d02423bdc0bd826b0da656640074017800218d43199804802b00040088f4300563b8479f86131c7a01841638003037a005421e84411e323cd4251808f08ee012c6ee40159e7e00047a186491e4a0a842d483068023002400080030056192c3248671002218ac150844b0892))) (q (ReplayFast.packedGroup 3 0x49c0068ba68033000c096801b0152002c00e81dd024a047c0048161004200640a68aba804300345fd4003804202a400c8002804300042898021023e002c00f958514690086507800d815200440104003801a000a010c00d2e890006aeb8000803700346244019801a07ca007c01107350036000838b0016003c006960f0001003e000938b0002054400c804f001d006600d8c0b180208bc5078019175d003e010951b001e21bcae6402180220f8c1f482d90041003e00083e307d20b640bb800f00430004286960f079100760d1801e80374c4400040198002054ca8c8513025a448c367872702ea52dc1ab40178022) (q (ReplayFast.packedGroup 2 0x36001801f025a00045e28cbd0b4a047c9ba8c010742001c002c017001e004432281b72ae20012001c22f0006003428c80011a3500360018001197a04dc0094003800233a40168338800300042898003001a08bc00c958500350066054801900da333200cc08501a5003611780030016047c004812d0032) (ReplayFast.packedGroup 1 0x229e40058009003e000c00085a5001a000c0968001023e1ca460087390036001c00a94cb0009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35328 : (runProg 6 (evenMask 217) (s35328,get4 s35328 0) p35328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h79 h84 h94 h100 h106 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s35328 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4019 u45 45) u76 76),Z6866,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4809 u53 53) u76 76) u117 117),(R Z7526 u28 28),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5550 u29 29) u63 63) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2869,Z6142,Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4278 u107 107),Z7039,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z4921,Z7714,Z1051⟩,⟨Z1954,(R (R Z5709 u45 45) u106 106),Z1954,Z1954⟩,⟨(R (R Z3261 u125 125) u128 128),(R u61 (R Z6363 u28 28) 61),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z386,Z4450,Z7159,Z386⟩,⟨Z1210,(R Z5212 u106 106),(R Z7838 u116 116),Z1210⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z5800 u107 107),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3521,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z4674,Z7277,(R (R Z623 u29 29) u45 45)⟩,⟨Z1427,Z5398,Z1427,Z1427⟩,⟨(R u121 Z2535 121),(R u61 Z5883 61),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,Z6755,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4048 u63 63) u76 76),Z6896,(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z4836 u76 76),(R Z7589 u28 28),(R u84 Z894 84)⟩,⟨Z1765,(R Z5575 u29 29),Z1765,Z1765⟩,⟨Z2907,(R u61 Z6183 61),Z2907,Z2907⟩⟩,⟨⟨Z287,(R Z4310 u63 63),(R Z7058 u28 28),Z287⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4969 u29 29) u106 106),(R Z7751 u28 28),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5744,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3352,Z6414,Z3352,Z3352⟩⟩,⟨⟨Z444,Z4544,Z7198,Z444⟩,⟨(R u121 Z1265 121),(R (R (R Z5273 u53 53) u106 106) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,(R (R Z5816 u63 63) u107 107),Z2254,Z2254⟩,⟨Z3569,Z6630,Z3569,Z3569⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4706 u63 63),(R Z7310 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,Z5415,Z1553,Z1553⟩,⟨(R Z2610 u116 116),Z5986,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3795,Z6780,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4107 u53 53) u117 117),Z6938,(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R (R Z4870 u76 76) u107 107),Z7627,(R Z938 u20 20)⟩,⟨(R u100 Z1851 100),(R (R Z5609 u45 45) u106 106),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2961 121),(R (R u61 Z6227 61) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4356 u53 53) u117 117),Z7084,(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5015 u106 106),Z7777,(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R (R Z5762 u45 45) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3413,Z6474,Z3413,Z3413⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4584 u106 106),Z7222,(R (R Z489 u76 76) u106 106)⟩,⟨Z1317,(R (R Z5308 u53 53) u117 117),Z1317,Z1317⟩,⟨Z2406,(R (R Z5837 u45 45) u63 63),Z2406,Z2406⟩,⟨Z3633,(R (R u61 Z6695 61) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z714 7),(R Z4732 u63 63),Z7416,(R u7 Z714 7)⟩,⟨Z1597,(R (R (R Z5469 u53 53) u106 106) u117 117),Z1597,Z1597⟩,⟨(R Z2660 u116 116),(R u61 Z6039 61),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3864,Z6807,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4239 u53 53) u117 117),(R (R Z6999 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z4888 u63 63) u76 76),Z7667,(R u84 Z1001 84)⟩,⟨Z1902,(R (R Z5634 u53 53) u117 117),Z1902,Z1902⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R u61 (R Z6311 u28 28) 61),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4406 u29 29) u53 53) u117 117),(R Z7128 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5041 u63 63),Z7819,(R u71 Z1171 71)⟩,⟨(R u100 Z2069 100),(R Z5781 u106 106),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3454,Z6518,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4616 u107 107),(R Z7253 u28 28),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1375,(R (R Z5373 u106 106) u107 107),Z1375,Z1375⟩,⟨Z2463,(R Z5856 u63 63),Z2463,Z2463⟩,⟨Z3679,Z6732,Z3679,Z3679⟩⟩,⟨⟨Z779,(R Z4782 u76 76),Z7469,Z779⟩,⟨(R (R Z1654 u94 94) u128 128),Z5506,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2812 126),Z6090,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z3982 u76 76),Z6832,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4026 u76 76),Z6871,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4816 u29 29) u76 76) u106 106),Z7532,(R u65 Z849 65)⟩,⟨Z1720,(R (R Z5557 u29 29) u107 107),Z1720,Z1720⟩,⟨(R Z2875 u117 117),Z6154,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4284 u45 45),(R Z7043 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),Z4935,(R Z7728 u116 116),(R Z1072 u117 117)⟩,⟨Z1962,(R Z5718 u107 107),Z1962,Z1962⟩,⟨Z3319,Z6374,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4456 u53 53) u117 117),(R Z7168 u116 116),(R u1 Z398 1)⟩,⟨Z1217,(R (R (R Z5231 u29 29) u53 53) u117 117),(R Z7844 u116 116),Z1217⟩,⟨Z2198,(R Z5804 u107 107),Z2198,Z2198⟩,⟨Z3531,Z6582,Z3531,Z3531⟩⟩,⟨⟨Z635,Z4686,(R Z7281 u116 116),Z635⟩,⟨(R u84 Z1435 84),Z5403,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2548 121),(R u61 Z5919 61),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3760,Z6760,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4062,Z6904,(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R (R Z4858 u63 63) u76 76),(R (R Z7595 u28 28) u116 116),(R u84 Z902 84)⟩,⟨(R Z1788 u36 36),(R Z5579 u29 29),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6194 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z291,Z4318,Z7064,Z291⟩,⟨Z1108,Z4986,(R Z7755 u28 28),Z1108⟩,⟨(R u7 Z1993 7),(R (R (R Z5749 u53 53) u63 63) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3359,Z6430,Z3359,Z3359⟩⟩,⟨⟨Z454,(R (R Z4558 u45 45) u106 106),Z7202,Z454⟩,⟨(R u121 Z1274 121),(R (R (R Z5281 u53 53) u107 107) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2285 100),(R Z5825 u45 45),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3575,(R Z6646 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z679,(R (R Z4714 u53 53) u117 117),Z7346,Z679⟩,⟨(R (R Z1576 u29 29) u63 63),(R Z5424 u29 29),(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨Z2619,Z6002,Z2619,Z2619⟩,⟨Z3824,Z6786,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4118 u63 63),(R Z6944 u116 116),(R u1 Z45 1)⟩,⟨Z943,(R (R Z4874 u76 76) u107 107),Z7631,Z943⟩,⟨(R u100 Z1859 100),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R u61 Z6239 61),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4363,(R Z7097 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5019 u106 106),Z7787,(R u7 Z1141 7)⟩,⟨(R Z2052 u36 36),(R Z5768 u106 106),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3427,Z6490,Z3427,Z3427⟩⟩,⟨⟨Z493,(R Z4594 u107 107),Z7227,Z493⟩,⟨(R Z1337 u94 94),(R Z5317 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2425 u45 45) u63 63),Z5841,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3647,Z6714,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4742 u76 76) u107 107),Z7420,(R u7 Z722 7)⟩,⟨(R Z1605 u79 79),(R Z5479 u107 107),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2664 u116 116),Z6050,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3881,Z6812,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4252 u63 63),Z7016,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4892 u76 76),Z7672,(R u84 Z1008 84)⟩,⟨(R Z1921 u117 117),(R (R Z5639 u53 53) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6326,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4414 u29 29),(R Z7132 u28 28),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5047 u53 53) u117 117),Z7823,Z1182⟩,⟨(R u100 Z2073 100),(R (R (R (R Z5785 u53 53) u63 63) u106 106) u117 117),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3471,Z6530,Z3471,Z3471⟩⟩,⟨⟨Z551,(R (R (R Z4635 u45 45) u53 53) u117 117),Z7258,Z551⟩,⟨Z1384,(R (R (R Z5378 u53 53) u106 106) u117 117),Z1384,Z1384⟩,⟨(R (R Z2478 u46 46) u64 64),Z5860,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3694,Z6739,Z3694,Z3694⟩⟩,⟨⟨Z799,(R (R Z4790 u76 76) u107 107),Z7475,Z799⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5517 u29 29) u53 53) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2818 126),(R u61 Z6103 61),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3990 u76 76),(R Z6840 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4034 u53 53) u76 76) u117 117),Z6884,(R u1 Z17 1)⟩,⟨Z864,(R (R Z4823 u29 29) u76 76),Z7551,Z864⟩,⟨(R u100 Z1739 100),(R (R (R Z5565 u29 29) u45 45) u63 63),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2884,(R Z6162 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z247,Z4293,Z7047,Z247⟩,⟨Z1076,Z4946,(R (R Z7739 u28 28) u116 116),Z1076⟩,⟨(R Z1971 u110 110),(R (R (R Z5728 u45 45) u53 53) u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3326,Z6386,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R Z4467 u63 63),Z7175,(R u65 Z422 65)⟩,⟨Z1222,Z5245,(R Z7852 u116 116),Z1222⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z5808 u107 107),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3546,(R Z6594 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z649 u79 79),(R Z4691 u63 63),Z7286,(R Z649 u79 79)⟩,⟨Z1485,(R Z5407 u63 63),Z1485,Z1485⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z5954,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,⟨Z3764,Z6765,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4080,Z6913,(R u65 Z33 65)⟩,⟨(R u84 Z906 84),(R (R Z4862 u76 76) u106 106),Z7615,(R u84 Z906 84)⟩,⟨(R u100 Z1792 100),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6202,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z295,(R Z4334 u107 107),Z7071,Z295⟩,⟨Z1118,(R Z4990 u63 63),(R Z7762 u28 28),Z1118⟩,⟨(R u71 Z2007 71),(R (R Z5754 u106 106) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3378,(R Z6442 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z460,(R Z4566 u106 106),Z7208,Z460⟩,⟨(R u121 Z1280 121),(R (R Z5294 u53 53) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,(R Z5829 u45 45),Z2336,Z2336⟩,⟨Z3610,(R Z6666 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4719 u53 53) u63 63) u117 117),Z7378,(R Z700 u110 110)⟩,⟨Z1581,(R Z5433 u106 106),Z1581,Z1581⟩,⟨(R (R Z2634 u49 49) u59 59),Z6014,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,⟨Z3831,(R Z6791 u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4204,Z6964,(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R (R (R (R Z4879 u45 45) u53 53) u76 76) u117 117),(R Z7643 u28 28),(R u84 Z948 84)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5617 u45 45) u107 107),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u121 Z3046 121),(R u61 Z6275 61),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4370 u29 29),(R Z7105 u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5024 u107 107),(R Z7801 u116 116),(R u7 Z1148 7)⟩,⟨(R u100 Z2057 100),(R Z5772 u106 106),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3437,Z6498,Z3437,Z3437⟩⟩,⟨⟨Z500,(R Z4602 u107 107),Z7234,Z500⟩,⟨Z1358,(R Z5337 u29 29),Z1358,Z1358⟩,⟨Z2435,(R Z5846 u63 63),Z2435,Z2435⟩,⟨Z3665,Z6718,Z3665,Z3665⟩⟩,⟨⟨Z764,(R (R (R Z4747 u53 53) u76 76) u117 117),(R Z7444 u28 28),Z764⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2671,Z6066,Z2671,Z2671⟩,⟨(R Z3919 u29 29),(R Z6816 u116 116),(R Z3919 u29 29),(R Z3919 u29 29)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4260 u29 29),Z7021,(R Z162 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4896 u76 76),Z7684,(R (R u84 Z1018 84) u116 116)⟩,⟨Z1925,(R (R Z5643 u53 53) u117 117),Z1925,Z1925⟩,⟨(R u126 Z3204 126),Z6338,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4420 u29 29) u63 63),Z7141,(R u71 Z362 71)⟩,⟨Z1197,(R (R Z5052 u53 53) u117 117),(R Z7828 u116 116),Z1197⟩,⟨Z2080,(R (R Z5789 u45 45) u107 107),Z2080,Z2080⟩,⟨Z3498,(R Z6542 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z561,(R Z4644 u45 45),Z7264,Z561⟩,⟨Z1390,(R Z5383 u107 107),Z1390,Z1390⟩,⟨Z2487,(R (R (R Z5865 u53 53) u63 63) u117 117),Z2487,Z2487⟩,⟨Z3710,(R Z6746 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4794 u76 76),(R Z7491 u28 28),(R (R Z806 u76 76) u79 79)⟩,⟨(R u1 Z1672 1),(R Z5539 u29 29),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2832,Z6114,Z2832,Z2832⟩,⟨(R Z3999 u76 76),(R Z6845 u28 28),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4040 u76 76),Z6889,(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R (R Z4829 u76 76) u107 107),Z7563,(R Z885 u20 20)⟩,⟨(R u100 Z1751 100),(R Z5569 u29 29),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2899 u54 54) u64 64),(R u61 Z6175 61),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z269,(R (R Z4300 u53 53) u117 117),(R Z7051 u116 116),Z269⟩,⟨Z1088,Z4950,(R Z7747 u28 28),Z1088⟩,⟨(R Z1976 u110 110),(R (R Z5739 u53 53) u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3335,(R u61 Z6399 61),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),Z4528,Z7189,(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),(R Z5267 u63 63),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2246,(R (R (R Z5812 u53 53) u107 107) u117 117),Z2246,Z2246⟩,⟨Z3563,Z6614,Z3563,Z3563⟩⟩,⟨⟨Z654,(R (R Z4696 u53 53) u117 117),(R Z7290 u116 116),Z654⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5411 u63 63),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5970,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3782,(R Z6769 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4088 u107 107),Z6927,(R u1 Z37 1)⟩,⟨Z910,(R (R Z4866 u76 76) u106 106),Z7622,Z910⟩,⟨(R u100 Z1845 100),(R (R Z5604 u53 53) u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2953 121),Z6214,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4348,Z7078,(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),(R Z5011 u63 63),(R (R Z7766 u28 28) u116 116),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z5758 u106 106) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3385,(R u61 Z6451 61),Z3385,Z3385⟩⟩,⟨⟨Z472,(R (R (R Z4576 u53 53) u106 106) u117 117),(R Z7217 u28 28),Z472⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5299 u53 53) u117 117),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z5833 u45 45) u53 53) u117 117),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3616,Z6686,Z3616,Z3616⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4726 u63 63),(R Z7393 u116 116),(R (R Z704 u94 94) u110 110)⟩,⟨Z1588,(R (R Z5460 u53 53) u117 117),Z1588,Z1588⟩,⟨Z2656,Z6026,Z2656,Z2656⟩,⟨Z3860,Z6799,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4220 u107 107),Z6988,(R u65 Z70 65)⟩,⟨Z969,(R Z4884 u76 76),(R (R Z7650 u28 28) u116 116),Z969⟩,⟨(R Z1893 u45 45),(R (R Z5624 u63 63) u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z3059 121),Z6298,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z334,(R (R Z4386 u29 29) u107 107),Z7114,Z334⟩,⟨(R u71 Z1163 71),Z5037,(R Z7813 u116 116),(R u71 Z1163 71)⟩,⟨(R u100 Z2062 100),(R Z5777 u106 106),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3445,(R u61 Z6507 61),Z3445,Z3445⟩⟩,⟨⟨Z518,(R Z4610 u107 107),(R Z7248 u28 28),Z518⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5348 u53 53) u117 117),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2453 u79 79) u107 107),Z5850,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3672,Z6725,Z3672,Z3672⟩⟩,⟨⟨Z774,(R Z4768 u76 76),(R Z7450 u28 28),Z774⟩,⟨Z1637,Z5500,Z1637,Z1637⟩,⟨(R (R Z2690 u20 20) u36 36),Z6082,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3967,Z6822,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4270,Z7033,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R (R Z4900 u53 53) u63 63) u76 76) u117 117),(R (R Z7695 u28 28) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5648 u53 53) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3257,Z6350,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z367 71),(R Z4434 u107 107),Z7152,(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),(R Z5198 u106 106),Z7833,(R Z1205 u20 20)⟩,⟨Z2151,(R Z5796 u107 107),Z2151,Z2151⟩,⟨Z3505,(R u61 (R Z6555 u28 28) 61),Z3505,Z3505⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4659 u53 53) u117 117),Z7272,(R Z571 u28 28)⟩,⟨Z1421,(R Z5388 u107 107),Z1421,Z1421⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R (R Z5870 u53 53) u63 63) u117 117),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3719,Z6751,Z3719,Z3719⟩⟩,⟨⟨Z811,(R (R Z4798 u63 63) u76 76),Z7518,Z811⟩,⟨(R u65 Z1695 65),(R (R Z5544 u29 29) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2858,(R Z6130 u28 28),Z2858,Z2858⟩,⟨(R (R Z4012 u76 76) u106 106),Z6850,(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4020 u45 45) u76 76),(R Z6867 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4811 u76 76),(R Z7527 u28 28),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R Z5553 u29 29) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2872 u117 117),Z6146,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4280 u107 107),Z7040,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R Z4927 u106 106),Z7717,Z1054⟩,⟨Z1956,(R Z5710 u106 106),Z1956,Z1956⟩,⟨(R Z3263 u125 125),Z6366,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z387,Z4452,Z7163,Z387⟩,⟨Z1212,(R (R Z5218 u53 53) u117 117),Z7839,Z1212⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5801 u63 63) u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3524,(R Z6566 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4678 u53 53) u117 117),Z7278,(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1429 84),(R (R Z5399 u53 53) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),(R u61 Z5899 61),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3757,Z6756,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4056,Z6897,(R u65 Z26 65)⟩,⟨Z897,(R (R Z4837 u63 63) u76 76),(R Z7590 u28 28),Z897⟩,⟨Z1779,(R (R Z5576 u29 29) u63 63),Z1779,Z1779⟩,⟨Z2908,(R u61 Z6187 61),Z2908,Z2908⟩⟩,⟨⟨Z288,(R Z4312 u63 63),Z7059,Z288⟩,⟨Z1103,(R (R (R Z4975 u29 29) u53 53) u117 117),(R (R Z7752 u28 28) u116 116),Z1103⟩,⟨(R u7 Z1987 7),Z5745,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3353,(R u61 Z6415 61),Z3353,Z3353⟩⟩,⟨⟨Z450,Z4546,Z7199,Z450⟩,⟨(R u121 Z1268 121),(R Z5274 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2255,(R (R (R Z5819 u45 45) u53 53) u117 117),Z2255,Z2255⟩,⟨Z3570,Z6634,Z3570,Z3570⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4708 u63 63),Z7325,(R (R Z676 u30 30) u46 46)⟩,⟨Z1558,(R Z5416 u63 63),Z1558,Z1558⟩,⟨Z2611,(R Z5990 u28 28),Z2611,Z2611⟩,⟨Z3799,Z6782,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4110,Z6939,(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R Z4871 u76 76) u107 107),(R Z7628 u116 116),(R Z940 u20 20)⟩,⟨(R u100 Z1853 100),(R Z5610 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2962 121),Z6230,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4358,Z7089,(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5016 u106 106),Z7779,(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R (R (R (R Z5764 u45 45) u53 53) u106 106) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3415,(R u61 Z6475 61),Z3415,Z3415⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z4586 u63 63) u106 106),Z7223,(R (R Z490 u76 76) u106 106)⟩,⟨Z1322,(R (R (R Z5309 u53 53) u63 63) u117 117),Z1322,Z1322⟩,⟨Z2408,Z5838,Z2408,Z2408⟩,⟨Z3642,Z6698,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z4734 u76 76),Z7417,(R u7 Z716 7)⟩,⟨(R Z1600 u79 79),(R Z5471 u106 106),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2661 u116 116),Z6042,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3866,(R Z6808 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4240 u53 53) u117 117),(R Z7000 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4889 u76 76),Z7668,(R u84 Z1002 84)⟩,⟨Z1908,Z5636,Z1908,Z1908⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6314,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4407 u29 29) u53 53) u117 117),(R Z7129 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R (R Z5043 u53 53) u117 117),Z7820,(R u71 Z1172 71)⟩,⟨Z2070,(R (R Z5782 u63 63) u106 106),Z2070,Z2070⟩,⟨Z3455,(R u61 Z6519 61),Z3455,Z3455⟩⟩,⟨⟨Z547,(R (R Z4618 u63 63) u107 107),(R Z7254 u28 28),Z547⟩,⟨Z1377,(R (R Z5374 u45 45) u106 106),Z1377,Z1377⟩,⟨Z2472,(R (R Z5857 u53 53) u117 117),Z2472,Z2472⟩,⟨Z3689,Z6733,Z3689,Z3689⟩⟩,⟨⟨Z780,(R (R Z4783 u63 63) u76 76),Z7470,Z780⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5511 u29 29) u106 106),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2813 126),(R Z6094 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z3984 u76 76),Z6833,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4028 u76 76),(R Z6872 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4817 u29 29) u76 76) u107 107),Z7547,(R u65 Z854 65)⟩,⟨Z1729,(R (R (R Z5558 u29 29) u63 63) u107 107),Z1729,Z1729⟩,⟨Z2876,(R u61 Z6155 61),Z2876,Z2876⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4286,Z7044,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u117 117),(R Z4936 u63 63),Z7729,(R Z1073 u117 117)⟩,⟨Z1963,(R (R (R Z5721 u53 53) u107 107) u117 117),Z1963,Z1963⟩,⟨Z3320,Z6378,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z415 65),Z4462,Z7169,(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),(R Z5233 u29 29),Z7845,(R u84 Z1219 84)⟩,⟨Z2207,(R Z5805 u107 107),Z2207,Z2207⟩,⟨Z3533,(R u61 Z6583 61),Z3533,Z3533⟩⟩,⟨⟨Z644,Z4688,Z7283,Z644⟩,⟨(R u84 Z1438 84),(R (R Z5404 u53 53) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2556 u117 117),(R u61 Z5935 61),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3761,Z6761,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4064,Z6905,(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R (R (R Z4859 u76 76) u106 106) u107 107),(R Z7596 u28 28),(R u84 Z903 84)⟩,⟨(R Z1789 u36 36),(R (R Z5580 u29 29) u63 63),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2926 u116 116) u128 128),(R u61 (R Z6195 u28 28) 61),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z292,Z4320,Z7068,Z292⟩,⟨Z1109,(R (R Z4987 u53 53) u117 117),(R Z7758 u28 28),Z1109⟩,⟨(R u7 Z1995 7),Z5750,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3372,(R u61 Z6431 61),Z3372,Z3372⟩⟩,⟨⟨Z455,(R (R Z4559 u45 45) u106 106),Z7203,Z455⟩,⟨(R u121 Z1276 121),(R Z5283 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5826 u45 45),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3579,Z6650,Z3579,Z3579⟩⟩,⟨⟨Z680,(R (R Z4715 u53 53) u117 117),(R Z7358 u28 28),Z680⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5425 u29 29),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2620,(R u61 Z6003 61),Z2620,Z2620⟩,⟨Z3828,Z6787,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4120 u63 63),Z6955,(R u65 Z62 65)⟩,⟨(R u84 Z944 84),(R (R (R Z4875 u63 63) u76 76) u107 107),Z7636,(R u84 Z944 84)⟩,⟨(R u100 Z1862 100),(R Z5614 u106 106),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R u61 Z6247 61),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4364,Z7100,(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5020 u63 63) u106 106),Z7791,(R u7 Z1143 7)⟩,⟨(R Z2053 u36 36),(R Z5769 u106 106),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3428,(R u61 Z6491 61),Z3428,Z3428⟩⟩,⟨⟨Z496,(R Z4596 u107 107),(R Z7228 u28 28),Z496⟩,⟨(R Z1339 u94 94),(R (R Z5323 u53 53) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2427 u45 45) u63 63),(R Z5842 u63 63),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3649,Z6715,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4743 u45 45) u76 76),(R Z7424 u28 28),(R u7 Z723 7)⟩,⟨Z1606,(R Z5482 u45 45),Z1606,Z1606⟩,⟨Z2665,Z6054,Z2665,Z2665⟩,⟨(R Z3895 u76 76),Z6813,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4254,Z7017,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z4893 u63 63) u76 76),Z7674,(R u84 Z1010 84)⟩,⟨(R Z1922 u117 117),Z5640,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6330,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4415 u29 29),(R Z7133 u28 28),(R u7 Z343 7)⟩,⟨Z1184,Z5048,Z7824,Z1184⟩,⟨(R u100 Z2074 100),(R Z5786 u106 106),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3472,(R u61 Z6531 61),Z3472,Z3472⟩⟩,⟨⟨Z553,(R (R (R Z4636 u45 45) u53 53) u117 117),Z7261,Z553⟩,⟨Z1385,(R Z5379 u106 106),Z1385,Z1385⟩,⟨(R Z2479 u64 64),(R Z5861 u63 63),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3696,Z6741,Z3696,Z3696⟩⟩,⟨⟨Z800,(R (R Z4791 u45 45) u76 76),Z7483,Z800⟩,⟨Z1659,(R (R Z5532 u29 29) u106 106),Z1659,Z1659⟩,⟨(R Z2821 u117 117),(R u61 Z6107 61),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R (R Z3994 u29 29) u76 76),(R Z6841 u28 28),(R (R Z3994 u29 29) u76 76),(R (R Z3994 u29 29) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4035 u53 53) u76 76) u117 117),Z6885,(R u1 Z18 1)⟩,⟨Z871,(R (R Z4824 u29 29) u76 76),Z7553,Z871⟩,⟨(R u100 Z1741 100),(R Z5566 u29 29),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2885,Z6166,Z2885,Z2885⟩⟩,⟨⟨Z261,Z4294,Z7048,Z261⟩,⟨Z1077,Z4947,(R Z7743 u28 28),Z1077⟩,⟨(R Z1972 u110 110),(R Z5730 u45 45),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3327,(R u61 Z6387 61),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z424 65),(R Z4514 u106 106),Z7179,(R u65 Z424 65)⟩,⟨Z1223,(R Z5258 u106 106),Z1223,Z1223⟩,⟨Z2242,(R Z5809 u107 107),Z2242,Z2242⟩,⟨Z3547,(R u61 Z6599 61),Z3547,Z3547⟩⟩,⟨⟨(R Z651 u79 79),(R Z4692 u63 63),Z7287,(R Z651 u79 79)⟩,⟨Z1487,(R (R Z5408 u53 53) u117 117),Z1487,Z1487⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z5958,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,⟨Z3776,Z6766,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4082 u106 106),(R Z6915 u116 116),(R u65 Z34 65)⟩,⟨Z907,(R (R Z4863 u76 76) u106 106),Z7617,Z907⟩,⟨(R u100 Z1794 100),(R Z5584 u29 29),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2949 121),Z6206,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,(R Z4338 u45 45),(R Z7072 u28 28),Z296⟩,⟨Z1121,(R Z5002 u106 106),(R Z7763 u28 28),Z1121⟩,⟨(R u71 Z2010 71),(R (R Z5755 u106 106) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3380,Z6446,Z3380,Z3380⟩⟩,⟨⟨Z461,(R Z4570 u106 106),Z7210,Z461⟩,⟨Z1282,Z5296,Z1282,Z1282⟩,⟨Z2339,(R Z5830 u45 45),Z2339,Z2339⟩,⟨Z3611,Z6670,Z3611,Z3611⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4721,Z7382,(R (R Z701 u94 94) u110 110)⟩,⟨Z1583,(R Z5435 u45 45),Z1583,Z1583⟩,⟨Z2651,Z6018,Z2651,Z2651⟩,⟨Z3854,Z6794,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4213 u106 106),Z6968,(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R (R Z4880 u45 45) u76 76),(R Z7645 u28 28),(R u84 Z950 84)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5618 u107 107),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u121 Z3048 121),(R Z6286 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4382 u29 29) u106 106),Z7107,(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R Z5028 u63 63) u107 107),Z7802,(R u7 Z1149 7)⟩,⟨Z2058,(R Z5774 u106 106),Z2058,Z2058⟩,⟨Z3439,(R u61 Z6499 61),Z3439,Z3439⟩⟩,⟨⟨Z503,(R Z4604 u107 107),Z7241,Z503⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5344 u45 45),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2441,(R (R Z5847 u53 53) u117 117),Z2441,Z2441⟩,⟨Z3666,Z6719,Z3666,Z3666⟩⟩,⟨⟨Z768,(R Z4748 u76 76),(R Z7445 u28 28),Z768⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5495 u53 53) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2677,Z6074,Z2677,Z2677⟩,⟨(R Z3935 u106 106),Z6817,(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4262,Z7023,(R Z163 u36 36)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4897 u63 63) u76 76),(R Z7690 u28 28),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1928,Z5644,Z1928,Z1928⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z6342 u116 116),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4428,Z7146,(R u71 Z363 71)⟩,⟨Z1202,(R (R (R Z5053 u53 53) u63 63) u117 117),Z7829,Z1202⟩,⟨(R u121 Z2126 121),(R (R Z5790 u45 45) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3500,(R Z6550 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z564,(R (R Z4646 u45 45) u63 63),Z7267,Z564⟩,⟨Z1391,(R Z5384 u107 107),Z1391,Z1391⟩,⟨Z2489,(R Z5867 u63 63),Z2489,Z2489⟩,⟨Z3713,Z6748,Z3713,Z3713⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R (R Z4795 u53 53) u76 76) u117 117),(R Z7502 u28 28),(R (R Z807 u76 76) u79 79)⟩,⟨(R u65 Z1689 65),(R Z5540 u29 29),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2848 u53 53),(R u61 Z6115 61),(R Z2848 u53 53),(R Z2848 u53 53)⟩,⟨(R Z4000 u76 76),(R (R Z6846 u28 28) u116 116),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u76 76),Z6893,(R u65 Z22 65)⟩,⟨(R Z888 u20 20),(R (R Z4830 u45 45) u76 76),Z7581,(R Z888 u20 20)⟩,⟨(R u100 Z1754 100),(R Z5572 u29 29),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6178,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z270,Z4306,Z7053,Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4951 u63 63),(R Z7748 u28 28),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,Z5740,Z1977,Z1977⟩,⟨Z3337,Z6406,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),Z4532,(R Z7192 u28 28),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),(R (R Z5268 u106 106) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2248,(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),Z2248,Z2248⟩,⟨Z3564,Z6618,Z3564,Z3564⟩⟩,⟨⟨Z657,Z4698,Z7295,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5412 u53 53) u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2605,(R u61 Z5971 61),Z2605,Z2605⟩,⟨Z3783,Z6772,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4092 u45 45),Z6928,(R u1 Z38 1)⟩,⟨Z915,(R (R (R Z4867 u63 63) u76 76) u106 106),Z7623,Z915⟩,⟨(R u100 Z1846 100),Z5606,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2955 121),(R u61 Z6215 61),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4350,Z7079,(R u7 Z309 7)⟩,⟨(R Z1127 u94 94),(R (R Z5012 u106 106) u107 107),(R Z7767 u28 28),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z5759 u106 106) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3386,(R u61 (R Z6455 u28 28) 61),Z3386,Z3386⟩⟩,⟨⟨Z483,(R Z4578 u106 106),Z7218,Z483⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5301,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3618,(R u61 Z6687 61),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z707 7),(R Z4728 u63 63),Z7398,(R u7 Z707 7)⟩,⟨Z1590,(R (R Z5464 u106 106) u107 107),Z1590,Z1590⟩,⟨Z2657,Z6030,Z2657,Z2657⟩,⟨Z3861,Z6800,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4230,(R Z6990 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R (R (R Z4885 u53 53) u76 76) u117 117),(R Z7651 u28 28),(R u84 Z997 84)⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z5625 u45 45),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R Z3069 u107 107),Z6306,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4388 u29 29) u107 107),(R Z7116 u116 116),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R (R Z5038 u53 53) u117 117),Z7814,(R u71 Z1165 71)⟩,⟨Z2064,(R (R Z5778 u63 63) u106 106),Z2064,Z2064⟩,⟨Z3446,Z6510,Z3446,Z3446⟩⟩,⟨⟨Z519,(R Z4612 u107 107),(R Z7249 u28 28),Z519⟩,⟨Z1370,(R (R Z5369 u53 53) u117 117),Z1370,Z1370⟩,⟨Z2454,(R Z5852 u63 63),Z2454,Z2454⟩,⟨Z3674,Z6726,Z3674,Z3674⟩⟩,⟨⟨Z775,(R Z4773 u76 76),(R (R Z7451 u28 28) u116 116),Z775⟩,⟨Z1638,(R (R Z5503 u53 53) u117 117),Z1638,Z1638⟩,⟨(R (R Z2691 u20 20) u36 36),(R u61 Z6083 61),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨(R Z3971 u63 63),Z6823,(R Z3971 u63 63),(R Z3971 u63 63)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4272,(R Z7034 u116 116),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1023,(R Z4901 u76 76),(R Z7696 u28 28),Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5649 u53 53) u63 63) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6354,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4436 u107 107),(R Z7156 u116 116),(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),(R (R Z5204 u53 53) u117 117),Z7834,(R Z1207 u20 20)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z5797 u107 107),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3506,(R Z6558 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z572 u28 28),Z4666,Z7273,(R Z572 u28 28)⟩,⟨(R u84 Z1422 84),(R (R (R Z5393 u45 45) u53 53) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R (R Z5871 u53 53) u63 63) u117 117),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3750,Z6752,Z3750,Z3750⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4803 u76 76) u106 106),(R Z7520 u116 116),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5547 u29 29) u53 53) u106 106) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2859,(R u61 (R Z6131 u28 28) 61),Z2859,Z2859⟩,⟨(R (R Z4014 u76 76) u107 107),Z6852,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4022 u76 76),Z6868,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z4813 u29 29) u76 76),(R (R Z7529 u28 28) u116 116),(R u65 Z845 65)⟩,⟨Z1712,(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),Z1712,Z1712⟩,⟨(R Z2873 u117 117),Z6150,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4282 u45 45),Z7041,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,Z4930,Z7719,Z1060⟩,⟨Z1957,(R (R (R Z5713 u53 53) u106 106) u117 117),Z1957,Z1957⟩,⟨Z3317,(R u61 Z6367 61),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4454 u53 53) u117 117),(R Z7165 u116 116),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R (R Z5225 u29 29) u106 106),(R Z7840 u116 116),(R u84 Z1213 84)⟩,⟨Z2194,(R Z5802 u107 107),Z2194,Z2194⟩,⟨Z3528,(R u61 (R Z6567 u28 28) 61),Z3528,Z3528⟩⟩,⟨⟨Z631,(R (R Z4679 u53 53) u117 117),Z7279,Z631⟩,⟨(R u84 Z1431 84),Z5400,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2542 121),(R u61 Z5911 61),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3758,Z6757,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4058,Z6902,(R u65 Z27 65)⟩,⟨Z899,(R (R (R Z4855 u53 53) u76 76) u117 117),(R Z7591 u28 28),Z899⟩,⟨Z1782,(R (R (R Z5577 u29 29) u53 53) u117 117),Z1782,Z1782⟩,⟨Z2914,Z6190,Z2914,Z2914⟩⟩,⟨⟨Z289,(R Z4314 u29 29),Z7061,Z289⟩,⟨Z1105,(R Z4976 u29 29),(R Z7753 u28 28),Z1105⟩,⟨(R u7 Z1990 7),(R (R Z5747 u53 53) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3355,Z6418,Z3355,Z3355⟩⟩,⟨⟨Z452,(R (R Z4554 u106 106) u107 107),(R Z7200 u116 116),Z452⟩,⟨(R u121 Z1270 121),(R Z5275 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2258,(R Z5823 u45 45),Z2258,Z2258⟩,⟨Z3572,Z6638,Z3572,Z3572⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4710 u53 53) u117 117),Z7329,(R (R Z677 u30 30) u46 46)⟩,⟨Z1559,(R Z5420 u29 29),Z1559,Z1559⟩,⟨(R Z2612 u116 116),Z5994,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3800,(R Z6783 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4114,Z6940,(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),Z7629,(R Z941 u20 20)⟩,⟨(R u100 Z1855 100),(R Z5611 u106 106),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2963 121),(R u61 Z6231 61),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4360,Z7090,(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5017 u53 53) u106 106) u117 117),Z7781,(R u7 Z1137 7)⟩,⟨Z2030,(R (R Z5765 u45 45) u106 106),Z2030,Z2030⟩,⟨Z3422,Z6478,Z3422,Z3422⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4590 u45 45) u107 107),Z7224,(R Z491 u106 106)⟩,⟨Z1328,Z5310,Z1328,Z1328⟩,⟨(R (R Z2422 u45 45) u63 63),(R (R Z5839 u53 53) u117 117),(R (R Z2422 u45 45) u63 63),(R (R Z2422 u45 45) u63 63)⟩,⟨Z3644,(R Z6702 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z4736 u76 76),Z7418,(R u7 Z719 7)⟩,⟨(R Z1603 u79 79),(R (R Z5472 u63 63) u106 106),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R Z2662 u116 116),(R u61 Z6043 61),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3868,Z6810,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4246,Z7002,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R (R (R Z4890 u53 53) u76 76) u117 117),Z7669,(R u84 Z1004 84)⟩,⟨Z1919,(R Z5637 u63 63),Z1919,Z1919⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6318,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4408 u29 29) u53 53) u117 117),(R Z7130 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5044,(R Z7821 u116 116),(R u71 Z1174 71)⟩,⟨Z2071,(R (R (R Z5783 u53 53) u106 106) u117 117),Z2071,Z2071⟩,⟨Z3458,Z6522,Z3458,Z3458⟩⟩,⟨⟨Z548,(R Z4624 u45 45),(R (R Z7255 u28 28) u116 116),Z548⟩,⟨Z1378,(R Z5376 u106 106),Z1378,Z1378⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5858 u53 53) u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3690,Z6735,Z3690,Z3690⟩⟩,⟨⟨Z783,(R Z4784 u76 76),Z7471,Z783⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5515 u29 29),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2815 126),(R (R u61 Z6095 61) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3986 u76 76),Z6834,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4030 u76 76),Z6878,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z4820 u29 29) u76 76),Z7548,(R u65 Z856 65)⟩,⟨Z1732,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),Z1732,Z1732⟩,⟨(R Z2877 u117 117),Z6158,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4288,Z7045,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u117 117),Z4937,(R Z7733 u28 28),(R Z1074 u117 117)⟩,⟨Z1966,(R Z5723 u107 107),Z1966,Z1966⟩,⟨Z3321,Z6382,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),Z4464,(R Z7170 u116 116),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R Z5237 u106 106),(R Z7846 u116 116),(R u84 Z1220 84)⟩,⟨(R (R Z2210 u41 41) u59 59),(R (R Z5806 u63 63) u107 107),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3534,Z6586,Z3534,Z3534⟩⟩,⟨⟨(R Z646 u79 79),(R Z4689 u63 63),Z7284,(R Z646 u79 79)⟩,⟨(R Z1443 u76 76),Z5405,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2560,(R u61 Z5939 61),Z2560,Z2560⟩,⟨Z3762,(R Z6762 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4068 u29 29),Z6906,(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R (R (R Z4860 u45 45) u76 76) u106 106),Z7612,(R u84 Z904 84)⟩,⟨(R Z1790 u36 36),(R (R (R Z5581 u29 29) u53 53) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2928 u128 128),Z6198,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z293,Z4328,Z7069,Z293⟩,⟨Z1112,Z4988,(R Z7759 u28 28),Z1112⟩,⟨(R u7 Z1996 7),(R Z5752 u63 63),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3373,Z6434,Z3373,Z3373⟩⟩,⟨⟨Z456,(R Z4562 u106 106),Z7204,Z456⟩,⟨(R u121 Z1277 121),(R (R (R Z5288 u45 45) u53 53) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R (R Z5827 u45 45) u63 63),Z2332,Z2332⟩,⟨Z3606,Z6654,Z3606,Z3606⟩⟩,⟨⟨Z683,(R (R Z4716 u53 53) u117 117),Z7367,Z683⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R (R Z5427 u29 29) u53 53) u117 117),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2623,Z6006,Z2623,Z2623⟩,⟨Z3829,Z6789,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R Z6957 u116 116),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),(R (R Z4877 u45 45) u76 76),Z7639,(R u84 Z945 84)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5615 u106 106),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R u61 Z6251 61),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4365 u63 63),Z7103,(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5021 u45 45) u107 107),(R Z7792 u116 116),(R u7 Z1145 7)⟩,⟨(R Z2055 u36 36),(R (R (R Z5770 u53 53) u106 106) u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3430,(R Z6494 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z497,(R Z4598 u107 107),Z7231,Z497⟩,⟨(R Z1340 u94 94),(R Z5334 u29 29),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2429,(R (R Z5843 u53 53) u117 117),Z2429,Z2429⟩,⟨Z3651,Z6716,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R Z4745 u76 76),Z7427,(R u7 Z725 7)⟩,⟨Z1614,(R (R (R Z5484 u45 45) u53 53) u117 117),Z1614,Z1614⟩,⟨Z2667,Z6058,Z2667,Z2667⟩,⟨Z3899,Z6814,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4256,Z7018,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),(R (R (R Z4894 u53 53) u76 76) u117 117),Z7678,(R u84 Z1013 84)⟩,⟨(R Z1923 u117 117),Z5641,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z3120 u128 128),Z6334,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4416 u29 29),(R Z7134 u28 28),(R u7 Z344 7)⟩,⟨Z1191,(R Z5050 u63 63),(R Z7825 u116 116),Z1191⟩,⟨(R u100 Z2075 100),(R (R Z5787 u63 63) u106 106),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3489,(R u61 (R Z6535 u28 28) 61),Z3489,Z3489⟩⟩,⟨⟨Z555,(R Z4640 u45 45),Z7262,Z555⟩,⟨Z1388,(R Z5380 u106 106),Z1388,Z1388⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5862 u63 63),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3707,Z6744,Z3707,Z3707⟩⟩,⟨⟨Z804,(R Z4792 u76 76),(R Z7484 u116 116),Z804⟩,⟨(R u1 Z1663 1),(R (R Z5533 u29 29) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,Z6110,Z2825,Z2825⟩,⟨(R (R Z3996 u29 29) u76 76),(R Z6843 u28 28),(R (R Z3996 u29 29) u76 76),(R (R Z3996 u29 29) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4036 u53 53) u76 76) u117 117),Z6886,(R u65 Z19 65)⟩,⟨Z882,(R (R (R Z4825 u29 29) u63 63) u76 76),Z7557,Z882⟩,⟨Z1744,(R Z5567 u29 29),Z1744,Z1744⟩,⟨Z2888,Z6170,Z2888,Z2888⟩⟩,⟨⟨Z267,(R (R Z4298 u53 53) u117 117),Z7049,Z267⟩,⟨Z1079,(R (R Z4948 u53 53) u117 117),(R Z7744 u28 28),Z1079⟩,⟨(R Z1974 u110 110),Z5736,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3328,(R Z6394 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R Z4518 u107 107),Z7181,(R u65 Z427 65)⟩,⟨Z1224,(R Z5259 u107 107),Z1224,Z1224⟩,⟨Z2243,(R (R Z5810 u63 63) u107 107),Z2243,Z2243⟩,⟨Z3550,Z6602,Z3550,Z3550⟩⟩,⟨⟨Z652,(R (R Z4694 u53 53) u117 117),(R Z7288 u116 116),Z652⟩,⟨Z1490,Z5409,Z1490,Z1490⟩,⟨(R (R Z2584 u49 49) u58 58),Z5962,(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩,⟨Z3778,Z6767,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,(R Z4084 u106 106),Z6920,Z35⟩,⟨Z908,(R (R (R (R Z4864 u53 53) u76 76) u106 106) u117 117),Z7618,Z908⟩,⟨(R u100 Z1797 100),(R (R Z5585 u29 29) u63 63),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2951 121),(R u61 Z6207 61),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z297,Z4342,Z7075,Z297⟩,⟨(R Z1123 u94 94),Z5005,(R (R Z7764 u28 28) u116 116),(R Z1123 u94 94)⟩,⟨(R u71 Z2012 71),(R (R Z5756 u106 106) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3382,(R u61 Z6447 61),Z3382,Z3382⟩⟩,⟨⟨Z462,(R (R (R Z4574 u53 53) u106 106) u117 117),Z7211,Z462⟩,⟨Z1288,(R Z5297 u63 63),Z1288,Z1288⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5831 u45 45) u63 63),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3613,Z6674,Z3613,Z3613⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4722,Z7384,(R (R Z702 u94 94) u110 110)⟩,⟨Z1584,(R (R Z5439 u53 53) u117 117),Z1584,Z1584⟩,⟨Z2652,(R u61 Z6019 61),Z2652,Z2652⟩,⟨Z3858,Z6795,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4215 u106 106),Z6978,(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4882 u45 45) u63 63) u76 76),(R Z7647 u28 28),(R u84 Z952 84)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R (R Z5621 u53 53) u107 107) u117 117),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u121 Z3055 121),(R u61 Z6291 61),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4383 u29 29) u106 106),(R Z7108 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5032 u45 45) u53 53) u117 117),Z7803,(R u71 Z1158 71)⟩,⟨Z2059,(R (R (R Z5775 u53 53) u106 106) u117 117),Z2059,Z2059⟩,⟨Z3441,Z6502,Z3441,Z3441⟩⟩,⟨⟨Z514,(R (R (R Z4606 u53 53) u107 107) u117 117),Z7243,Z514⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5346,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2449 u79 79) u107 107),(R (R Z5848 u53 53) u117 117),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3668,Z6720,Z3668,Z3668⟩⟩,⟨⟨Z770,(R Z4749 u76 76),(R Z7446 u28 28),Z770⟩,⟨(R (R Z1631 u28 28) u64 64),Z5496,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2688 u20 20),Z6078,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R Z3939 u107 107),Z6818,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4263,(R Z7025 u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z4898 u53 53) u76 76) u117 117),(R Z7692 u28 28),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1931,Z5645,Z1931,Z1931⟩,⟨Z3255,(R (R u61 Z6343 61) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z364 71),(R Z4430 u106 106),Z7147,(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),Z5054,(R Z7830 u116 116),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3501,(R u61 (R Z6551 u28 28) 61),Z3501,Z3501⟩⟩,⟨⟨(R Z569 u28 28),Z4654,Z7269,(R Z569 u28 28)⟩,⟨Z1392,(R (R (R Z5386 u53 53) u107 107) u117 117),Z1392,Z1392⟩,⟨Z2498,(R Z5868 u63 63),Z2498,Z2498⟩,⟨Z3715,Z6749,Z3715,Z3715⟩⟩,⟨⟨(R Z808 u79 79),(R Z4796 u76 76),Z7508,(R Z808 u79 79)⟩,⟨(R u65 Z1692 65),(R (R (R Z5542 u29 29) u106 106) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2856,Z6118,Z2856,Z2856⟩,⟨(R Z4008 u76 76),(R Z6847 u28 28),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u76 76),Z6894,(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R (R (R Z4834 u53 53) u76 76) u117 117),Z7583,(R u84 Z891 84)⟩,⟨Z1757,(R (R (R Z5573 u29 29) u53 53) u117 117),Z1757,Z1757⟩,⟨(R (R Z2902 u54 54) u64 64),(R u61 Z6179 61),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z272,Z4307,Z7055,Z272⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4956 u106 106),(R Z7749 u28 28),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3339,(R u61 Z6407 61),Z3339,Z3339⟩⟩,⟨⟨Z436,Z4534,Z7193,Z436⟩,⟨Z1228,(R (R Z5269 u45 45) u106 106),Z1228,Z1228⟩,⟨Z2249,(R Z5814 u107 107),Z2249,Z2249⟩,⟨Z3566,(R Z6622 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z663,Z4702,Z7300,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5413 u53 53) u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2607 u116 116),Z5974,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3789,Z6773,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,Z6932,(R u1 Z39 1)⟩,⟨Z917,(R (R (R Z4868 u45 45) u76 76) u107 107),Z7624,Z917⟩,⟨(R u100 Z1848 100),(R Z5607 u63 63),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2956 121),Z6218,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4352,(R Z7080 u116 116),(R u7 Z312 7)⟩,⟨(R Z1128 u94 94),(R (R Z5013 u45 45) u106 106),(R (R Z7768 u28 28) u116 116),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),(R (R (R Z5760 u63 63) u106 106) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3388,(R u61 Z6459 61),Z3388,Z3388⟩⟩,⟨⟨(R Z487 u76 76),(R Z4582 u106 106),Z7219,(R Z487 u76 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5305,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),(R Z5835 u45 45),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3619,Z6690,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z710 7),(R Z4730 u63 63),(R Z7401 u28 28),(R u7 Z710 7)⟩,⟨Z1592,(R (R Z5465 u45 45) u106 106),Z1592,Z1592⟩,⟨Z2658,(R u61 Z6031 61),Z2658,Z2658⟩,⟨Z3862,Z6803,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z88,Z4232,(R Z6994 u28 28),Z88⟩,⟨(R u84 Z998 84),(R Z4886 u76 76),Z7653,(R u84 Z998 84)⟩,⟨Z1898,(R Z5626 u45 45),Z1898,Z1898⟩,⟨Z3071,(R u61 Z6307 61),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R Z4396 u29 29),(R Z7118 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5039,(R Z7815 u116 116),(R u71 Z1167 71)⟩,⟨(R u100 Z2067 100),(R (R (R Z5779 u53 53) u106 106) u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3449,Z6514,Z3449,Z3449⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4614 u107 107),(R Z7250 u28 28),(R (R Z540 u76 76) u79 79)⟩,⟨Z1372,Z5370,Z1372,Z1372⟩,⟨Z2459,(R (R Z5853 u53 53) u117 117),Z2459,Z2459⟩,⟨Z3675,Z6728,Z3675,Z3675⟩⟩,⟨⟨Z777,(R (R Z4774 u76 76) u106 106),Z7454,Z777⟩,⟨Z1640,(R (R Z5504 u53 53) u117 117),Z1640,Z1640⟩,⟨(R (R Z2692 u20 20) u36 36),Z6086,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨(R Z3974 u76 76),Z6826,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4274 u106 106),Z7037,(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1044 u29 29),(R (R Z4902 u63 63) u76 76),Z7698,(R Z1044 u29 29)⟩,⟨Z1951,Z5650,Z1951,Z1951⟩,⟨(R (R Z3259 u125 125) u128 128),Z6358,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4440 u45 45),Z7157,(R u71 Z369 71)⟩,⟨(R Z1208 u20 20),Z5206,Z7836,(R Z1208 u20 20)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z5798 u53 53) u107 107) u117 117),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3517,(R u61 (R Z6559 u28 28) 61),Z3517,Z3517⟩⟩,⟨⟨Z599,Z4667,Z7274,Z599⟩,⟨Z1424,(R Z5394 u45 45),Z1424,Z1424⟩,⟨(R Z2505 u128 128),(R Z5872 u63 63),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3753,Z6753,Z3753,Z3753⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4804 u76 76) u107 107),(R Z7522 u28 28),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R (R Z5548 u29 29) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2860,Z6134,Z2860,Z2860⟩,⟨(R (R Z4016 u76 76) u107 107),Z6853,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4024 u76 76),Z6869,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4815 u29 29) u76 76),(R Z7530 u28 28),(R u65 Z847 65)⟩,⟨Z1717,(R (R Z5556 u29 29) u107 107),Z1717,Z1717⟩,⟨(R Z2874 u117 117),(R u61 Z6151 61),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4283 u45 45),Z7042,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R (R Z4933 u53 53) u117 117),Z7723,Z1070⟩,⟨Z1960,(R Z5715 u106 106),Z1960,Z1960⟩,⟨Z3318,Z6370,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4455 u53 53) u117 117),Z7167,(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),(R (R Z5227 u29 29) u45 45),(R Z7842 u116 116),(R u84 Z1215 84)⟩,⟨Z2196,(R (R (R Z5803 u53 53) u107 107) u117 117),Z2196,Z2196⟩,⟨Z3530,Z6570,Z3530,Z3530⟩⟩,⟨⟨Z632,Z4682,Z7280,Z632⟩,⟨Z1433,(R Z5402 u63 63),Z1433,Z1433⟩,⟨(R u121 Z2547 121),(R u61 (R Z5915 u28 28) 61),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3759,Z6758,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4060,Z6903,(R u65 Z28 65)⟩,⟨(R u84 Z901 84),(R Z4857 u76 76),(R Z7594 u28 28),(R u84 Z901 84)⟩,⟨(R Z1787 u36 36),(R Z5578 u29 29),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2920,(R u61 Z6191 61),Z2920,Z2920⟩⟩,⟨⟨Z290,(R Z4316 u29 29),Z7062,Z290⟩,⟨Z1106,(R Z4977 u29 29),(R Z7754 u28 28),Z1106⟩,⟨(R u7 Z1992 7),(R (R Z5748 u53 53) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3357,Z6422,Z3357,Z3357⟩⟩,⟨⟨Z453,(R (R Z4556 u106 106) u107 107),Z7201,Z453⟩,⟨(R u121 Z1271 121),(R (R Z5276 u63 63) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2261,(R (R (R Z5824 u45 45) u53 53) u117 117),Z2261,Z2261⟩,⟨Z3574,Z6642,Z3574,Z3574⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4711 u53 53) u117 117),Z7339,(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1574 u29 29),(R (R Z5421 u29 29) u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2613,Z5998,Z2613,Z2613⟩,⟨Z3823,Z6784,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4115,Z6942,(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R (R Z4873 u76 76) u107 107),(R Z7630 u116 116),(R Z942 u20 20)⟩,⟨(R u100 Z1857 100),(R Z5612 u106 106),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6234,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4362,(R Z7093 u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5018 u106 106),Z7783,(R u7 Z1139 7)⟩,⟨Z2044,(R (R Z5766 u45 45) u106 106),Z2044,Z2044⟩,⟨Z3425,(R Z6486 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R Z4591 u45 45) u107 107),(R Z7225 u116 116),(R (R Z492 u76 76) u106 106)⟩,⟨(R Z1336 u94 94),(R Z5312 u63 63),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2423 u45 45),Z5840,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3645,(R Z6710 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4741 u76 76) u106 106),Z7419,(R u7 Z720 7)⟩,⟨(R Z1604 u79 79),(R (R (R Z5477 u53 53) u107 107) u117 117),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2663 u116 116),Z6046,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3875,Z6811,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,Z7012,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4891 u76 76),(R Z7671 u116 116),(R u84 Z1007 84)⟩,⟨(R Z1920 u117 117),Z5638,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3107,Z6322,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z341 7),(R Z4410 u29 29),(R Z7131 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5046 u63 63),Z7822,(R u71 Z1175 71)⟩,⟨Z2072,(R (R (R Z5784 u53 53) u106 106) u117 117),Z2072,Z2072⟩,⟨Z3469,(R Z6526 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z550,(R Z4628 u45 45),(R Z7256 u28 28),Z550⟩,⟨Z1379,(R Z5377 u106 106),Z1379,Z1379⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z5859 u53 53) u63 63) u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3691,(R Z6738 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z798,(R (R Z4789 u76 76) u106 106),Z7473,Z798⟩,⟨(R Z1657 u128 128),(R Z5516 u29 29),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 Z2816 126),Z6102,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3988 u76 76),(R Z6839 u28 28),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4032 u76 76),(R Z6879 u116 116),(R u1 Z16 1)⟩,⟨Z859,(R (R (R (R Z4822 u29 29) u53 53) u76 76) u117 117),(R Z7550 u116 116),Z859⟩,⟨(R Z1735 u36 36),(R (R Z5564 u29 29) u45 45),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2878,(R u61 Z6159 61),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4290,Z7046,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u117 117),(R Z4944 u45 45),(R Z7734 u28 28),(R Z1075 u117 117)⟩,⟨Z1969,(R (R Z5724 u63 63) u107 107),Z1969,Z1969⟩,⟨Z3322,(R u61 Z6383 61),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z421 65),(R Z4466 u63 63),Z7173,(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R (R Z5243 u53 53) u117 117),(R Z7851 u116 116),(R u84 Z1221 84)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R (R Z5807 u53 53) u107 107) u117 117),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3545,Z6590,Z3545,Z3545⟩⟩,⟨⟨(R Z647 u79 79),(R Z4690 u63 63),(R Z7285 u116 116),(R Z647 u79 79)⟩,⟨Z1484,Z5406,Z1484,Z1484⟩,⟨Z2576,(R (R u61 Z5947 61) u116 116),Z2576,Z2576⟩,⟨Z3763,Z6763,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4072,Z6910,(R u65 Z32 65)⟩,⟨(R u84 Z905 84),(R (R Z4861 u76 76) u106 106),Z7613,(R u84 Z905 84)⟩,⟨Z1791,(R (R (R Z5582 u29 29) u53 53) u117 117),Z1791,Z1791⟩,⟨(R (R Z2929 u116 116) u128 128),(R u61 Z6199 61),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z294,(R Z4330 u106 106),Z7070,Z294⟩,⟨Z1114,Z4989,(R (R Z7761 u28 28) u116 116),Z1114⟩,⟨(R u7 Z1997 7),(R (R (R Z5753 u45 45) u106 106) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3375,Z6438,Z3375,Z3375⟩⟩,⟨⟨Z459,(R Z4564 u106 106),(R Z7205 u28 28),Z459⟩,⟨(R u121 Z1279 121),(R Z5289 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R (R (R Z5828 u45 45) u53 53) u117 117),Z2334,Z2334⟩,⟨Z3609,Z6658,Z3609,Z3609⟩⟩,⟨⟨Z689,(R (R (R Z4718 u53 53) u63 63) u117 117),Z7377,Z689⟩,⟨Z1580,(R (R Z5430 u29 29) u63 63),Z1580,Z1580⟩,⟨Z2632,Z6010,Z2632,Z2632⟩,⟨Z3830,Z6790,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4200 u29 29),(R Z6961 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),(R (R Z4878 u45 45) u76 76),(R Z7641 u116 116),(R u84 Z947 84)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z5616 u63 63) u106 106),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u121 Z3045 121),(R u61 (R Z6255 u28 28) 61),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4366 u63 63),Z7104,(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5022 u107 107),Z7797,(R u7 Z1146 7)⟩,⟨(R Z2056 u36 36),(R Z5771 u106 106),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3433,(R u61 (R Z6495 u28 28) 61),Z3433,Z3433⟩⟩,⟨⟨Z499,(R Z4600 u107 107),Z7233,Z499⟩,⟨Z1341,(R (R (R Z5336 u29 29) u53 53) u117 117),Z1341,Z1341⟩,⟨Z2430,Z5844,Z2430,Z2430⟩,⟨Z3663,Z6717,Z3663,Z3663⟩⟩,⟨⟨Z758,(R Z4746 u76 76),Z7440,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5490 u53 53) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2668,(R u61 (R Z6063 u28 28) 61),Z2668,Z2668⟩,⟨Z3911,Z6815,Z3911,Z3911⟩⟩⟩,⟨⟨⟨Z141,(R Z4258 u29 29),(R Z7020 u116 116),Z141⟩,⟨(R u84 Z1017 84),(R Z4895 u76 76),(R Z7683 u116 116),(R u84 Z1017 84)⟩,⟨Z1924,(R Z5642 u63 63),Z1924,Z1924⟩,⟨(R (R Z3123 u116 116) u128 128),(R u61 Z6335 61),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4418 u29 29) u63 63),(R (R Z7135 u28 28) u116 116),(R u71 Z361 71)⟩,⟨Z1196,(R (R Z5051 u53 53) u117 117),Z7826,Z1196⟩,⟨Z2076,(R (R Z5788 u63 63) u106 106),Z2076,Z2076⟩,⟨Z3491,(R Z6538 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z557,(R Z4643 u45 45),(R Z7263 u116 116),Z557⟩,⟨Z1389,(R (R Z5381 u63 63) u106 106),Z1389,Z1389⟩,⟨Z2485,(R (R Z5864 u53 53) u117 117),Z2485,Z2485⟩,⟨Z3708,Z6745,Z3708,Z3708⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4793 u76 76),Z7485,(R (R Z805 u76 76) u79 79)⟩,⟨(R u1 Z1666 1),(R (R (R Z5538 u29 29) u53 53) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2831,(R u61 Z6111 61),Z2831,Z2831⟩,⟨(R Z3998 u76 76),(R Z6844 u28 28),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4038 u76 76),Z6888,(R u65 Z20 65)⟩,⟨Z884,(R (R Z4828 u76 76) u106 106),(R Z7562 u116 116),Z884⟩,⟨(R u100 Z1750 100),(R (R (R Z5568 u29 29) u53 53) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2897,Z6174,Z2897,Z2897⟩⟩,⟨⟨Z268,(R (R Z4299 u53 53) u117 117),Z7050,Z268⟩,⟨Z1082,Z4949,(R (R Z7746 u28 28) u116 116),Z1082⟩,⟨(R Z1975 u110 110),Z5738,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3333,Z6398,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),(R Z4520 u107 107),Z7185,(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),(R (R Z5264 u53 53) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2245,(R (R (R Z5811 u53 53) u107 107) u117 117),Z2245,Z2245⟩,⟨Z3551,Z6610,Z3551,Z3551⟩⟩,⟨⟨Z653,(R (R Z4695 u53 53) u117 117),Z7289,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),Z5410,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R u61 Z5963 61),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3780,Z6768,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4086 u107 107),Z6925,(R u1 Z36 1)⟩,⟨Z909,(R (R Z4865 u76 76) u106 106),(R Z7621 u116 116),Z909⟩,⟨(R Z1817 u107 107),(R (R Z5586 u29 29) u63 63),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2952 121),Z6210,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z298,Z4346,Z7076,Z298⟩,⟨(R Z1124 u94 94),(R (R Z5008 u53 53) u117 117),(R Z7765 u28 28),(R Z1124 u94 94)⟩,⟨(R u71 Z2013 71),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3384,Z6450,Z3384,Z3384⟩⟩,⟨⟨Z465,(R (R (R Z4575 u53 53) u106 106) u117 117),(R Z7213 u116 116),Z465⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5298,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5832 u45 45) u53 53) u117 117),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3615,(R Z6682 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4724,Z7388,(R (R Z703 u94 94) u110 110)⟩,⟨Z1586,Z5441,Z1586,Z1586⟩,⟨Z2655,(R Z6022 u116 116),Z2655,Z2655⟩,⟨Z3859,(R Z6796 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4218 u107 107),(R Z6980 u116 116),(R u65 Z69 65)⟩,⟨Z958,(R Z4883 u76 76),(R Z7648 u28 28),Z958⟩,⟨Z1871,(R Z5623 u107 107),Z1871,Z1871⟩,⟨(R u121 Z3057 121),Z6294,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4384 u29 29) u106 106),Z7113,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1161 71),Z5036,(R Z7806 u116 116),(R u71 Z1161 71)⟩,⟨(R u100 Z2061 100),(R Z5776 u106 106),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3443,Z6506,Z3443,Z3443⟩⟩,⟨⟨Z515,(R (R (R Z4607 u53 53) u107 107) u117 117),Z7244,Z515⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5347,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2452 u79 79) u107 107),(R (R (R Z5849 u53 53) u63 63) u117 117),(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3670,Z6724,Z3670,Z3670⟩⟩,⟨⟨Z771,(R (R Z4750 u63 63) u76 76),(R Z7449 u28 28),Z771⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5499 u53 53) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2689 u20 20) u36 36),(R u61 Z6079 61),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨(R (R Z3959 u53 53) u117 117),(R Z6819 u28 28),(R (R Z3959 u53 53) u117 117),(R (R Z3959 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4264,(R Z7032 u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z4899 u53 53) u76 76) u117 117),(R Z7693 u28 28),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1937,(R (R Z5647 u53 53) u117 117),Z1937,Z1937⟩,⟨Z3256,Z6346,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z365 71),(R Z4432 u106 106),(R Z7150 u116 116),(R u71 Z365 71)⟩,⟨(R Z1204 u20 20),(R Z5056 u63 63),Z7831,(R Z1204 u20 20)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5794 u45 45) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3503,(R Z6554 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4658 u53 53) u117 117),(R Z7270 u116 116),(R Z570 u28 28)⟩,⟨Z1393,(R Z5387 u107 107),Z1393,Z1393⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z5869 u53 53) u117 117),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3716,Z6750,Z3716,Z3716⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4797 u76 76),(R Z7510 u116 116),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1694 65),(R (R (R Z5543 u29 29) u45 45) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2857,Z6126,Z2857,Z2857⟩,⟨(R (R Z4010 u76 76) u106 106),Z6849,(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4046 u63 63) u76 76),Z6895,(R u65 Z24 65)⟩,⟨(R u84 Z892 84),(R Z4835 u76 76),(R Z7588 u28 28),(R u84 Z892 84)⟩,⟨(R Z1763 u106 106),(R Z5574 u29 29),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6182,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z284,Z4308,Z7056,Z284⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4962 u53 53) u117 117),(R Z7750 u28 28),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R (R Z5743 u53 53) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3351,(R u61 (R Z6411 u28 28) 61),Z3351,Z3351⟩⟩,⟨⟨Z440,(R (R Z4539 u53 53) u117 117),Z7195,Z440⟩,⟨Z1232,(R Z5270 u106 106),Z1232,Z1232⟩,⟨Z2252,(R (R Z5815 u63 63) u107 107),Z2252,Z2252⟩,⟨Z3568,Z6626,Z3568,Z3568⟩⟩,⟨⟨(R Z673 u30 30),Z4704,Z7303,(R Z673 u30 30)⟩,⟨(R Z1499 u125 125),(R (R (R Z5414 u53 53) u63 63) u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2608 u116 116),Z5978,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3793,Z6776,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4102,Z6934,(R u1 Z40 1)⟩,⟨Z935,(R (R Z4869 u76 76) u107 107),(R Z7625 u116 116),Z935⟩,⟨(R u100 Z1849 100),(R (R Z5608 u106 106) u107 107),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2957 121),(R Z6226 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4354 u53 53) u117 117),Z7083,(R u7 Z315 7)⟩,⟨Z1129,(R Z5014 u106 106),Z7776,Z1129⟩,⟨(R u71 Z2021 71),(R (R Z5761 u45 45) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3390,Z6466,Z3390,Z3390⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4583 u106 106),Z7220,(R (R Z488 u76 76) u106 106)⟩,⟨Z1316,(R (R Z5307 u53 53) u117 117),Z1316,Z1316⟩,⟨Z2401,(R (R Z5836 u45 45) u63 63),Z2401,Z2401⟩,⟨Z3620,(R Z6694 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z713 7),(R Z4731 u63 63),(R Z7413 u28 28),(R u7 Z713 7)⟩,⟨Z1594,(R Z5466 u106 106),Z1594,Z1594⟩,⟨Z2659,Z6034,Z2659,Z2659⟩,⟨Z3863,Z6806,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4236,(R Z6997 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),(R Z4887 u76 76),Z7663,(R u84 Z999 84)⟩,⟨Z1899,(R (R (R Z5628 u45 45) u53 53) u117 117),Z1899,Z1899⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z6310 u28 28),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4398 u29 29),Z7124,(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5040,Z7818,(R u71 Z1169 71)⟩,⟨(R u100 Z2068 100),(R Z5780 u106 106),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3452,(R u61 Z6515 61),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4615 u107 107),(R Z7252 u28 28),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1373,(R Z5372 u63 63),Z1373,Z1373⟩,⟨Z2461,Z5854,Z2461,Z2461⟩,⟨Z3677,Z6731,Z3677,Z3677⟩⟩,⟨⟨Z778,(R Z4777 u76 76),Z7468,Z778⟩,⟨Z1649,(R (R (R Z5505 u53 53) u63 63) u117 117),Z1649,Z1649⟩,⟨(R u126 Z2809 126),(R u61 Z6087 61),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3976 u76 76),Z6828,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4276 u106 106),Z7038,Z194⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z4903 u63 63) u76 76),Z7712,(R (R Z1049 u29 29) u53 53)⟩,⟨Z1953,(R (R Z5708 u106 106) u107 107),Z1953,Z1953⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6362 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4444,Z7158,(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),(R Z5207 u63 63),Z7837,(R u84 Z1209 84)⟩,⟨(R (R Z2160 u41 41) u58 58),(R Z5799 u107 107),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3519,(R (R Z6562 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z621 u45 45),Z4668,Z7275,(R Z621 u45 45)⟩,⟨(R u84 Z1425 84),Z5397,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2506 u110 110) u128 128),(R u61 Z5875 61),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3755,(R Z6754 u28 28),Z3755,Z3755⟩⟩,⟨⟨(R u1 Z823 1),(R Z4806 u76 76),(R Z7524 u28 28),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R (R Z5549 u29 29) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2868,Z6138,Z2868,Z2868⟩,⟨(R (R Z4018 u45 45) u76 76),Z6863,(R (R Z4018 u45 45) u76 76),(R (R Z4018 u45 45) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35328 ok35328)
