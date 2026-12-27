import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s23161 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15436177510) (lf 90117) (lf 90117)) (node (lf 1008894837821505688) (lf 918844287629230138) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 58829979623499) (lf 6272586620770541846548) (lf 58829979623499) (lf 58829979623499)) (lf 140204243271902)) (node (node (lf 1269899) (lf 10201366552) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 1035940077903855692) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5704933445) (lf 3457325)) (node (node (lf 14161207443) (lf 9372062967922403770396) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 136353669906516) (lf 12282388627) (lf 12282388627)) (lf 15772442787) (lf 3441003)) (node (node (lf 50031738724379) (lf 128654940913716) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 9150666053121420951658) (lf 35738356244527) (lf 35738356244527)) (lf 140203773485231) (lf 819754091852234763))) (node (node (node (lf 1204359) (lf 136348770959460) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 12483067962) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058123378647646346) (lf 999900282413105174) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3383707)) (node (node (lf 647185) (lf 6715389547731715719196) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 15436677222) (lf 97318390243469) (lf 97318390243469)) (lf 52232909840411) (lf 3522875)) (node (node (lf 99516071190661) (lf 981894681473007660) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578662) (lf 9371999948313946046548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 131407143526599) (lf 3424633)) (node (node (lf 18143888187405) (lf 1008906378532094006) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 6272523563778688778248) (lf 35738356162593) (lf 35738356162593)) (lf 16175186096) (lf 1144014369366392843))) (node (node (node (lf 9463472261) (lf 9150359763266782461976) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 1638464) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 8191210140623480274976) (lf 5436465227) (lf 5436465227)) (lf 3195157)) (node (node (lf 1302663) (lf 109961632284700) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 131954818023524) (lf 16040468655) (lf 16040468655)) (lf 12913288357382577569822) (lf 3162443)) (node (node (lf 100615985504407) (lf 9150566939844758159404) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 16107044964) (lf 12416639157) (lf 12416639157)) (lf 61030076604459) (lf 3473791)) (node (node (lf 6375612447) (lf 8043735279319965663286) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 5682263784414951669772) (lf 15235375299) (lf 15235375299)) (lf 135255098540210) (lf 136348770959424))) (node (node (node (lf 9739988966106397196292) (lf 1116976278525181976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 123152013983808) (lf 12416589961) (lf 12416589961)) (node (lf 62127843434573) (lf 1071964475802632260) (lf 62127843434573) (lf 62127843434573)) (lf 3211553)) (node (node (lf 10805715085) (lf 116558702215196) (lf 10805715085) (lf 10805715085)) (node (lf 16174686383) (lf 131955086458956) (lf 16174686383) (lf 16174686383)) (lf 53332689952801) (lf 3490139)) (node (node (lf 2214797321) (lf 954873084245606452) (lf 2214797321) (lf 2214797321)) (node (lf 1414164371814563866) (lf 9150621011627589025888) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 69826572574823) (lf 109961632899100)) (node (node (lf 14966841503) (lf 1035927976699265078) (lf 14966841503) (lf 14966841503)) (node (lf 954875284611965060) (lf 6272568601973985820684) (lf 954875284611965060) (lf 954875284611965060)) (lf 17114783927) (lf 136352864723064)))) (node (node (node (node (lf 155659) (lf 16107266160) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 109963645845562) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 828750302298767380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1148553160883421374)) (node (node (lf 42334217707533) (lf 136349643374616) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633913991695749628042) (lf 14228717652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14295908548) (lf 3309873)) (node (node (lf 1220629) (lf 100067101294636) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703188) (lf 1008922871475208276) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 13134604253569890156580) (lf 3342703)) (node (node (lf 85232590957989897410068490) (lf 9150593965840568942644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 666609718516678668) (lf 69823216705591) (lf 69823216705591)) (lf 9372026984762366017710) (lf 12080021515))) (node (node (node (lf 1597579) (lf 1117019160485757030) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 139650460008506) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 6494019610548032061466) (lf 42336231399437) (lf 42336231399437)) (lf 3260681)) (node (node (lf 385055) (lf 900818891990007836) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 17047289982) (lf 3288719403) (lf 3288719403)) (lf 1558297154224209946) (lf 3375425)) (node (node (lf 117110136283269) (lf 1053952275511066668) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 14630551642) (lf 101717107859607) (lf 101717107859607)) (lf 135805726941351) (lf 3219847)) (node (node (lf 1279039888305586188) (lf 1144014369366474806) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 828743704423596040) (lf 175926222913568) (lf 175926222913568)) (lf 974931) (lf 102263910334522))) (node (node (node (lf 13221601413) (lf 819738699360550936) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 136352864600128) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 7010555472807673069606) (lf 5302214727) (lf 5302214727)) (lf 3293463)) (node (node (lf 1695919) (lf 918844285615964188) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1080990367828803686) (lf 12819226791) (lf 12819226791)) (lf 140202833862815) (lf 3457357)) (node (node (lf 819738705199775878) (lf 9150620983040286703660) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711622839) (lf 131956831289446) (lf 16711622839) (lf 16711622839)) (lf 1630361895557480490) (lf 702645114081869848)) (node (node (lf 4228112407) (lf 9371900852629469298742) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 6272559594774731063308) (lf 55531042021381) (lf 55531042021381)) (lf 958517) (lf 116561655005191))) (node (node (node (lf 1188963496839159814) (lf 981894680130830360) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 828759099600830600) (lf 136347495727168) (lf 828759099600830600) (lf 828759099600830600)) (lf 12396716473473078771728) (lf 3162407)) (node (node (lf 11879587985) (lf 10469802012) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 1117004865827799116) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15101313184) (lf 3408225)) (node (node (lf 101715631349911) (lf 109963243192372) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911276699) (lf 1053968763756265572) (lf 105015911276699) (lf 105015911276699)) (lf 110621361574202983892762670) (lf 1080949681536499740)) (node (node (lf 35736342732817) (lf 9150620988537844842550) (lf 35736342732817) (lf 35736342732817)) (node (lf 1468229558850871302) (lf 7010456379322219577356) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 206716307161204) (lf 1117004867103031372)))) (node (node (node (node (lf 548883) (lf 17046757502) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 1117002671233892410) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 909808493958610964) (lf 120410282221763) (lf 120410282221763)) (lf 3227907)) (node (node (lf 112710479126669) (lf 9150593950447406153752) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 1035944475950366804) (lf 26941055082509) (lf 26941055082509)) (lf 14295793812) (lf 3473717)) (node (node (lf 46732801155093) (lf 837764095402262572) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170901) (lf 1117009263874310228) (lf 12148170901) (lf 12148170901)) (lf 13208400242012121219110) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 102266795671606) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551833775) (lf 792716005641420822) (lf 140200551833775) (lf 140200551833775)) (lf 9372022478413690945710) (lf 1116991671687872523))) (node (node (node (lf 7158066364012550996100) (lf 1117024658043895920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 1144016568390025274) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495237412451287052) (lf 7010528447911373914144) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3195149)) (node (node (lf 1187979) (lf 7822239228152575868956) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1080983770759037018) (lf 3154468903) (lf 3154468903)) (lf 122610245001371) (lf 3522881)) (node (node (lf 7822230220957683957892) (lf 116559775957036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 15033204832) (lf 135802505322647) (lf 135802505322647)) (lf 1974503) (lf 3441021)) (node (node (lf 10805813397) (lf 109963377410102) (lf 10805813397) (lf 10805813397)) (node (lf 13356277955) (lf 828750301493461000) (lf 13356277955) (lf 13356277955)) (lf 679987) (lf 1116994970222805003))) (node (node (node (lf 73735) (lf 9371765728147973521432) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 1117009263874179136) (lf 12416508041) (lf 12416508041)) (node (lf 7449731143) (lf 8781505956480817807402) (lf 7449731143) (lf 7449731143)) (lf 3244315)) (node (node (lf 3288473613) (lf 1008916278163537948) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446959) (lf 1117021363871088746) (lf 62126769446959) (lf 62126769446959)) (lf 1008928926708908190) (lf 3244369)) (node (node (lf 18143619768341) (lf 6863008549512073887796) (lf 18143619768341) (lf 18143619768341)) (node (lf 136901614280857) (lf 136355146301546) (lf 136901614280857) (lf 136901614280857)) (lf 130857656139978) (lf 109961364430872)) (node (node (lf 10805829783) (lf 126456051843126) (lf 10805829783) (lf 10805829783)) (node (lf 117111747322053) (lf 7231790286609372577804) (lf 117111747322053) (lf 117111747322053)) (lf 8121147447) (lf 1638411))) (node (node (node (lf 13490069641) (lf 1080973871933161496) (lf 13490069641) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 1117021358502264896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6107586579) (lf 3309863)) (node (node (lf 1812111379) (lf 1008892085149630492) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 9150666036628746534988) (lf 3557187619) (lf 3557187619)) (lf 1859683) (lf 3391845)) (node (node (lf 6789122479188201341064) (lf 112162266251316) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532077) (lf 1117021358502264932) (lf 1532077) (lf 1532077)) (lf 132507192090799) (lf 109962706608172)) (node (node (lf 87046201075363972919787536) (lf 9372062982216054931510) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177416278150) (lf 7453250294686092181516) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 69826438225983) (lf 1117009265149542484)))) (node (node (node (node (lf 1138821) (lf 1117012563684425818) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 954865382295502906) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 6272631657866327261206) (lf 129207314768067) (lf 129207314768067)) (lf 3318163)) (node (node (lf 7527046286980976582794) (lf 9371981900930087698456) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351106279510409228) (lf 1144030867007455316) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 8120967193) (lf 3391803)) (node (node (lf 99516071190675) (lf 1116987273641459756) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 9150621005030519259220) (lf 1499191) (lf 1499191)) (lf 16040911047) (lf 3473779)) (node (node (lf 1286173) (lf 9150422830154240180278) (lf 1286173) (lf 1286173)) (node (lf 1144019321196298398) (lf 104461457031230) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 202317723713584) (lf 12214919222))) (node (node (node (lf 4630585349) (lf 8486204919017992585240) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 9150666026733141884986) (lf 11745419427) (lf 11745419427)) (node (lf 13758972044) (lf 999900283084193824) (lf 13758972044) (lf 13758972044)) (lf 3244303)) (node (node (lf 1695889) (lf 9371765730346996776988) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 1080987069293920352) (lf 7449468967) (lf 7449468967)) (lf 120410617757850) (lf 3227975)) (node (node (lf 10256524826167014998022) (lf 123156845821996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925142) (lf 136354475212896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1974473) (lf 3359103)) (node (node (lf 1302559) (lf 1144024268729729078) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 7010555456314998652936) (lf 13624729795) (lf 13624729795)) (lf 2023603) (lf 524299))) (node (node (node (lf 1122439) (lf 9150422813661565763608) (lf 1122439) (lf 1122439)) (node (lf 1450149) (lf 16107044928) (lf 1450149) (lf 1450149)) (node (lf 16040714443) (lf 882809992917844030) (lf 16040714443) (lf 16040714443)) (lf 3440925)) (node (node (lf 3288604689) (lf 1080973872201596956) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 116561923440716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1144036915530023070) (lf 3342681)) (node (node (lf 2214797335) (lf 900822192135553076) (lf 2214797335) (lf 2214797335)) (node (lf 34638576050203) (lf 139654620758136) (lf 34638576050203) (lf 34638576050203)) (lf 1071985919098699946) (lf 1116976279800709144)) (node (node (lf 12819095707) (lf 139650191573046) (lf 12819095707) (lf 12819095707)) (node (lf 954875284611965122) (lf 8191020978444014092300) (lf 954875284611965122) (lf 954875284611965122)) (lf 17114800375) (lf 126457260073062))) (node (node (node (lf 221195) (lf 116558433779736) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 13691846732) (lf 129204227498147) (lf 129204227498147)) (lf 14698569923) (lf 3244331)) (node (node (lf 12013707411) (lf 9150620974244193681436) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 14227898452) (lf 12148170915) (lf 12148170915)) (lf 15772475619) (lf 3359079)) (node (node (lf 828750302635278472) (lf 9150539922645040398388) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1417373) (lf 1144050653250650212) (lf 1417373) (lf 1417373)) (lf 140203773485287) (lf 11543085067)) (node (node (lf 123705863938201) (lf 1008908577555349562) (lf 123705863938201) (lf 123705863938201)) (node (lf 13490512009) (lf 5903633724897170210836) (lf 13490512009) (lf 13490512009)) (lf 1720444884026638398) (lf 1106020))))) (node (node (node (node (node (lf 155653) (lf 15704580202) (lf 155653) (lf 155653)) (node (lf 1008894837821505680) (lf 954873084648259642) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979639883) (lf 7010456383720266088468) (lf 58829979639883) (lf 58829979639883)) (lf 140204243271870)) (node (node (lf 1400971) (lf 126454038577176) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 1053954476413370444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5704818709) (lf 3522861)) (node (node (lf 12013756563) (lf 900818893063749676) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 139652204838996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1053968771877191842) (lf 3457387)) (node (node (lf 50031738740763) (lf 131953475846196) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 9372063010803357253738) (lf 69823350956091) (lf 69823350956091)) (lf 140203773452495) (lf 109963242799111))) (node (node (node (lf 1597575) (lf 139646433263627) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 126456320278586) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478159274122) (lf 6125039693076896153626) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3178761)) (node (node (lf 253963) (lf 900814493943431196) (lf 253963) (lf 253963)) (node (lf 11611185293) (lf 15705112682) (lf 11611185293) (lf 11611185293)) (lf 50033349713947) (lf 3162431)) (node (node (lf 117108257235077) (lf 1008916279237279788) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 9150666041026793046100) (lf 101717107957911) (lf 101717107957911)) (lf 131407143526567) (lf 3449251)) (node (node (lf 1279039888305635348) (lf 100062269538358) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 6493884492663606050824) (lf 175926223028272) (lf 175926223028272)) (lf 974965) (lf 109963646165050))) (node (node (node (lf 10000343173) (lf 900818891721572376) (lf 10000343173) (lf 10000343173)) (node (lf 15503646887) (lf 119860189937728) (lf 15503646887) (lf 15503646887)) (node (lf 5436465223) (lf 8781650066171335786528) (lf 5436465223) (lf 5436465223)) (lf 3162391)) (node (node (lf 1695879) (lf 85768618377244) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 136352864600164) (lf 11745452199) (lf 11745452199)) (lf 123710025195727) (lf 3195211)) (node (node (lf 100615985488019) (lf 9150593961442522431532) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 16643981412) (lf 101717107974297) (lf 101717107974297)) (lf 1630363545429098570) (lf 3506559)) (node (node (lf 2080595991) (lf 954863183272247350) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 5903624713299868942348) (lf 1613893) (lf 1613893)) (lf 991349) (lf 112163608428551))) (node (node (node (lf 9739988966106397196292) (lf 1143997876692058136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515697) (lf 1117015860944044096) (lf 1515697) (lf 1515697)) (node (lf 62128917192781) (lf 8191237178713918963774) (lf 62128917192781) (lf 62128917192781)) (lf 3244321)) (node (node (lf 11879456909) (lf 954848889621086236) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 136353133035596) (lf 11879686289) (lf 11879686289)) (lf 6510223393) (lf 3277151)) (node (node (lf 88520954929301) (lf 13423247412) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414162721943142426) (lf 9150639026026098540640) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 62129856897071) (lf 10470088732)) (node (node (lf 1318945) (lf 1080963973644058678) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 6493929530858903093260) (lf 1630279) (lf 1630279)) (lf 16577781943) (lf 139651399606398)))) (node (node (node (node (lf 286731) (lf 16644104312) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 1035937877941076026) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 7010483405318030360596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3162371)) (node (node (lf 42334217805837) (lf 139648178307096) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 981901280421822548) (lf 26941055131685) (lf 26941055131685)) (lf 14295908500) (lf 3375413)) (node (node (lf 29139004465171) (lf 9150404810258172526636) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461588500) (lf 9150593983432754987092) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1603345245796859940) (lf 3375473)) (node (node (lf 102814874558611) (lf 1116991671688265780) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251527134608856825886) (lf 720652914045222924) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 8855513644349823500462) (lf 12080734260))) (node (node (node (lf 1335443) (lf 1117019160754192486) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 9371954898024021098554) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 8781505947684724785178) (lf 44535388872717) (lf 44535388872717)) (lf 3293449)) (node (node (lf 647199) (lf 7527082315773431414812) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 119860190019674) (lf 3288719399) (lf 3288719399)) (lf 1558295504352788506) (lf 3408193)) (node (node (lf 6641530511650192507012) (lf 1080973873275338796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 126458467762266) (lf 135802102669463) (lf 135802102669463)) (lf 131407143297191) (lf 3375485)) (node (node (lf 88521223397525) (lf 954873084379824182) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 6493929528659879837704) (lf 4765294659) (lf 4765294659)) (lf 974899) (lf 1053944576715079738))) (node (node (node (lf 13221666949) (lf 900819991233216536) (lf 13221666949) (lf 13221666949)) (node (lf 1368229) (lf 139651399532608) (lf 1368229) (lf 1368229)) (node (lf 6375989323) (lf 999900283486847014) (lf 6375989323) (lf 6375989323)) (lf 3326231)) (node (node (lf 7600842271574581133446) (lf 954873082634993692) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1117019164847833190) (lf 16040452263) (lf 16040452263)) (lf 140202699612367) (lf 3490125)) (node (node (lf 819742003801809030) (lf 9150638997438796218412) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 136901614297241) (lf 136354877866086) (lf 136901614297241) (lf 136901614297241)) (lf 131407411962059) (lf 819738698689216523)) (node (node (lf 6375596055) (lf 119858981978166) (lf 6375596055) (lf 6375596055)) (node (lf 11953868503918561476612) (lf 6493920523659648335884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2023543) (lf 116561655005195))) (node (node (node (lf 110511187370117) (lf 1008916277895102488) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 139646433263680) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 3211559)) (node (node (lf 792721505079361672) (lf 126454307012636) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1466419) (lf 8634112166567665778764) (lf 1466419) (lf 1466419)) (lf 15101313184) (lf 3490145)) (node (node (lf 101715094462601) (lf 1035937877538422836) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911211163) (lf 1117019159478976612) (lf 105015911211163) (lf 105015911211163)) (lf 132507192090855) (lf 1116978477548142599)) (node (node (lf 53330676293661) (lf 9371981917422762115126) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 6272613637970259607564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712122552) (lf 14228217940)))) (node (node (node (node (lf 548899) (lf 17046683659) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 1144024268998164538) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 5903651740395191353366) (lf 129206375243971) (lf 129206375243971)) (lf 3252619)) (node (node (lf 112711552868493) (lf 1116976278525476888) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 1053958874459881556) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 8120967253) (lf 3522869)) (node (node (lf 46732801187861) (lf 9150422824656682041388) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622741) (lf 1144030862041186388) (lf 12416622741) (lf 12416622741)) (lf 16040911075) (lf 3539313)) (node (node (lf 8043618172539944263818) (lf 8264979114614571089974) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551833759) (lf 792721503199559712) (lf 140200551833759) (lf 140200551833759)) (lf 1974385) (lf 1144013269854748683))) (node (node (node (lf 872488965) (lf 1117024658312331376) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 9150620990736868098106) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920055308) (lf 7453277327278972731424) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3244301)) (node (node (lf 1187975) (lf 100066027552796) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1117012567778066522) (lf 4228243499) (lf 4228243499)) (lf 122060489244874) (lf 3547567)) (node (node (lf 7822230220957885309060) (lf 954857685714108460) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 126458870415456) (lf 135801968320663) (lf 135801968320663)) (lf 2040039) (lf 3473789)) (node (node (lf 10805813389) (lf 1035937877672640566) (lf 10805813389) (lf 10805813389)) (node (lf 13624713411) (lf 6272631650169745866760) (lf 13624713411) (lf 13624713411)) (lf 13651122103079349665842) (lf 1116994971498381370))) (node (node (node (lf 188423) (lf 837753097870065688) (lf 188423) (lf 188423)) (node (lf 1515687) (lf 1144030862041055296) (lf 1515687) (lf 1515687)) (node (lf 7449862223) (lf 855785096081817648) (lf 7449862223) (lf 7449862223)) (lf 3277083)) (node (node (lf 2214731785) (lf 109961632579612) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 1144042961635360874) (lf 62126769446957) (lf 62126769446957)) (lf 1144037465621479582) (lf 3342673)) (node (node (lf 13745439023113) (lf 900819993112264756) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 139653681234026) (lf 16711622809) (lf 16711622809)) (lf 130857656139946) (lf 10201653272)) (node (node (lf 12819112095) (lf 128655075131446) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342661) (lf 7305577262904345001996) (lf 112713432342661) (lf 112713432342661)) (lf 8523800679) (lf 1638539))) (node (node (node (lf 13490135177) (lf 1117002668952191000) (lf 13490135177) (lf 13490135177)) (node (lf 90068884478223274941366282) (lf 1117024657037197376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14698586323) (lf 3326247)) (node (node (lf 1812127763) (lf 8486511165991677591580) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 9372062994310682837068) (lf 3557187603) (lf 3557187603)) (lf 6913040483) (lf 3424613)) (node (node (lf 720660063086346376) (lf 9150503893848021368884) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1532061) (lf 1144042956669141092) (lf 1532061) (lf 1532061)) (lf 140203907735783) (lf 109962705862667)) (node (node (lf 123705863954589) (lf 109963645550650) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 855785093665898508) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1720444884563640414) (lf 14630838362)))) (node (node (node (node (lf 1204357) (lf 1035951068926492768) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 9150539925943575281722) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 6493992586751244533782) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3416479)) (node (node (lf 7527046286980775231620) (lf 9150638986443679940632) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 14631370842) (lf 97318390292645) (lf 97318390292645)) (lf 189122443116568) (lf 3440955)) (node (node (lf 117108257235091) (lf 918844286689706028) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307680295) (lf 9371981933915436531796) (lf 34638307680295) (lf 34638307680295)) (lf 16040911015) (lf 3252619)) (node (node (lf 18143888236565) (lf 109963377115190) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019321196232862) (lf 1071978764957499486) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1657386792661942320) (lf 12214255627))) (node (node (node (lf 1409392645) (lf 9150287705672744402968) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 9372062984415078187066) (lf 12282290339) (lf 12282290339)) (node (lf 112713499443340) (lf 7231979448788838760480) (lf 112713499443340) (lf 112713499443340)) (lf 3260687)) (node (node (lf 1302667) (lf 900822190524940316) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1144037464077221984) (lf 11879702699) (lf 11879702699)) (lf 1826911) (lf 3260743)) (node (node (lf 10256632915856673923078) (lf 11543543852) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076626847213796245654) (lf 139653010145376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2040009) (lf 3383707)) (node (node (lf 2214846491) (lf 8486421108292781178934) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 855785093397463048) (lf 14161600707) (lf 14161600707)) (lf 1859795) (lf 6711410699))) (node (node (node (lf 1237127) (lf 9371783742546483036184) (lf 1237127) (lf 1237127)) (node (lf 12416491657) (lf 16643981376) (lf 12416491657) (lf 12416491657)) (node (lf 14966972615) (lf 104465953325118) (lf 14966972615) (lf 14966972615)) (lf 3490077)) (node (node (lf 5436088337) (lf 1117002669220626460) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333678096) (lf 954875277900152908) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1843297) (lf 3359067)) (node (node (lf 1677910025) (lf 109963242897460) (lf 1677910025) (lf 1677910025)) (node (lf 32439015923739) (lf 1117012562409193562) (lf 32439015923739) (lf 32439015923739)) (lf 1957999) (lf 774704906874748956)) (node (node (lf 14966579355) (lf 9150566945342316298294) (lf 14966579355) (lf 14966579355)) (node (lf 918844288368394372) (lf 8781316788803793485836) (lf 918844288368394372) (lf 918844288368394372)) (lf 16712130791) (lf 128656283328618))) (node (node (node (lf 352267) (lf 8265096191712208519192) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 981896882375311436) (lf 129205167038635) (lf 129205167038635)) (lf 14698569875) (lf 3309867)) (node (node (lf 14161191059) (lf 9371981903129110954012) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 126458065109076) (lf 12148170899) (lf 12148170899)) (lf 15504007363) (lf 3424615)) (node (node (lf 828750302635262088) (lf 123157382692916) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 102266662387868) (lf 9150639029324633423974) (lf 102266662387868) (lf 102266662387868)) (lf 131407411994831) (lf 94567328940076)) (node (node (lf 123705863938193) (lf 102261292793914) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490495625) (lf 6493929535256949604372) (lf 13490495625) (lf 13490495625)) (lf 140204310388959) (lf 1138788))))) (node (node (node (node (node (lf 286725) (lf 15704612970) (lf 286725) (lf 286725)) (node (lf 1008894837687255184) (lf 13423296570) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 99739700883462732043010058) (lf 6272613642368306118676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140204243140798)) (node (node (lf 1663115) (lf 128653061865496) (lf 1663115) (lf 1663115)) (node (lf 8633913991695816810634) (lf 1080976074177642572) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 12544308434414017740820) (lf 3178801)) (node (node (lf 14161240211) (lf 900819992575393836) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 981901273710936148) (lf 1482805) (lf 1482805)) (lf 1603345245797105732) (lf 3285391)) (node (node (lf 50031738707987) (lf 136351522422836) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956087) (lf 9372063014101892137072) (lf 69823350956087) (lf 69823350956087)) (lf 140203773452463) (lf 109963243479092))) (node (node (node (lf 1204363) (lf 1053968765970890854) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 131953878499386) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 6272613645666841002010) (lf 1679437) (lf 1679437)) (lf 3211529)) (node (node (lf 385035) (lf 9150359765465805717532) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 16107765872) (lf 792728653582860428) (lf 792728653582860428)) (lf 1558297154224275530) (lf 3277119)) (node (node (lf 117110136316053) (lf 109962706321452) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091751) (lf 9372026969911710318676) (lf 105015777091751) (lf 105015777091751)) (lf 127008828350631) (lf 3539321)) (node (node (lf 1279039888305635340) (lf 1035927976698970166) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 5903624711100845686792) (lf 175926223028256) (lf 175926223028256)) (lf 958563) (lf 954865384644313146))) (node (node (node (lf 10000375941) (lf 98966247473176) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 13422592064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 855785095276511268) (lf 6376005711) (lf 6376005711)) (lf 3227927)) (node (node (lf 1433759) (lf 1035913683047809052) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 139651399532644) (lf 12819226795) (lf 12819226795)) (lf 140202833862875) (lf 3244363)) (node (node (lf 6715326495144419672198) (lf 1080958476085919788) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136901614297269) (lf 17046683748) (lf 136901614297269) (lf 136901614297269)) (lf 1630363545429098538) (lf 3539327)) (node (node (lf 4228112411) (lf 8486457137089800208438) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 6051198665889813790732) (lf 55531042021443) (lf 55531042021443)) (lf 958565) (lf 112163608428555))) (node (node (node (lf 1188959098322862084) (lf 954873082366558232) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1450121) (lf 1144037459110920256) (lf 1450121) (lf 1450121)) (node (lf 12396644407632502292496) (lf 8781532989073698357310) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3277089)) (node (node (lf 10805715081) (lf 9150539909450900865052) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 9150566957436944203852) (lf 132503030833297) (lf 132503030833297)) (lf 1585320401457250336) (lf 3318163)) (node (node (lf 84122774184073) (lf 981894682009878580) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325099) (lf 9150666047623862812768) (lf 12819325099) (lf 12819325099)) (lf 69826438324327) (lf 10469212171)) (node (node (lf 35736342732825) (lf 1116992771199893558) (lf 35736342732825) (lf 35736342732825)) (node (lf 1468216364241534982) (lf 6125012663782550487052) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 1144050661371723958) (lf 1035940073810214988)))) (node (node (node (node (lf 548875) (lf 16643981323) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 1053952276450590778) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 855785094202769428) (lf 113813212455107) (lf 113813212455107)) (lf 3187075)) (node (node (lf 81000833945388945089052676) (lf 1008889886126374936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1008922878186094676) (lf 26941055131661) (lf 26941055131661)) (lf 117112082825364) (lf 3391797)) (node (node (lf 29139004497941) (lf 900822191598682156) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622771) (lf 1053958868151599188) (lf 12416622771) (lf 12416622771)) (lf 1892455) (lf 3408241)) (node (node (lf 120409073868947) (lf 900822192269770806) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 792710508083281932) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 9372026984762365821102) (lf 1080962874132037643))) (node (node (node (lf 1597587) (lf 1144040758518464614) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1080966172667314234) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 7010501426313609642016) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3326217)) (node (node (lf 647215) (lf 6863008536317934354460) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1035947774485250138) (lf 4228259887) (lf 4228259887)) (lf 122610245066955) (lf 3440961)) (node (node (lf 7822122132367603810436) (lf 1117002670294368300) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642841239) (lf 131956025983066) (lf 105015642841239) (lf 105015642841239)) (lf 135805189808295) (lf 3391869)) (node (node (lf 10805813403) (lf 13423263798) (lf 10805813403) (lf 10805813403)) (node (lf 5033730115) (lf 828744803935240200) (lf 5033730115) (lf 5033730115)) (lf 811091) (lf 1116994970222804999))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 1117004865827602496) (lf 12416589991) (lf 12416589991)) (node (lf 7449731147) (lf 8781505954281794551846) (lf 7449731147) (lf 7449731147)) (lf 3162395)) (node (node (lf 1187857) (lf 13423050780) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1144040762612105318) (lf 16040583343) (lf 16040583343)) (lf 140202699612319) (lf 3178833)) (node (node (lf 819742003734659206) (lf 9150666019036560490540) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416622745) (lf 139653412798566) (lf 12416622745) (lf 12416622745)) (lf 131407411962027) (lf 819738704393715736)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 828743704692031500) (lf 117111478853827) (lf 117111478853827)) (lf 8523817079) (lf 1638407))) (node (node (node (lf 10268844169) (lf 109961364144152) (lf 10268844169) (lf 10268844169)) (node (lf 58827831877675) (lf 1117019159478976576) (lf 58827831877675) (lf 58827831877675)) (lf 6107603027) (lf 3227943)) (node (node (lf 1204243) (lf 131951865233436) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 9150621000632472748108) (lf 3691421747) (lf 3691421747)) (lf 15101313184) (lf 3514795)) (node (node (lf 88520954912905) (lf 1080973873812209716) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 1144040757645852772) (lf 855786745484361882) (lf 855786745484361882)) (lf 140203907735787) (lf 1116978478555529244)) (node (node (lf 53330676293657) (lf 9150639002936354357302) (lf 53330676293657) (lf 53330676293657)) (node (lf 927851487757353094) (lf 828750301761896460) (lf 927851487757353094) (lf 927851487757353094)) (lf 3113076) (lf 1080980467862077524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096378970) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 9150503897146556252218) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 6493974572352735019030) (lf 129207314784459) (lf 129207314784459)) (lf 3260675)) (node (node (lf 112711552835717) (lf 1143997876692353048) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458380) (lf 1080980472224153684) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6510256153) (lf 3408183)) (node (node (lf 46732801122309) (lf 109962706026540) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148056213) (lf 8634112170965712289876) (lf 12148056213) (lf 12148056213)) (lf 15504007367) (lf 3359091)) (node (node (lf 8043618171440365453450) (lf 837769592960401462) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 860289795624386718) (lf 855771897982861344) (lf 860289795624386718) (lf 860289795624386718)) (lf 62129856716849) (lf 109963377696822))) (node (node (node (lf 1409359877) (lf 900805697581842456) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 9371981919621785370682) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758972100) (lf 8781442900588476366880) (lf 13758972100) (lf 13758972100)) (lf 3162383)) (node (node (lf 1302673) (lf 8486322014807327686684) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 123158724903008) (lf 7449468971) (lf 7449468971)) (lf 122060489244826) (lf 3178821)) (node (node (lf 30238650343447) (lf 9150539918246993887276) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 128657893703776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892553) (lf 3506557)) (node (node (lf 10537312397) (lf 1080973873946427446) (lf 10537312397) (lf 10537312397)) (node (lf 14161584323) (lf 6493992579054663139336) (lf 14161584323) (lf 14161584323)) (lf 2023651) (lf 13422878784))) (node (node (node (lf 319495) (lf 900822190256504856) (lf 319495) (lf 319495)) (node (lf 1368201) (lf 15033172032) (lf 1368201) (lf 1368201)) (node (lf 13893198023) (lf 7305766433879904206896) (lf 13893198023) (lf 13893198023)) (lf 3293467)) (node (node (lf 3288473609) (lf 1035937875927810076) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446929) (lf 1117024662405972080) (lf 62126769446929) (lf 62126769446929)) (lf 9371954918371161129118) (lf 3424597)) (node (node (lf 1677910037) (lf 100067638165556) (lf 1677910037) (lf 1677910037)) (node (lf 1116994424628740248) (lf 136355548954736) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 130857655943338) (lf 83569594793995)) (node (node (lf 14966595743) (lf 131953610063926) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853765) (lf 7453151215494289850380) (lf 117111478853765) (lf 117111478853765)) (lf 8523800631) (lf 119860190339162))) (node (node (node (lf 7379382255801213173892) (lf 1144024266716463128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884532267569981440010) (lf 1144050653250650176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14295916739) (lf 3162411)) (node (node (lf 10134659219) (lf 9150593952646429409308) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 119860995244116) (lf 3959873587) (lf 3959873587)) (lf 7181475939) (lf 3457381)) (node (node (lf 828750302635278484) (lf 116560312827956) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482925) (lf 1117024657037197412) (lf 1482925) (lf 1482925)) (lf 140203907735759) (lf 109962706640940)) (node (node (lf 123705863954585) (lf 954865381221597242) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490512069) (lf 8781505939988143390732) (lf 13490512069) (lf 13490512069)) (lf 1720444884563640382) (lf 15033491552)))) (node (node (node (node (lf 1335429) (lf 131948912345099) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 9371900854828492554298) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634004080183119200394) (lf 6494019608349008805910) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3449251)) (node (node (lf 253969) (lf 9150666008041444212760) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 15034024032) (lf 97318390292621) (lf 97318390292621)) (lf 189124053827608) (lf 3473723)) (node (node (lf 117110136283283) (lf 954873083708735532) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 8855491114249139077204) (lf 34638307581975) (lf 34638307581975)) (lf 16577781959) (lf 3375481)) (node (node (lf 18143888236557) (lf 954863182198341686) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019320927797406) (lf 5460866824533992112136) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 202317723467824) (lf 1080963973643681803))) (node (node (node (lf 4630618117) (lf 900814493674995736) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 112163608428608) (lf 15503515811) (lf 15503515811)) (node (lf 13758922892) (lf 7305766425083811184672) (lf 13758922892) (lf 13758922892)) (lf 3293455)) (node (node (lf 1433739) (lf 9150422815860589019164) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 126457259802724) (lf 11879702695) (lf 11879702695)) (lf 69825498701915) (lf 3293511)) (node (node (lf 10256632915856606773254) (lf 131952938975276) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 15435874404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136355549855944) (lf 3408255)) (node (node (lf 2214846487) (lf 9150503894947532996662) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 8781505937789120135176) (lf 15235342531) (lf 15235342531)) (lf 1859763) (lf 126452897726528))) (node (node (node (lf 1368199) (lf 10201071640) (lf 1368199) (lf 1368199)) (node (lf 1515685) (lf 17046683712) (lf 1515685) (lf 1515685)) (node (lf 16040714439) (lf 999903583229689918) (lf 16040714439) (lf 16040714439)) (lf 3522845)) (node (node (lf 5436219409) (lf 7822338307344378200092) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 9150539935839179931724) (lf 11879702701) (lf 11879702701)) (lf 6510338129) (lf 3391835)) (node (node (lf 18143619751945) (lf 1116991671687970868) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814629418) (lf 9150621008329054142554) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 62129856929895) (lf 837755301658050588)) (node (node (lf 12819095703) (lf 9150593966940080570422) (lf 12819095703) (lf 12819095703)) (node (lf 954873085387358340) (lf 5682272791614206427148) (lf 954873085387358340) (lf 954873085387358340)) (lf 16712130743) (lf 128656283361386))) (node (node (node (lf 614411) (lf 9150539907251877609496) (lf 614411) (lf 614411)) (node (lf 129204361715875) (lf 1008918480139583564) (lf 129204361715875) (lf 129204361715875)) (lf 981901281160872082) (lf 3391789)) (node (node (lf 10403111059) (lf 9150638988642703196188) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 128657088397396) (lf 12550856883) (lf 12550856883)) (lf 15504007331) (lf 3359083)) (node (node (lf 1269787) (lf 12080414772) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9150666050922397696102) (lf 1564735) (lf 1564735)) (lf 131407411994799) (lf 1116987274648551468)) (node (node (lf 123705863905425) (lf 1035930175722225722) (lf 123705863905425) (lf 123705863905425)) (node (lf 110514207752328) (lf 828744804740546580) (lf 110514207752328) (lf 110514207752328)) (lf 140204310388927) (lf 15436144742))))) (node (node (node (node (node (lf 548869) (lf 16107233392) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 981894682412531770) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 6493974571253223391252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203706269886)) (node (node (lf 1155085) (lf 131951596797976) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 1117004871196672076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 117112149942421) (lf 3211569)) (node (node (lf 7748434236364146507923) (lf 7822239236948668891180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703204) (lf 9150566961834990714964) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1603345245797105700) (lf 3309935)) (node (node (lf 85231410240267290920763402) (lf 139650057355316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 792708309060026376) (lf 69823350956079) (lf 69823350956079)) (lf 9372026984762366017742) (lf 12080701492))) (node (node (node (lf 1335435) (lf 1080990363735162982) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 136351925076026) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921925) (lf 7010483408616565243930) (lf 44535388921925) (lf 44535388921925)) (lf 3227913)) (node (node (lf 385031) (lf 9371720694350722990108) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 16644636792) (lf 1433647) (lf 1433647)) (lf 1558297154224275482) (lf 3350935)) (node (node (lf 117110136348821) (lf 1035937877001551916) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091735) (lf 9372062998708729348180) (lf 105015777091735) (lf 105015777091735)) (lf 135805726941383) (lf 3187075)) (node (node (lf 1279038238836817932) (lf 1116992771199598646) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047604256) (lf 6493920521460625080328) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 974947) (lf 12482723851))) (node (node (node (lf 11074117765) (lf 6863008534118911098904) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 131954818023488) (lf 12416508069) (lf 12416508069)) (node (lf 7449747535) (lf 8781505953182282924068) (lf 7449747535) (lf 7449747535)) (lf 3277079)) (node (node (lf 1695903) (lf 1116978477548437532) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1053968770064531558) (lf 16040452267) (lf 16040452267)) (lf 140202833862863) (lf 3342667)) (node (node (lf 711652314142883974) (lf 1116987273641754668) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416639129) (lf 128658296356966) (lf 12416639129) (lf 12416639129)) (lf 1630363545428901930) (lf 13422878731)) (node (node (lf 6375596059) (lf 9150539923744552026166) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 6124985642184786214924) (lf 55531042086981) (lf 55531042086981)) (lf 958549) (lf 112163608944716))) (node (node (node (lf 1188963496369373188) (lf 13423018008) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515657) (lf 128649974808640) (lf 1515657) (lf 1515657)) (node (lf 12396716465226540220432) (lf 999903577189777470) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3195173)) (node (node (lf 11879456905) (lf 123155772080156) (lf 11879456905) (lf 11879456905)) (node (lf 16174686353) (lf 9150593979034708475980) (lf 16174686353) (lf 16174686353)) (lf 1843422) (lf 3342687)) (node (node (lf 88520954929289) (lf 1008916279774150708) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325083) (lf 9372063005305799114848) (lf 12819325083) (lf 12819325083)) (lf 110621361578709332299202606) (lf 85771235917852)) (node (node (lf 53328528777241) (lf 1144014369366769718) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106338197510) (lf 6272586616372495335436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2039929) (lf 1117004865827602439)))) (node (node (node (node (lf 286739) (lf 16644137080) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1080973874214862906) (lf 11476983971) (lf 11476983971)) (node (lf 129206509478091) (lf 8781505944386189901844) (lf 129206509478091) (lf 129206509478091)) (lf 3195139)) (node (node (lf 81000834017446539126980612) (lf 8486511163792654336024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 116561655136340) (lf 24741897609229) (lf 24741897609229)) (lf 117112082825364) (lf 3424565)) (node (node (lf 46731190542357) (lf 102266124582956) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170917) (lf 1080980466318475348) (lf 12148170917) (lf 12148170917)) (lf 61029808136231) (lf 3457393)) (node (node (lf 6862900449933387776138) (lf 7822257256844736544822) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866551) (lf 792714906129793044) (lf 140200551866551) (lf 140200551866551)) (lf 9372026984762097385646) (lf 1116991672695062580))) (node (node (node (lf 1597603) (lf 1117021359777448042) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 1116994970223149114) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104460) (lf 6494019613846566944800) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3178765)) (node (node (lf 81605370723245044590002182) (lf 900819991501651996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1053962172994764890) (lf 7449485359) (lf 7449485359)) (lf 122610245066907) (lf 3473729)) (node (node (lf 7822230220957885309074) (lf 9150503889449974857772) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 136354072559706) (lf 100617327796375) (lf 100617327796375)) (lf 9076870067985174806694) (lf 3416479)) (node (node (lf 88521223348365) (lf 981894682144096310) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 6493974564656153624584) (lf 5033746499) (lf 5033746499)) (lf 811059) (lf 1116994971229945914))) (node (node (node (lf 7231862348606289805445) (lf 9150404799263056248856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450151) (lf 14227767360) (lf 1450151) (lf 1450151)) (node (lf 6375989319) (lf 909828291207708714) (lf 6375989319) (lf 6375989319)) (lf 3195163)) (node (node (lf 2214731789) (lf 981894680399265820) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1080992566852059242) (lf 1450033) (lf 1450033)) (lf 1144037465621479630) (lf 3211601)) (node (node (lf 1253401) (lf 9372062976718496792620) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 131957099724906) (lf 16711622837) (lf 16711622837)) (lf 131407411765419) (lf 837753102903230488)) (node (node (lf 10805829787) (lf 12214632502) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 7010429357724455305228) (lf 117111747289283) (lf 117111747289283)) (lf 8121147495) (lf 1638535))) (node (node (node (lf 110511187435657) (lf 1035937875659374616) (lf 110511187435657) (lf 110511187435657)) (node (lf 58827831861283) (lf 1144040757645852736) (lf 58827831861283) (lf 58827831861283)) (lf 6107586627) (lf 3260711)) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 9150639015030982262860) (lf 3959857203) (lf 3959857203)) (lf 1843360) (lf 3375461)) (node (node (lf 101715631349909) (lf 1117002670831239220) (lf 101715631349909) (lf 101715631349909)) (node (lf 1532085) (lf 1080992560946430052) (lf 1532085) (lf 1532085)) (lf 132507192090831) (lf 1116978478823964700)) (node (node (lf 87046200935750735069642768) (lf 9150666024534118629430) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035937878814244998) (lf 7010483400919983849484) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2089087) (lf 1117009264881107028)))) (node (node (node (node (lf 1106053) (lf 1035947770391609434) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 828750302432985110) (lf 129207314800843) (lf 129207314800843)) (lf 3293443)) (node (node (lf 6346382602072256233604) (lf 9150620972045170425880) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 1117009269243183188) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 8120868889) (lf 3359035)) (node (node (lf 83417800140907063963435012) (lf 11543248940) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 8855473099850629562452) (lf 828761849185206420) (lf 828761849185206420)) (lf 16577847527) (lf 3424627)) (node (node (lf 8043618172539877081226) (lf 8486340043499488362550) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019321196298414) (lf 855777395541000234) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 202317723713616) (lf 12214255623))) (node (node (node (lf 2483101701) (lf 702645111464624152) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 9150639005135377612858) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713499443340) (lf 855785095008075808) (lf 112713499443340) (lf 112713499443340)) (lf 3211535)) (node (node (lf 1433745) (lf 9150404801462079504412) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 1035951073020133472) (lf 4228243495) (lf 4228243495)) (lf 122060489179290) (lf 3162439)) (node (node (lf 84022336846697872777953286) (lf 9371900847131911159852) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 131956428636256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2040049) (lf 3539325)) (node (node (lf 720662262378037388) (lf 1117002670965456950) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 6494019600652427411464) (lf 15235326147) (lf 15235326147)) (lf 2023635) (lf 116557292929088))) (node (node (node (lf 581639) (lf 102264782405656) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 819264) (lf 11879620745) (lf 11879620745)) (node (lf 14966972619) (lf 8781505959779352690736) (lf 14966972619) (lf 14966972619)) (lf 3375389)) (node (node (lf 5435957257) (lf 1053952274437324828) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 1144046260170244208) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1144037465621381278) (lf 3490133)) (node (node (lf 18143619768329) (lf 9150404814656219037748) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (lf 129207784521898) (lf 1080947480969019403)) (node (node (lf 10671579287) (lf 136351656640566) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 666609716033650700) (lf 117111747289221) (lf 117111747289221)) (lf 7986798647) (lf 13422878820))) (node (node (node (lf 106507) (lf 9150503878454858579992) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 954875284611039308) (lf 129204361732267) (lf 129204361732267)) (lf 14295916691) (lf 3195179)) (node (node (lf 10403094675) (lf 1116978477548732444) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 123159530176596) (lf 12282405043) (lf 12282405043)) (lf 7181492323) (lf 3539301)) (node (node (lf 828746454143238280) (lf 8265096207105371308084) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482909) (lf 1144046255204073572) (lf 1482909) (lf 1482909)) (lf 140203907735727) (lf 954857688062918700)) (node (node (lf 88521223381137) (lf 12482773050) (lf 88521223381137) (lf 88521223381137)) (node (lf 110514274869385) (lf 5682272796012252938260) (lf 110514274869385) (lf 110514274869385)) (lf 1720444884563509310) (lf 15033524320)))) (node (node (node (node (lf 1597573) (lf 136348502524004) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 123157785346106) (lf 29140078338053) (lf 29140078338053)) (node (lf 8634058124478226456714) (lf 855785094336987158) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3482023)) (node (node (lf 385041) (lf 9372062965723380514840) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 1638500) (lf 11611234469) (lf 11611234469)) (lf 1794139) (lf 3506491)) (node (node (lf 117108525703317) (lf 13423181868) (lf 117108525703317) (lf 117108525703317)) (node (lf 65425170161703) (lf 9150639019429028773972) (lf 65425170161703) (lf 65425170161703)) (lf 15503777959) (lf 3408249)) (node (node (lf 15944730714125) (lf 12214337590) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371806279240076607646) (lf 6051162634893771505672) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16175194289) (lf 1116992772475125814))) (node (node (node (lf 4630814725) (lf 94568200896536) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 116561655005248) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 855771895499833376) (lf 1695823) (lf 1695823)) (lf 3326223)) (node (node (lf 1695883) (lf 9371783744745506291740) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 128656283091044) (lf 12819243183) (lf 12819243183)) (lf 12913288357932668928030) (lf 3342663)) (node (node (lf 100615582834835) (lf 136350985551916) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 15704342628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925227) (lf 3441023)) (node (node (lf 4228128799) (lf 116560447045686) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 5534689831825006821388) (lf 14161633475) (lf 14161633475)) (lf 1728691) (lf 136348502523968))) (node (node (node (lf 1630343) (lf 83569595121688) (lf 1630343) (lf 1630343)) (node (lf 1351817) (lf 1117012562409111616) (lf 1351817) (lf 1351817)) (node (lf 16040845519) (lf 1071961177267748926) (lf 16040845519) (lf 16040845519)) (lf 3178785)) (node (node (lf 9731940489) (lf 9150503880653881835548) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 13691027532) (lf 132503030849709) (lf 132503030849709)) (lf 6510338081) (lf 3473755)) (node (node (lf 1677893641) (lf 918844287226576948) (lf 1677893641) (lf 1677893641)) (node (lf 1414164371814629402) (lf 1117015860944076896) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 69826572574827) (lf 109961632866332)) (node (node (lf 14966579351) (lf 9371954895824997842998) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 6051207673089068548108) (lf 954875284410613892) (lf 954875284410613892)) (lf 17114783975) (lf 131954818211952))) (node (node (node (lf 1155211) (lf 123155503644696) (lf 1155211) (lf 1155211)) (node (lf 129205167022243) (lf 112163608625228) (lf 129205167022243) (lf 129205167022243)) (lf 1744981) (lf 3440941)) (node (node (lf 12013723795) (lf 9150666010240467468316) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 131955623329876) (lf 12282388643) (lf 12282388643)) (lf 15772442819) (lf 3391851)) (node (node (lf 50029859676187) (lf 126455917625396) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244535) (lf 9372063008604333998182) (lf 35738356244535) (lf 35738356244535)) (lf 140203773485263) (lf 1116987274916986924)) (node (node (lf 725166411895472272) (lf 1116994970222854202) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1663051) (lf 6125012668180596998164) (lf 1663051) (lf 1663051)) (lf 140203773386943) (lf 15435874315))))))
set_option maxRecDepth 524288 in
private def p23161 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1437146658e0a1992333c7290ccd17b639b85ec8e331cd42f646178e6617b22d9c7190b65005630b80148c2b185400a46118c220052670c05519c133de079805319ed34662e48d188c17020c3054471810611c214fc083053d106e042841a813701fc04d441d810a1072210c0850841091602e82448513020c144428181060a02141c08305050a160418284990b020c642428781060a1a0a2c05b0289053602d814c80eb016403a409780fe025a04cc07f0131051e02d814698e702046394191810206420c7c081031d0656040819487df017c1f743f180be0fc2652c3b9194931ae02e8c6a9a7b175c38a4d3b89fe00c269cc0f50293016c0a44687852e1a44340c7110d01052e02d814a82cf016c0e88167028919de343867687e7017c1f94d3783aa1362338c56d0c0d195632a86708d8f1a9c363464d8e4e193269ac02d07bd344e09f8106990f344c13a463b8106321a251c4a30e2908ce02a8232815f18ec0574d3380aa0c74678460d8c1a023a698c2e1019534be03d8cfa9a5b1adc3114d2b868e0cda331c66303e133c667880ae99c30ac467046c38e521b0a35cc0830576032a20fc085083d18d602880af0c6a1c9c3118065000a3392172c2e5019518e605786350c721c9c38d86230d7234ac1f24423810a108a693c1c500f2349a695c00700c934a618e8cee9a4f03cc18e8cfa9a47348c2114d25849e1682691c023019518fe31f80ae9a4302bc31a87270c46019267ec05102ae04e264bc4e1192d33e631a80ae99cb3394119406180a20182034c05100d1018601b806099df014467c86e50ce208c4007800519dd33e6028862b0c9233f2678ccf904691a9638286a48c1f00540578cf10c1d19ee372867a9a3f077419b4cf380b6077c0a346bf8d4e1afa32ac6e50ca9183630680ae8c6f18dc057418786b202bc6798186992f02bc2348c970c69347615f839a84e301ec1384cff87060e8a34cc72f0d31198e3228662854301fc07182a119fd346e39086ac999717a4396c5ed0e3e1cbc39646dd8e5e1b7234bcccb0d2d1c8639187208c7b18f40574d1985de0c22354c3a30d521a5a68bc2ef060f17241834d158b8617342f441af85ea0e241af40df81c206ba020c0df0081344e0578cf10ced19d639386748cdb1c6c3364d118cc6189e38d862699f7014c0578cfb0279322639d869681cb010c07246318e5218c2342c68505b11c562d985ed19121c522fbc7390bed32462e18c909a1f31dc3774d0d9952141a67fc047012d09ce03d8055041633fc139866b1a171ca433b4cf999f219b2334c05519fd18660dd819d015e0234306c6350e4e18ba020c07f0082025a1f3c6690ce2183430c86230d7a0f9a684c639015d0f9e1f380649a0f1c6c35c4d0583ba340e02d83270295340633886e50d7933fe105823299fb018400181368d0f1ca43434cdd99ba02ba322c71b0c8933ee3228cf98e3618e266ec63b0a3a04da344c6190d110f9e00383e6835f01fc0d78cdc8cdf014c3374cdf80c202bc66f86228ca71c143294ced99da19a267bc1c3026d33d639386688c9f1ca432746b78e4e1ada679c64f19e31ca431b465f8cbe07ba0c9c081032519be0798613815e18e430986450271191e32387050cdd33be09b80610c87190c676c7270c451906394864099c7020c6714ca3810a328a675c6190ce133a627a8ce78a86188631086fc8dff1cf439786fe99cb19c405786190c79338e1628284832f02040cb4ce1841608c20cbc0fd032d1a16057868519bf1c9c31a4cdd808a025a387c5990c3f187c3874cdb8ba6336639c85f499af02040cb4c798b9a31e21ccc73d0be90e5e1cc80c5072d33562b9860299a70f44244468b8d161a5a108c21104261702648c739192133460c081a2992317342fb461b8c361cb4648471d8e3a1a5a346c72f0d191876390861d0d5a0e8a667c1e10736032426b4cc98bda1394664872c8e731ce4310c6210e571cac2f646a98c421aa2666c5d50bed332e31086a907491b5636a861d0e631cc42f64cc98e5e1ba2663c1eb07491a2e39d868a994f0c24347c5ed194e1a3a662c1eb19870e94660c6ab197f186c39685ec8e2f1c5c2d946598cb232f639186d48db71b6c39d8656997717643014cb98e761b6a38ec73b0e3932de32c8cb58e461a3a35ac02b005a140a305c217058e0a0a238c2c505010f2e23684710796005435a87270c1532ce20a84348e171ce439d870a853f083414f828089a70ee42694cb1810a11541dc8422995f19a439386848d471c9c35143ed80be0fb2072c05901ca05b403a451d8e0a191a28ac5150a3a1702061c0bf018600c2656c5c51957142c654c5ed0de6329e3918730994b017c22a83ec9947115c2114ca188be032a64fc0fb08f908160ea84d08403081405a8200993b17642f54c9b818a080a64cc0e905d1325e39386cc992b0b042c744d3810a115420d44cf89a6031c2674c938bda0e8c396872f0d5532462e185ec991f1004646c4a5191717b436d8c898e761caa643c2c7050932161078280990710042a34c818b8617a42838c7f8e3e1bc639786f085270a4c63ec5ed0d021c443994c7b880212aa63cc5e90bea1c7463bc73b0e7131d61a585ea98e704140c84c71966e124c57f4c6f88ea11dc018459d85a61672636c2f506fe0d72635c20f05860912634c2d30525) (q (ReplayFast.packedGroup 6 0x2446398dfc9c1705f41af4e098e3e1bc42824e078dc2129a36dc6db0349196604586588ae715cc702c5df0c01380e2ee83490bd51d0e27a85048e4712f439185ad0b52150c37f85f28e4712f43a187229c03105421d44338c2e1b242194d9f89ea367c2a14723897a1292382c7230e0937fe2ae84f70a8537f604884389bf70d3403981768cb306a432c84849a6b006c69a4df98092026a6a3c0850106351a602c5c9180937de27a85071b37366c37b4df58ba2332a676cced00c9139625d84e499ab177c66a4df38b960df43014df18b8e0bd41c48dd69bdf13cc2e287149bdb17446c64dad871236b2627c3c70a09302e2008c4e97ef376438f419d833a302c1ac8bf68d23141c37a869097d30bb4086830897cb0bb41844bdd97ba2f9418e8be897ef01fc0408bf7181530163478d169803021403f843897d7021404084c5096d06760418c0117d606740cf8c0497d7300403f80831792066c5f54bff810a02045ff4c1389ea09b4200854897ff11cc25c4bf797fe0c745fb8c1303422f72611c5130b812ffe03f808118462ffc0d08be49bd7185c30f859686c709b41b185451bd31c0c34e470f8e1e185a6f3c3c3184b185c37a8504980301fc041808117ce30940d08c008c4318842a24cfd85ea33f26f2c6170c3e166a6edc0850106352a613c4f50a0d302e03f80811807300c6ed8c0b033e2fba601cc03184d378e2368c8b9916129a6eec6931bb933f60c08cfc9bc30bbc6534ddf804a02ec0a64ddd8e4a17a2601cc0303422fa26edc19b033a2f3a6ecc5c9197d336e2b28cda9baf09b46eac72b19120d726e9c215042e17026e8c50f07d1373e03e844b0d81073615b81cd1a1137361038222897f137425f4dcb8ba617d26e4c0e91b8f074c0654dc581d207540654dc3841a0a026ddc1d31b7531fe63f85e89b8313d42844dbf85a6324a6b3cd6707c936f60ad8bbe9b770afc1ca40f381060b1406540ef81de03cc5e0461380a6184a6dcc04d006136de104828f04e119de27d85e30b810b5e15482d70cee09c26dac1d701fa05326d9c1d906d60b141ca4db186d611c26d7c5dd068a17aa3a1c6e10e861b7c381855f0a86169c2f946ad996a1ab26d6c26d0abe31426d5c4f30a0d04ce07b818e825f04cc00d812e9b530f442484da78b921caa6d2c5ed0d420d826d1c47319a5368623984888dab1b542424d9f8a0a1bb438043e18b92185a1ecc3d9003e0f826cec2ed1b371a4c1834d9988e6122a6cbc473091d3656039817a9b27185c38185489b230bdc18b4d8f8b9a36362e18cca9b1710542594d89858a0e6a6c3c5a70a090b9623984b285bf0b7c1724d858aee032a6c1cd1b074907ce0fd81f3019536060f184ea9aff047c2454d7d85a60a520d3c113034d35ee1e184349af3322432b427b84f6154a6bbc65d0bd935d62e4872b05de32241b14d7385de0d8a217c463085d35c60f581a49adf11642c54d6d88da12aa6b5c0550d7a341c6758d09001608ca6b4c07d089a1b02696c359071931ce20f8423076610f2306c3eb1a5a0192257c45b039e31cc25781fb09a1034627c8550807b0344214803d0c19359e696806282cf03f40b34d6583ae03f40c74c73895e31ca6b1c347029935860e4831d026d357e24583de835703dc0e781ab031d35760c78193020a12ca69dc1dd028d149e2808d3a8a43148429385c09ab70afc1744d598bc218021dec3bd077617020c3c07b0566061a643c07b05660d646434d579a1609d2676cced046535562ba86009aa7081c0308ced0461354602d81dd0195353e0b481fe9a9b15fc3004d4b8ada15526a4c1e1072932860f08ca09a8f13e42ab46618ade032a318c0f5029907be0f7808d0c6219826a2c72707b933c622f8cf0865b0cc419685c09a87116c1f94ca1859a3282688cd1103dd33c62ff8cf09a830bbc1ae4d3f86320e52693c16902953406183868d0d560e8a67ec35f19f332243954cf7805e0f6a32fc6c10cbd33c6166858e8d9b1b341ca43b187620fca672c1dd02951cee28683f28e6f189c03246cd859a1802232c6cd08c90a8e02380e1054606ca39ac5ff059a0e72399ccb909491cbe1ab83948e530ec41ed4727876e0ed42e047238d961c6238dc0f5028d0cf60ab8cf6836706cc04b4335866a16e419e47179a020faa306c0770c191c4602a8ce48c330154678446f819e18621e5c46f07950f9e02b83e68e130adc6934707837a33f2139c2b104e50196028806480cf0144033406380a2018a284c5c50a1108c602a8230811f01dc047418980f20622203c07d080d0f9602b83e487d7015c1f543e980ae0fa211bc055046d08d602a8234827b014c09e413980a604e209dc053027504de0298136880b01f4202440980fa1022046c07701191c16231842c86131724184430b8b920c2a242c5c7090909d603d8274881701f420545e98b8617a2285c5c50a1514162e285048a0f171428346fb8e461c5a379c7230df51bb639186f28cfb1cbc33e46118e361842360c72719f11ace39386c08d631acc35846a18d661a82349c6b30d251a0e35986828cbb1acc32e46eb8dda1baa370c6ed0dc11b5e37686d68d971bb4365465b8dda196a381c7110e051b2638886c88deb1c4437a46fd8e761bf237cc73b0df11a9e35387088dcf1a9c37346d98d4e1b62369c6a70da51b9637287068dc7) (ReplayFast.packedGroup 6 0x3bf62e889cc9df703242684ef98e5632e463d4ef788021c8a73bc7390be52d3e5a785f48cff39dc33f4ef58abe150c2d385f49de707ac77381a89de3156c2cc4eef85a616626acc5df1ab1330666083a89ddb0a441854eeb84421734775442187661082775cec31a29366e2d58d9a9dd3011404b411f823e1242773c5c91aed3b961708268994f17246534ee38b8a3a92770c5e31dbf13f42e04edd808a038c04b4edb897a2ce2730c5c31cc2261a76cc5a71b193b5e6c78b449dab173c5a64ed388e612246cc83b300960f6a751c3471d451c0638086f30a2136762e48d9c9da3159475386ff1b95187630e85e898ff31fc3a14ccb8b9e332a767c46d165d3b362e38cbe9d970f1c5414ea384863a8a764c3c70da93b1e07080969d8b088472f4e9f8b8e3a7a640c4f30b9e3202761c71f0d1a0c1c2d78c809d83178c19d4ebf818a07fa75ec08703513aee08985c71c313ae61678c929a630b9c6984eab8bb21802348c22109e61a447554eb78bae3ad62e28cca9d6718042ad85429d63173c2f44eaf8b923aba023c04701353abe1108e969d5b0884755c2ed060d23b61df88ec9d53185c3818ea789ee15942a14ea589ea3092218c3c7011610c26cecd9d0bd93a8e2f18e3e98fb022c63e468588a61a12750c4f5189d3a7e38c868f06121b5c2d884849d3b0f042814e9b843632b2727ce4f09093a661dc845508393a5e27a8d0c8bb7176c2974e959a320c241768994911b07ac0f2888c90bf217c4614e938e021bb43a1498b8b8617144c541ab835613a2748c5c30b921e3a6b9c1811ae53a3e0ec839a9d1b124c5984e8b8baa0e142fa4e898ba217a2743c1131bc317246f0471d8706345438e8d409d0711641638e829d0b177c2974e83851200bc2114ab989262ae270cccbf0e621c7c65a8e190bd13a060f581a89cff35dc0d44e7d8dae121273dc4f3184939e62e985610be52c7658e8561162939de65a830a9ceb157c2b28ac8962f157c2b28b1695eb12f457a4e73892a219a738cc9f0b8139be0898be50d5a0ea2736ccc1074d39ae6b9868b1a2d2c6e2ae8b1a9cd30e0c5174e359c6a2b3a6eac2ef1ba9399e29c83dc9ccb170c2e389789cc715846e54e61997e1c7c68a4e5f8b8e044c72d4e5d8d3231b272dc68f061539662498ac290bf079c42f4e578bb2181272ac493154d394e29c860c9ca3073c1014d938b8a364a727c5b10611364e27a8d928b1b0b1c2c64e4d892626126afc04d1abd061e0e28186990f0714643403b819e00ea35dc0d70d75073602a81cc897f111425f4d2d856634b2391c55f0e4524f60e3893c9b9b00dc6e64dd188a237426e4c2bf1b9131e62e18c78880b1104202419183b6064239ac1e10e6938a61628e288c1715343054c858586321263ecc7d052d107e20f841d08e60ecc2474e4b8a1e0f9a724c07900f635ca723c45f1c8b0b1c0654e4389ee364a720c6830b9217b271fc2fd066d06ce07081b29c2b055c70a4e3d81aa0f9a71dc5bf067538e632180628c1b1164163854f0b150f9e30683e69013082c40446478c8e2eb4323815917612bae6d5850709ea2baa71bce35159a15745694e358ac2157c5634e3396320f1c5764e31808603d40b2812c9c5f11cc25a4e2d83b604ca6acc5c10e4e162627e8030880b0eb4213840486670e6c6ac8394865f13fc20985508423021402d8333065e08442e083c10061161e2c380c90b1138ae02480968e6f173c39b4e0985da1c5239bc4f31c1217a20f7c50f0e6d00ee01d81ee832312c40c84e2986ca0a7a713c3191b65389623e85c09c47170c6604e2186a6202a688c2d30751034e0de80d31a2106b60608021035a0d9c0c741ef834207ba688c1571a22018a6c0c4bb1b01387e18c86189c3b09b46364e1b8ac20e146e547ed84161c42334c2b10cd11ede3db82d30fd920c641882d30f7d38662d583089c2f0dcc0c8446f80f211ba70ac2b71a51384e1a681309c2317342f94e0f882a1542337c1c30cdd335e1b98cd69c1b098c2d04e078442142a306c013000a18325a4c4f30a0901860308623045e1b021a2c5dd068a2d22680c2ed1a0137f66cd8daa981305645d646478c8e055c0ae8bfc8c8f30240a98c16827b08dc323813c99cf0e146668b4f87461ac43a24b4980ba016c17b833a8d7718a435d83e5000e018a1f3c3e704652b862dd85bf04312966144837105051cde15c82328da31cdc368448d98de1232512c3b30835260e2f08602927b12840c448ed87821702404c2b1046d0d8e080814c812711642a583c1083902462e785d10b9627545a48091165a1314302860106fa0e3c2ad8579144a2d3c2e185ab0b4e17b439586a10dfa0d7c2a1817d07fe12da048c5cf169217444ea85ab0b52170c1b1837d07220e4c1c78a25012612ec26385ff012213e42f6872b0d4232e41ae84a504d60ffc2ac40919012201c06580911449024e40488070b9618042ad85830af2032c5a785ab0b4e024c2d3840119cd02465a78c8f15c202441af869f9c0e1a7a1b1c5a70b52172c2d585cf14b22d2440488070b86181430184bb0992131c2ad85850af2032c5a78363144a0dbc1b88373130624f447685ed0c2e1cac35886930e0632e418383090a8a129c145819b07511b7e38186de86c72d3c647809395c22d3c24f809106c624f40498c730871024624f818111da))) (q (ReplayFast.packedGroup 6 0x9a2805c40f0aa1402629a8afaa00f08846fe50059fc210d2801c24504d1400629c8e549b0b17446c24b0b91ea044c5854fff892e22027fec1fd09dd3fee2ea838919b13fe627c85529fa715747e98dfe9fef13e42bc85528def09b437b4ff58726051a1dfc3bf095a108a7f9c337067607747c381469fe317146544fef897238b425945898442162267bc01d19ed3fb6022809a9f7f117c7df4f9f8af23aaa7b9c45f08ae034277ac2f106111cce23684f5078e141420087329c97012c2444a6f89f23e7a2b5c56b01a127f615b8234934b16dc7b9473994de27f41c489a48beb114472545a58b0e162c22f86048b47168c38185431dea169439c45a38e82185c2d185f48d5331b41bf86a8981305846044feb80520f6a7f4c14f028d3f9e6e982809fcb115c5124fe383be122c23b8146876f0edc1ed4bab9ba611c241cc01b10712e9e17a835e91e7076c0c748c583be052a0aec15d17562e9a16bc20905160b5a41cc02d07b5198e0de8663026d05460a88bcc854323cc41c81ed11890a76150829d0431311607e8c449fc311541dc83f29ad735ac1f5800d1fbf004c388445388a615a27eec41509713b0e26284b48987130c27345899d86169c2c44ec39d8617a27edc44108cd17ce2e785650be53f662dd84b509720f047884fd784d615527eac45708353d8e7b1893e9fa7109c2cb4fd198de12226b8c4190965343e7318d0f1b55087e10f8d168caf0bd46b8837f0cae32241af404d809a3e5a71ec2ab1c793f3e0e7818e8c2b0eb401f86149a4301446904fcd88922fee1d783e4842f0a1414082170aa1064607e81908b1b153c2c6415d82ba055c5fd4fcb88c633227e4c56d0aa53a0e06a806484f713e413d4e0b896a0bd4705401188a2081c0084e0985de0d7a6b3c3c307f91fce3fa8811097a1fca696c113194d0c8617a837f064133760e28d2c98eb153c741498b8b92262a38bc5dd18e91c1e2e48e0880c3015403046bb80a63372008c50f0e2e07ba001c1570d76147438380110006359a776ccbf0e621aac65a8eed07513f1e0868d189f8b010c03a45858bbe16143014fc38226346265bccb71a313f060fe85749b0b360c2f443a785a60e9a2bac5751b093efe1608dc49f7b131427546ad8d5a3e3a666c4bd19993eee2a98c850a5d3ee603f808508753ede040808509713ed619c8247067d3ece09f833a9f6316dc2dc8106975705740a88baa9f5f3a3c19a4fad8b7a16d419c4fab847608627b0c5cd1ec114a629485c0908f0e0c4234fa983c20e6a7c8cf9114e93e9e7be85a09f4b0bdc33b4fa3881a139a768c4011da13e8614583a29f3f15ac2a94f97810a3e5a7cec2bb05093e6e15d82c10aa53e6615d8280988b075c0a34bf398a62fcc1488c44841b08341434f97876600c27cac3bf083534ee19d8d3b066d3b6e76d8b2e9eb302d47ac4e658b9239927c9c2cd0b213e4651d837f13e13e3e1c183a49f1b3d3c5974f798bc60bfc2e04f6b9ed63de27c5c38313193e261778dd69883310454e4f8786763e1608085c09f0702dc05a839a9f030bfc19b4f7f8aae15c41404f7b85f20bec01842ff85fe3dea7bec0b7017216427bdc30100613de64ff8389134d3dde19d8f77066d2bd657a8af69eef0b140ee839a9eeb28dc2b28a3290bb217452d4f738b7e0cda7b8c383070a26427b7c493131d3db60fc84ec8ba7174c4f44e7386fe216a4face73151126764fa838913393dae1c28383133103e607c80fb0b81321e1058c869ed30e0c731485d949e125c42e4f678976139a011c0170046016402f83df07f93d9623c841c98e72bf424b8884881b10e4639840d19453d8e4988497107d3d862e98b4a9ebf0ba413441f389ce13bc26381f29ebb13d42a14d2388b2348a7adc3c7150d2d3e1698b4e9eb302e426c4f57870a1ce47314f55870a36fa7a9c3c714f53d466d58a6c9e9f11b45804c7b8aba19fa36fc6df18f5366e24c88808b13366c28344fb89f61622770cee100613d361e7848e9e9716c42534f4982123d127a3c49312613d161e184908d0f0bb43434f4386fa330a7a0c227045600c233ec67d0d553a5e2e889ce8def1bdc634467f8b8a32fc3958e970e1a1bf42cc828b0cfd3a4e749867e90ff125c43f4f3f83da330a79ec3c7150929f61e38a7c8e671ccc3774f3b8b8a36fa691c0851a451bfe33f86ff0bf13ce665f86ab1a212cb625e8b2c8d0f08843434f378212329a79ac5c5197d19fe27a8544852f088433f82968def309c34186f69bef08846fb4f338b920884798c731196a1bb418385af0a0d3c9e169859d1e4e0e8a778c2d31b7e32fc1be870d1de232ea356c6ad06113cbe22c88ed08453cb636f8542885b10042164f2b877a0fca794c5c51d2d3c0678084b89e4f187c3574f258ab612ec7554f238202052278fc2d31e3d3c862ef86029e3f3794649855b06fa32ea78ec3ff1af53c6e169870e9bcb0b4c6f24f1989760df472b4f178ba62a8278ac55d1ddd3c4e05c84d69e23115c20e4eb389763aca787c46d18f53c36169861c8d0f1a1c18349c58ba2173c4e24cdb964e2c7c66d8b189cab2a7472a8a889e1717342e885cf13d53c260a383349e0f115c22c8eaa9e0b13dc2ae85449e0717444aa4f0188ae135a633c97b09322112620c49910cd30fe61f8c6709c6310261fc4df09ba30fa77fc2ed194d) (q (ReplayFast.packedGroup 6 0x3f4004806f028d00362238bd680132f5c1178009088a2f640068e15173900365ef8bc717ae00242228bd903c22f3c0ef8bbf063a07545e181db01de08bc271815907e2198a004cbd7045e2f7c5e381b9001a073c5e1833d00122f3c0ee81d903c22efc0778bd909c2056430981390572192c36c86e7093a126c25f8ecd0b9a0e62004cbd7045e00340048b9d067a073c5e18bdf178e01540dc82b7015e19941f48bbf03be2f6427083f102c207c21f8c3a11cd10fa65ef8bc717ae08bc19e81b9056e34ca19ecbd7045e2f7c5e38079014a2f040eb81d9177e003c5e74009839e2f0c5eb822f17be2f1c19e8079000200245e081d703b22efc5e781571c72358219ec1cf17862f5c117800d17be2f1c0dc8b891c2a18d45ec82b7055613845e78f8500d218a43328c9303e1073e5eb822f001a2f7c5e381b914d6073c0e98b9d17822f3c03c82b70c6908be06b8fda801b14340068bd3045e2e741fc800d17a6031c1f8422f87d22f7c5e382b7045e2f3c7c2864306790fa6286800d17a6031c1f483b117a10fa601c8cde800f018c00383ea801b2f5c221800d177e075c5e0807903722f7c5e3805503a22f0c06d81dd179e0adc05786e31a12341c0ef8bd9018e03144fe8593097e0fa46e885ef0a1a163c5ed413b84ce0542006cbd708862f7c5e3800d178629ac0e781d3173a2f045e780d70e1100365eb844317be2f1c02a81b901b6138c0ac813b0c96191435f86d30db20f946e88ef7093a003468482ab0e1d04ee0ac8bdf178e04ec80a9016a03309645e246438c8601a27c2c1d303ba2f0c0ab8bbe99bf3e145ef8bc700aa06e466f80791782075c0ec90189c2b2f7c5e381b903be07840ea8bbf1c2a2f3a80cc191179d405e18e8bce9c2b38545e140d581aa3f6a80ac1b903ba07645df80ef02710cf60e981dd03b22f0c19e8bbe864b0c945e74fdb94d62e720b0c1d117862f340b0826717393e166de816103a22f0a157c2af1f090cf619e8bc09f2309345e6452b8a563e2e22e83f29f0b093c5e5425184a22f3211bcbcb04c62f3209ec3590311003e0e48053063a04f46848cfb0cda003c11b413d8012002c09e4caf8b2a037415382c9058a2f1c5e4825b178a19a465782d89f0303fc7c24c9797aa3f845e9428b828a2efa138c2a905161cbc13849fd888a325a35bc16100d1091e5e6824717890ee629f82888653016407380ca839b2f6435b806b029e03341f2800d000e2f340318329064e189c5e381cd179d01ae03589fd00df05a45e6406b97ae05ac02d84430882111c5e98bd517b602141dc8fe1194a01bc2f1852b00d63e024fec17b065227f45e34519888611042238bd317aa2f6c28c8fe093fb2e740a78319014210fc0bd832b06460c9c5e78bd708862f4c0348f2b0c46143467a89fc80df10fc0428443088a111c5e98bd917b60ee41f6806f19413dbe5e68329178d36e63938db882cf081c155844300ae037422f845917b22f5403e8167178607047b5cd091a0e3f320b3c07d0886015c7e686bd1a0e33ac68482310396071c18c8bbf02ce2f02796cbcb01ba00dc03286230d6e2fe45ed84591f9a2f52739c0d700c939a65e5826117990b6614582d89aef0ca45e643bf88ae0efa192c3251799355e02a863f0e221b1c009840a8fdb01ec3f64d29979236cc5e0425b9846096a693c50f08a2341c3368ced87d6335e00981ee9847037460dc2b90be91b3e2218bd684b72e7412d8bcc88cf00040058cec83232efc6de8d28815310940dc80a9179e07140e48bc1177e12c40c880fd19ad02a622b809d015206e42ff8cf11f260e6c2c9853f0a9e0d5c2338bc91aae1b3a60bc5ef09ad30460dd8bcc97f32f2c15780dd0bea2f8e5e38bdf84a62f320ddc1b90376349c5e141bb837636d45e04bb183de2f4a535c267179928d61b2837908e1145e28b8c22946339a453449a3934627ec39c87371f211ce639c8a3506fe27aa4fdc9e714d60dfc51849a39ed6265c39b8995932a268c1c489fa932b0e141c18994932f1ce41c28383132d218e4238e7310c5211e423885093f32ec40ad8c1693433dac7c849939ed626841c18993070a3dba4d0c99d092626841c489f892bb056c0af816117f10a36146828f05162f8a146cbdf051a306a215ca51118e044c4ae4429885630442148bd6885710ac2138bd48da3035c3688d769c6738cc5b5413b837a04ea77bc44309c611a26aac4c71aa935de2138fda9ac70764083484987660f72181cf9508360c0c2e044e983ea13a2423c8471091176e27c85da93270e0c1c2899299ff040c0c74ce9870a3e2a52ec9c9143a0dfc5294a29945227641bf8a5c86cf0d9c7c14cc19e820c5a61bc6b119fd2fc60bd8d6302e52f9e1a18d90976f0bd41bf8dd68fef1fac24987f68d5309b416986a88f5709b4042807f010602040458bf117ce10040c087aa976b35dc6684ba388023cb42524ba18b76155a5cfc5c519d120b661b8157183d209e0a98c0c8d5b0bbc356482583d6330240dcba110362e7c1458ba290370a341478bb4902f02f405d83948fcb209c40d8825105a205c77b87e497670214041855697432e845d98291176d0c0e017802d06053b7e2ef8ede91e700b423c8309897223cc259410b85e6042c184470f8b861c3a809c535194940461668552a01f22442318876a01b36ac288821b045a) (ReplayFast.packedGroup 6 0x27c076802d1a16193c13a81890a7e15040ccc49f08462f520c3c18717a606ec5e38007019200b412083f2830f06ec5e38a6b173a014407e8bc1000e0b245e782c317920d6406a80b701da00242288187033207bc1d08bc31a9e2f320f7c0d505ae091a0ddc00d01aa3f6c056805501fa2f0403c809f1a12001c064802d0376349c5e941bb87e6143431a40ad800e032405b80fd1782040407f809f005a0084012809d038e07145ec8bcf194229ac1648bdb173a2f1c0dd85f517a5001e08080ff005a02b40038bd3037714541f9413997aa14347f04007800e2f6c0128021001202b4065824f178e027c06680af94d617d45ce4007804a008400480ad019603340038bcf049e2f1c02a80fd178201e408080ff013e00b4057829b0a7e0ac45ea81bb02720c942e0854d073a2f2418c820b19c219ac3368d0b0d86342413a818303dd04e6004800702722f3a0ddc00901fe04040038bcf05360ac45ea850d0a4206ec5e942b18a9604e42e0429b815e02b40038bcf020203fc28b8f92837700940108009015a032c066824f178e027c2248a6b07ce2e72057c0250042002405680cb019a001c5e7824f178e015407e8bc100f2040407f809f01da00b401585fd0bfe17045ec81c703762f5422584a1015e18f431f865319d61b1c49e835703de0a245e48d3f19c107be29f84f907d106ee2a58398827b0c9c5e641398bfa0cc41ce40ad849e2f1c15380ad179210fc0038bcf00aa03f45e08079013e04f45e9845b08aa11745ec8bd517b6071c2508d690a8218fc31186c7027104f61278bc7054e02b45e4843f00aa03f45e08079013e04f45ed845f08b22f645ea81c71ed504f6105843f01fa2f0404f81ef0a1e19cc3f686bf038e0a6c5ec83af08ae2f52056c007179e02b45e68327037502b621f824f178e015407e8bc100f2027c057863d1a1218fc3298ceb1a0e1b1c0568bdb027a11545e9850f19ae0a6e21f83ea827b03f45e08079013e10fc1278bc700aa02bc329863f0d8e02b45ed8d091a0e001c5e780ed00562f5414d828906ae24f409e429b97aa2f6c21f8079013e015431f86c71a12189c683853f0272128409ecbd908b62f4c28783af07d504e621f802d0036102c20483af075a10945e98bd107b60fdc5ce813900d102b621f80ed0056117422f845917a62f645ea84a1127a0ebc0564007849e2f1c02a80fd178201e404f80ed0056071400382a70562194c09e843f08ba117c22c863f17a62f645ea86c7094224f41d783590536102a09ec2b10ca6001c15380fd178207141278bc700f2040407f809f0056002409e850d0a422f4c18f8bc914b20c6c29f854f17b22f5422784a11aad0c7e0e2809f01da00b410583590fda19a40c484490cd6127c5ea8d0b084614fc13a431b94b215342a785c109720fba09ec2b10ca6001c15380fd178207141278bc701da00b4015832507720c6c5ea836b14b2328c5e4849f02790c6e016800707723e2c5e982a701fa2f0403c809f038a093c5e3805501fe0404192863f0d8e0ac4352865301da00ac5c483af06ca29642c88bc90bde17ec1ac8cdd0b82062418f831b09e2128a1b2c055001214fc205849f07de17042a6836487df17ec26c43b9800e0a9c07e8bc100f2027c0e2824f178e01540168101064a18fc36382b10ca603b40158bd907722f54250893d06b22f2452c853f07d3102c1d7833c87732f041b58399896a108a1b5c0550a7e153c1b2cc8717910cf67c58bd2864b3e2c15cc6cf17a50ac600382a701fa2f040e2824f178e015403c810101fe027c0578bd7088611045e98bd50a423f82157c44517ad001e00382a7845e2f5a14dc53f14b22f22003cbdb0536001a141cfdf07d5001e07e8bc100f2027c0e2824f178e0154153863f0d8e18f4372802d000e2f64141850f17a63f841f78bd507ea2f5c250840517a10a0e2f8809f08a614fc1414007854e00b46a18bd3179a093c5e3850f00aa03f45e08079013e071468486271a0e0abc462814f02d6001c5ce42af849e2f1c28780fd178201e404f81c51c3d0a9e228844d192d0a6e5ed824f178e015407e80090a1a0a6c2ef85e302960a0c006853f0a1a2f6c5e081c500f2027c31e80af0dca194c33285690be22f647b9814f038a03b401080250012032c26c84d7093e136c0fe818917860e0c0f8428381fa2f040e2824f178e027c0158282853714345ed80fd178207141278bc7020203fc04f802b0b8213e4141ca59179200343f6424f9aee040407f802b048a093c5e982518a4a14b42e0424f820203fc0158245014a2f6c1288b9d17ae073e1278bf8815b102c1ab83b8813f0a9c0568bdb0056027c0e7851b0489073e04f8f9117960ab419241b9805a14aa056c2af013d029e49e8bd4814b148c294409f978e0adc1588bcf17920d945e382ab1796002401282a7014a0ca45ce82b7179e00846e48bc317ae0ac45e482b917b602b404f802d00560a241ca8d89060205842bc81011f162efc0018bd2814b2f1c15b8bcf054e0024052839b05622f2415b8365179d029615c8bdb08b22f5422e8bd3075e117c5ec82b117920aac5e582b7179e029c05282a701da00ac2bf828305120a6c1ab836b178a2f04103893d0ca2184401b8fda82c317f42a685c082b318042da85508273053c0048dbd1a062f32077c1cb038e07045df8bc11786)))) (q (q (ReplayFast.packedGroup 6 0x6f4001861302762e72009c00f014a2f6c07e80a717b20a9c04e8bc700022f4c0038bbf00a6027c010802514d63efc5ce8bcb0c72004c35e86bf19d618b409b813500d1004e0008bd3013a2f1c0128021014a2f6c0538bd91f7e2f2c5358b9d1c7a14340038bbf013e014c00782a701fa18e422f8055178200b47e683e517aa004c25880a9083502960008bd3013a2f1c153809f015d003e04e8bc700022f4c0038bbf013e0a9c0528bdb0a1e003c5e782bf179632bc5eb40a5813a2f1c0038bbf013e03b416682c7179e2f240e4831d1a5d02765358b9d014a0af45e580d5000e2efc1648bcf03920b0c5e4807b013e0272052c0a717b201545e081050206001c5df809f01da0084012802b00120a9c07f8bdb014a03f422f824501960c6467d81c9179e17fc7ac818d073503fe5eb8255173a00040e78bd2814f2f8c153800117a6029c5ed850f000e2efc0e5809f1ad5029e0538bcb000e2efc0e580551782027c076800905820a9c07e861319f603fc0a78319063a2f0c5e780e9072a062c0ff40fd80aa2f04016802b00f601f45e480fd17a903fe0538bcb054e001c5df81cb013e03b4309815702a209845ce40a79fb603540038bbf039600045e980551782027c016802b1ad6143c5ed80a700f601f45e48bd5058e03f622c854f0512063421140a7800e2efc04f81cb013b03b46de861280ab00045e98007177e014c04f807903862f7c5e381871796027406a850d00aa2f64227863f0d7e0a0a02ac00117a61b3c07e8bdb01fe2f3c2ff8025030e2f2c02a80210012035405380cb000e2efc0e1807900a6027c07686370c9e066418c839f06ae062424f8f58833301e45ef8bc7000e2efc0e181871796035404e850d013e186207fc18717962f7c5e38007177e0c7407f418781fa2f6c0038bbf00f200045e9809f0042009400482c1054e029c065832901d22e745e18bd702ae110c33740a781fa2f6c0038bbf038601e40008bd300a6027c21f84590c7e2f5435f8bfa813b03f45ed8007177e070c03c800117a6014c04f8bcb01aa061c31f86bf013a11645fd8bd4813b2f2c06a8007177e070c04f807900a6061c31f86e70c6e342c5ef8bc7013a0c745e7831900aa03f45ed80090e6a2f640538bc9073a2f7c5e3820b000e2efc0e1809f005a00242f784c1093e12845ea84230a7e1cbc13a40a7800e2efc00480fd17b62f2c02a809d06322f7c5e3831d179e1cd45ec80250042032c06a81c3013e01e402981870c7e1b9c31b864f01da00b405385ef0982127c2508bd50a9e108a053c0091efa0e7c2a78357014d061e0038bbf17be2f1c04e831d179e0c645e5805501fa2f6c0008bd30012113c5ec85ff073902760008bd30d9e2f2c06a809c81ff035404e80010571015606a80fd17b62f7c5e38007177e070c0008bd3013e03b4016800901920b341638bcf17920c741ac8055013a06242278449093e2f645ea84230b02136207ec2a700022f4c2288bdf178e143c0038bbf038601e4029809f0c7a18fc67586bf19d902862ff8f58813b001c5df8079038603b404f8cfa80030284000851f178d00065358b9d014214340008319000e2efc18e80fd179e02740e18135178236cc5e4866919ea188c03440fd800e2efc000831d179e027c050850d01560c645eb822f0fda2f246d98bc100f21c441038e29178902ae28c8bd6814300b41f98007177e027c076843f08b611545ec8bd517ae072c03e822f030e184a000c007177e027c0768001087e116c22a8bd917aa2f5c0e5807d045e33ea000c007015614743148a6b173a02845e38001179636f4006c0d500d10006000800d01fd02865358b9d01561474314864919d6027c09b80fd1796028400040fd813e019607e8064826f3a0c07ec005046102ae0038bbf03322f3c09b809d0156072c0e18bd91782040c08280fd178e2f5c0008bcb013e00b400483f30a1a148411a8bdb0ce6165436986a708d2159c26d8c1681fb0b2407e4137800e2efc07681368333001c5df80ed039204de09b818794d636f45ce40ad88ce1862000c007177e014c04f802d00020af415f82bb178e2f3c5e481c900f602b41538d088003001c5df809f01da0084012800901960ca406680e9173a2f0c0ab81bd026e1aec28e80010c52018a07ec025004200240658007177e00b40e581bd03862f645e18bc1095e040c07e40ff83722f6a07ec25107e502b6336873b10110156328866d04160c741184007805a061c5ed80ff067a001c0c38bdb05822f2c1658bc700aa03f45e082cd179e0b1c5e48359041603540568079013e03b45e68267173a06640a7816900d22f0c31186290c560e8433a86a30c9a1b04332868905b60e2c0f88275031211243914199800e061c5ed82cb178e06641638bc919c20c64004814a8333001c0c38bdb05962f1c02a80fd17820b345e782c717920d6410582c11796035405680c900f2027c076802d0cd619b4685864f1a1209d40c484490a7e066207fc007030e2f6c1658bc7058e2f2410582c1179603541668bcf019203f45e0810101fe027c286852117a60c7c32a8232830f001c0c38bcb05760af45e48bc7037619ac0f7850d0cd107be0dd866b000e061c5e582bd178e0aec5e4820b1762001c064802d07e506ee07e8bc1000e061c5e582bf179e0aec5e48359057a2f1c10580ad0192) (q (ReplayFast.packedGroup 6 0x29a11bc6a1064209cc63641a38226068a11ac3d907ba012421c423384662df42b28b808467157c2b08b7a84632dfc5c2855d170508be4168bba8417178419b8ff50675081e2e285c7151d07de27c84fd051107c620a8fef08f604b402580451c0107be58184971115073e2ab8551058e163a0e6c867092e2a220e5c9f51539059e0b3828d17c107261a58c9c838f0b2412241c586fe3cfa0e1c18103ca0dfc6688d79174d06f620086df0a8506ee0868efe835b13cc0d641b9878639ea0ccc55b0b2a06620d6c73d0e7e1bc4379900c8333139430441918a76247a0c6c5c91e61062e01c85bb1fb9062679e8a948147028c28186b5003a04aa0c3c5df098e160c30041698e7a1a6436e8f4b06bd02a622b80a882cf021c1468c19052230720afc3bd07d9055600e802b025905461648d48828b02dc75f413d81c2026209dc5df0c0904e63668604826f134c1fe413586fe0e245254105816202ec101410384da3c1207fc34d024a122c2df847508ee330207ec5451bd20d72079c2f71f4a3b82077cf71133d03b60178281050e0b1c19740eb88c6165a074c56d0c0503561bf80cd83ca3612057c5710cc102b617b834302420c5a053c1e51985029605380a481570a941b88c75087102a61d98422814f14d454d40a58b9e2caa051c02d003e04aa04fc94d1286118c497409d813a125c24c8af6813b2ce424a8b0080d301a4444406f805a106a035c06b17fa057c5d6406b82b605545d4406980d221fc43d4069892621e2032c5b70b7e0ce2031cea709ee1c02030c4f90a79015e5c58e7e80ab0edc2a840539aaa3ff40654051981227e201cc4150aad004e0f282d3186630d42a08c2e801f171c6f1400b8b7a16d419b4009859a371a003c84710c60e141c48852800b161c2c784590aad00065f18bcd00020aac1318bca800302ac5f18a6b173a00240298bc5040e001406680b7000e01543118cf504620c640058675001e2f2c1388bc9046600045df80391b6601840e18bc08017014c5e2820700aa188c67a8231000e00140668a6b173a0144009800b0d8101560298bc514d62e7401b8001000a03346de806280a709745e6400b80f601e40058bc91782389c118403980022efc00280cd14d62e7403d807901462f245e08e2719dd003e0038001177e00140668a6b173a03a45e181bd19de0c64007807b00f234a2007c001177e00140748bc3037a03345358b9d00a21b0431186b6800f00045e78005019a29ac5ce8bdf001e2f1a000c001001205347b780391796001c5e98001001205340a3806b029e0c6400280cd017229ac5ce8051045a0aac02b850f17b603ac0fe81f702d201a4029862319ea073411884d7001617fc2f08d09179e38fc0e2805480af00e45e582ab14d62e740038bd3000200240a6814700d6001406683e680730004004814d007204f45e74039800a0004004814d028e053c18c80cd14d62e7401c8bc7056e354c80c4039800200246bb814c800f0004004814d028e01ac18c8005019a02e45358b9d000e2f2c0748bc302f60934193832b06462f1c5e78f2b056e06fc28680ac801b124c527400794d600040048147000a0b3c03780ea800b001c5e98039000a116c0778bd8800b29ac5ce80051b7a001c5e9823717be2f1c01c8005177e07245e7800903862f04040805f03962f646508bdb17ae16540798bc905560354006862b0d120b645e6825d178900165eb8065000e2f4c02f823717be2f1c1558a6b173a0004004814d028e0c640a7800d0c4633d46708231046a2f24002850d01063f841d880cb17aa2f44163805717b500365358b9d001a08da01cc065000e2f4c11b8bdf178e0aac5358b9d01aa02745e880391a42119c03e8138813b019411b8bdf178e0aac5358b9d01aa014404e8d09013e1434233409f800e2f4c03e8bd508aa0ec204eca6b173a08dc5ef8053178d01965eb82af17b208dc5ef8bc7055603545358b9d00ca003c5e7800717a6017c223844117b62f540428ca080cb0004004814700d60532009c319000200240a781350515001e5eb83e3046e2f7c5e382ab14d62e7406a80091846004c2218bdb07ce14340038bc901060b1c065805b177e0274032807d0e8e394c5ea409d8392027c5e7400797be2f1c5358b9d046e0aac22180d507ce14346118bdb07c6004c1058007179e0b3404e809f177e3544040808517822f540e383af17b217fc7c980530a7e19e436282750306102a04fc2cd0012070c0de8bc1178602040d680ca813b2f7c5e3807b088629ac5ce823705560354032c0510c71001e5ef8bc7041601ec2218a6b173a08dc15580d500a2000400480650d823424311866d00d208c40a7831d000d01965358b9d046e2f7c5e382ab01aa000400481c9177e01941188cf50c463fa4034406583922efc18c8c1080af10a436883ad1ce6157431186b3080d01560c78bc080272f4c5e38013178a01545ed8c231fb5004e1558057045e10fc12d8bdb08b2117c5ea8bd900fa0ebc0098d091a0e0f92009c0010012072c5df8a6b173a3f3435e86bf19d618b40348065029e004a02ac2cf02ce3cb45ce40538556035400080090c4e19b40348137029e36f4009c3190289003e5df81c90321001e0a38bbe800707046e7400180022f4c3678bd7001e02945ed80fd054e00045e98007177e027c07680131786) (ReplayFast.packedGroup 6 0xc8c540416184d6058418d84b90bb232ec72b8dd30b0212ec140827986ea0de413c8a7b1402257c22188c884f312b41038279119a12c423683c708aa091c505427984f2234a25cc31b0a7912b65558a8b155a3d4c22a4215952e0c8c548416184d60df40b082150bb22eac1ba831b095a29ec500844312bd12b610384b9155612b454544b9840e09e425684b19406110c4b044ad878e1cac22a8c89141635044b542799412110c4b4421582c20b1413582790502085476f853c84f3081c1be827906ea0c6c2568aab15162ab4257c3c708a912b61038963095a110c50144ad88da044c7648a9e84f329ec50081811b49058616282790502085c10a816084f30df4135820704f20dd451a88bb1baa22a2251c3c71cf5127e7cd80e305d100e620a80390aaa13e4678449d8e1a3bba24dca971eb62b0a23fc017081235c40184469898a16ec2da84b30a960eaa233c8a90442234a232c38f1d45117e00b852688bb1314273445383fa3ef213dc57904f50eae2628600868b005c1138f4109fe102a175ceef1e6a1c320d6c1ad1a210b4627f8fd4836315e470241ad8d5e187c777416f8bbe04ec300837d0ab60d742d7854482b70f3c24440c19f02051a008c3ab002102ce2e28bb480bb3fc46d5405b84da3a4a02cc81b02b6059a011c58b0c0100862df848e802f005c3fe85350f9d005e191880b0a760c8c02e87e10fae0d3c1a487850f2a0bb46fe82210ee20de43c280230ea2117406080b300b60164010801702dd05ce1bf8fa118d905be0ff875f02560434168402380ba0d1c02e8023068a0d4c3f0413189e61c1a011c0230f3201741a6835300b601640b981091bda3bfc3c740238f3201740b7802309220f0c02e834d06a63a4429a8df5105239ec40f402383c614e4011879900ba0d4c3f785d108ba36142f4837f0e4a1e9435883a906e21edc3bb40eb86fa017e0cc80ea80471e6409880230ba206b42f4871f0d1a016c02c84930fea07e40b9810908a5008e02e8353004614e4098883106f21df2011c5390046388402e40238f32174422e813108fe201c02f87fd05d620441c281b1097631e42ad855f10063db401184f91c1e1fca02fc7f900be01646b3873685d7017c02c845f10060ff41e18c7f0ff106c6673845c82631e64098876308ba01740d8834d1cde1e1a0d8c47f00ba016c02c8021002e078c7098172826301741a68799036214e423f8017004204c42e8805b00b205cc0f182eb0bd21c7c346845397ca1e1a175c45d05d61da41698d850eb60dfc1b8875c85d7044c3c341b18a721e6402e835300ba11743b681b105d6078c1a68e6f0f1d0bae02e82eb069a1e3a175c47f00b601640108017060a04c40b941b18eda11fc02e805b00b2008400b88310efa0d34098878f02262f9434686ab02e611740f183a506fe0dc43d741ad869a01760d8875308ba06b42e1805d00b601640bc81e305d606b41a2c4531b1906b60d6880a85d73d0c19a41b180b6016402880c10166053c0ff805b00b206c403541ad88ba06b41a285dd00b6017419d82eb066a0df402c853b0a661f5c3c287d90b8a37f410d8eb904d106b629b84650a76117402c84670baa1f7c3eb84691d161d0430f8599059e14cc0d687d888d3017c02e855b0ac2157c3ec85db0fb5119e64e853b0fc5119629d879488bb1ed422e853b0f7d11763da832308b9117e02f805d09f215e4742445d8a6a1ef222ac5c51cf5114e2e8879888a316fc245444f957e375c492444d8aa2155c1638fe688970f0c74d4449878632b2223c8c519ca395a222cf471271110e0c08d74873f18041cf4441895a115c7ca400389c2000a21fc0bb06de0e6a214c55f0b4502762e285c7162101a604e80688823064c083440b8b82102623d84790061101e4f78a7306fe28e215dc5bb0575101630184d883ab13bc0ea84e687f3121c64f43f789ee15745d143f1818e106a1f7cc7116a90fae635855287d3209c5dd436d9c2e0db21f3cc8519c60cda06dc0831c8d000e22080db000611921b4c1d906d233fa1f2c4bd15510f8e1629010877301cc29e4233937e213424b89d6846308cc11843b798822a9a1d8c5c50bd90ebe21c8e2b08690e761bc88ee87170bbc79b849086d7172465443658bc21314302435980da09a21abc3910b09057e0af852e868711dc095409588ee025219ec181064d0cc60c082b88657060400784df17690ca65f2868b05710c9e1bf869705710c962e18e188647170c665432199d2284a18fc3ff063715e4068401980323faa16bc38305ad0c6645d810d10a906be0c081ae85b7074c09c42d9859a0e6a16bc3a51a363452168c1e512ba2e920d1c1810226068a164c57d01a10b0e0c0846d0d3e2e9a114c951115a044c4c74225844a08a401842bf81c207fa15ec1e51b050aee08384fa835f33e40d742b986fe2e9a15bcc5b18a6165462f42b1882a10e20d1ccb703450a6e089829a812b025409542af83b204e2155c835118207b446842a783363e3a14dc1eb0d590a364ca89fa85170e0c70442898ba217344ec42838236048c0184275882223ca0ebc4590b19065e0eb819684e70c047c342718b9a3b520e6c1cd154d09862a8855708ba391212dc12b025e012c6d042558b6e38ea128c2d10ac61662127c353193909361b186310915091e0c08c8a848307640c940a78b8a))) (q (ReplayFast.packedGroup 6 0x1f2c0c087310e561bb4644835f06fa395c29984bb1522091c22a8dab007e08741e540ab840e0dd448e8ef1147d000e048800f040e06140b7800303222aac5588a4312ca02ac49041c986fe3402055c2211e36185c757855b01562aba0c8c191158224ac0d1cf3312d9064623681a3032206f648a8f3312b50646778819083472914492896907823c6c177872b07fe156c6448cbb06fa113c7eb8d408007081c0b783790006259474388ce80070de4103816f0006291c4b688d90226068c0c0832910e207244da4003840e05bc2128207037a060423686170e56091c30f8cb9191212ec6b68eab1cae156c1be8deb0b3238241b082a912b61e0c0018cc2837b0de446641a383ca068a0b7c37502de2ac452189211b5e26bc1bf8dbe82df11b410a81bd148e24ac6d789b505ea0dfc5db8acf06ee23640c082c3057212ec34d8f9f159213cc0b741bd84de11b43958c89037a09bc23683770e56322417a88a311823c6c1e081a518da156c1ff8fd711ad09be23686170e561bd465c8c8904de06041238d6d09760ffc72b837d06be16bc6bd850484df36bc1bb88ae842b2b045228ef1124906f60c082471e322e9a0c2ca09141e27cc30b86f5037a256410a811311760de448685330442061210ac5ed0d262f944c68349193906f61ba8ef11219069627a867f1bae1c542ad8df2809301240d941859b56282a048c091151102ae34086f518d2141c13584f10aa502460078207030a28140488aab15622acc5218aaf054a185c75289650d020f0c1ba892105a609b414a8d93010e0ffc21b4091840e003c0c28a05153e024456a8ad11e52086c52485ed0d4206944db80ab1d4a08540de896f0906329a0dec5e108da06f20d2c2f506fe0ae46eb8181073a24b2048ca41034a36340488ab8834b2814103800f030a2a7c12882a504de178423681a484df0a9430b87030ab63c6c13789811d4a3c747ae42a58c2e1bd4152426f8bc20bdc797826f1af63a92137c375125109466f689ac846b120c19241859536081c0078a9f140a0614128846d040e09bc11a42a5864a36342418d86846b0cbc2f08601097632341ff8235086909be2bc8aa084a3332c55342158bc211b4177896f037b18041bb84bb048e236a055c7190cb6185c30f855b1e36166449682cf06f202ac46d808706ea06040d3896e834b18044b184bb06ee091c466418588da06142f686a1034a2904636826b1bda3fdc56541a593660c6c2bc83ff191a12ec702418588da13cc4d682f51a790586162821706062eaa007c1610a6e003a0c1cd4b05a23f220b0c16114f105be2eb86fa82c32a6c502800f040e2a7c0b0816f15262a5c20087190dc2332c5488573097612942d48d8c82df05bc2b984bb0e662a8a0b7c20708da0f1c0c1840109ea1ccc3a1816f09761bbc37a855b0c0232e437e85cb1e1e15241ad85b2830739ec563416f8802367a0b0ca05001e081c0b08a970bda1a846658a910ae615ac66a8a6f09760ffc1be826b191a16c41ae4161801e14c454f8207078e1cc43768b491541037618185c0801f05840c2816f14f628045418a3d14ee081c2998a850e32196c30b861f0e061bd453f87c50f862a042ae845504a231ec6d58dff1e0a37ac2cc83c50792246c10d840304d609bc16780dd054a060c043800f00060de40d288c882df0584103816f037a2a2c7a98214837b05bc0c281bd07ed109e2998a90837b06f454443f782de05840c28a931d9611542998ac682df05840c283f7040e2a3c55f8aab080211b4560872b1df2323c64486fd030212ec6ff88d302de2af21fbca0d1412280c50381bd878e10043998f251b3d061653c81bd1511060e0c181850c1d08567528aae837b081c0b081bd140a0fdc1e38ea515a2185c37a821487ef2afc555846d0e563be46478c890dfa060425d816f11a509e604381b682df05bc1368379124906f613c81bd078e0e7e22a8ea5158d06f65558abf15862b0455e846d0aba13dc1fb81bd1cb2125c25d8181156a21b47b688d284f328345048a07141e282c20083c70aba367a10aced9189d05860b083030636058418185bb042a29ec5008207147a2a143958c890aa2155c2ad826b1e36246c1ba837912be35cc4644215842a0584235820704f22a2c54a8a8f152212fc48e8a3f08aa3c7c21383c084f308540b0846b040e2a7c1e384b909c908560b082150af20c6c2dd85b71f2a134c22080c9018e3a143048243073d0856221827904290c0e2db8f950882353213cca9f078e11545504161840e05841ff84b10bb23c1c299827914f62a1453b846d0606246c51e83c19e363c9464642799e0e106c1e0827909822a5425f891d040e154c2ad8f1b147d12fe1ba8379097d130610384c115562ab47a98e7a8983081c54f83c708da138c25cc37506f212e2181c41b07820dd4701830284f33c1c20d802f04d6153c65d8eab08e212ec13c44b182c2134c29e84f90af23a1412185df1c0a0544301416182c212b425884c109be2a1448d8a3d040e143226fc4ad098212b410384df09ca2a5448e8a3f0a1b32fc3868eef0ab61552272c3c709c7138430b84550dea249c703896a89c30d3c64e44df924a15542ad8ac1040e3c6c52244c186ea0de453c84bf9536081c54f8a8908da0f1c25cc45512d6235408986d48963058429e84ad89f215e42ac4443950e) (q (ReplayFast.packedGroup 6 0x274228ec08b0a39148e34c86b102e514862708d9886d313141b4451f9eb213aa1b4c3690c09147608780008a3737c451645198b9e25fa28bc57f083514560cc84c709cd0cfe2f0833f047e0242289c3910aee260a287c48d09d514360a08334801b003452a42a1854207940f5888e82eb05d40bb806d1ca1080e05c80c7040503e635a80f8860f17841c9830689f73ffc57c44f595f6125c44144e58932220a271ce2f08ae13862398fee89bf0b3c2e044dd816a3c4a269c4730b8105ae19b816b067d07de16281f689830e44065447988f211ec20e8fcf096d12fe245841182521042141c4bf091612241e78282897f11d4167828307ae1242255ce4b091500ee01d829888cf061c1ab819883e70d5c0f9400983fa0022232c4011d51104608e8030833306340cc40f38bc6090c1a3830106a603ca180c3011f650d4e11580ac82d30e2466684bd030205a2128c251154d0d2e20c855086932a6c25e8a9c864304946cc431985a630da171c57b0afa032a09ac2e313360b8c09a89f285c70c841bf8ce913710a5614a80d085bf374c14342ab83d6096e0458056839320e400b41bb8ae60b8c66a4003800614dc0c1419b89a204e20c1c183154d063626484e88307000c2e18cbf0e3e3ac42988aa082c304fc20840f78db612aa055c0e90c0205840c140a387861152048c5a50c05000e5208091049e028c4c58a9f0122000c07b87310e42066c4b7818d06e202aa0cdceb108ca2a8207bc731196a03da0cccffd019503de12889b712de3ab416f4091839203dc64e8091158221c446c85c50bda1a4c1a7896d17d20d244da409181ee000c64e81c90376096c0cc85c50e6232d42f686b106920dc40cd884b0122210a0cdc1e51a22066a12dc4e1115206342338371114506ee469886d069e0d244b481bb1361066e4818be91209066627080f7954a000c05180f7131632fc4b186ab06960aac43940f783922332051c36f000729040cc8c9d06a6066464e8349098212fc0cc85d90392000c2998a9f0b8a066c18c84731b32368412d80f901ee20e47ee80a2833722ec0cd88ae898313840cc44bf8392066427080030356327446684bf0b8a0d2418cc3190e621cac65a8c8909820dfc15c8cc30302079443444c190963f1c4a9431992b2263418c8efe897f0d2450488d310da2aac4d881e506791126224849086bf0b3c2454199954e2a7c0e4835f0006233455285c51b1a1cc465f85a70b52172c37686e90a0a281454e83c3104a07ac6628da106fa2a6c0cc824709ba37aa1afc0030356072454f88cd0b8a1cc43908aa70b8a1cac6448eb11b1a16a42d580a5140a2a840c0824706be12ec1be813a86970c940868866835711cc6cc8ec3098a06aa155c1e5069507160928be6833707141bf82ef0e56330c6538c890556066c70442e383c23bec1ca42dd85ba0b8c06544b9816e326a258c51b0a263fca246c0b9018e07fa227c2ef1bed0c1e264860483930dcc0e441c592ce254c0e28842839329045528307153e0ddc701853312c628141778379123e0b4c11081c91bfa26ca183c37713162a7c2278731196a258c50882ef060e0de4055444f86f2258c2c4891e854b08f457040ab815625ba0afc5bb0b7e057a055c2211259000e0018537054a000c1038a970a6202aa00bc0170919036e00b80da8817005c2054409802e102215dc0170575089600b82248507005c1414261802e0982221c0171a6103fe00b80fe8883005c27d40f3802e03ca029c01700a502be00b80ae884f005c6dc404d802e0132004c0170011103600b8f7887ef005c7e843cb802e15d21e4c0171f2d0f0600b8f7a85ff005c17f437b802e3d021b0c0171ab10d7600b86b886b7005c6e242d1802e3282065c017019500c600b8030859f005c637425984b21682001c2a5151e28fc001820705a20d6c167824f10c90b3e54a88cb03ca32fc3558d11059d0d6e54b836f12c21624167c37112390a9652082d1054a000c1038a9f059e0dc412787310dda1c6432d88cd06b6210c41e82211b5614cc437435b83ca043c0d489631dda247a1a8c3511939037606e85568697344416fc37112590a960018207153e0dbc1528aa685a30dcc00141f3802e07ca152c2a512c50b3e1b78002801f13147618f65096d000e0018537001d0aa622e8e54852b329429741bd8ada19c430085b70b6a178425a8db31f91068e2b684c5075611a433885b70bc23f246d98ec280072a24552800f193a068c502800f040e000c46085ed0d263f0c1a7895a8007000c502800f040e0a5450282070bda1a4c0d18375119a3f0c4b141a386f206f4560892b06ee068a0dec379153e0aa41bb81bc8553081c502800f000632741bc8295852a0dfc54e89ad092a0d2c43342959b7e248c66181ed06a620f207ec26d01f909be6ae84b6801f3954001c45d001e14dc001421d83f213ba10ac5b90b7a0be40b7c0e908e23f22055cccb1521003e72a8003001e02ac0b7837b09de07e40e6416f82de0ddc0c8c4e709de103407081b3075e007c651416f802e30042b685a102de13242638d30830b13e47dd416f8ada13ac33886010bc236ea055c00f0006005c60084e703aa13bc26382df039a3f042d040919d5a20f2001c091001e109410380031516280c54a8a8f01562584177816f11960de448e82211bfa109a0b7c2ef0f92) (ReplayFast.packedGroup 6 0x31f446a450b8c1e199c654850a8ccf2af456085f113623d5c522450b8a1636ac1e38a808c1f081c5488a950c1e28fc7ab89aa8caf286458488e316262c140b489c28447060432b42099646157c5934037806e019c3128667044637341048c4d18d63142387c70f0e2328bc5ba8a6916f23da45b5470f8e1e37b44f3470f9bda278473189e28e133ca46568ecb15251c1e52e899d07060e144c746719d9e1212324c5c7172e1924586466d9e5219c230cc5c70c322e621a4c4cf069219b463147019b5637045bd46618aae19842a846d99112363c0f7423393422174119838503dd14b601e85870db10a3614689a1190214b237dc145193209a429a82448b6708042d941e783ce079453145b38b8a16cc5ca46f3818a02d435e46f1859e1562377c5bb17660b3a373ceb711311b9644881eb10c11b8e61f858d16711b7e31c8c5e8d8f0e5c36346dd8b0e00f436dc9a10db308c462f46d58da2237a040cddf00fe0204323800718061d22369ced309c11b4650a89bd15ca070c52646cf851a017429646cd816e0912363c135040e08bc33246c58b8a3432361cf7f0aa101561e48f7f00a91b06016869e8d7f031405a82e88d7b0ba4801463f990a09a218ec63f063a275235dcc271b562dea35cc41909c11ade1f983fc8d673ca46568aeb1b560f1c58a46ad8fee203a353c2810cc51a962b08cd88d3f106418445d3913e17dc2ea85d28d37097c1fe469989fe1954061858e8d2f092c78444138826155a346c24b06691a2e2e285c7161d153e2ae854e8d1336ac44946799e0212d233bc94f1202191412d8af28ceb0f1c59146739db62d62338cabf158e2b3c6878ad28cdf26ac3078a931b5a280a1f4c3e9183d19b653e8a8c8a37251428d89e28c7b18f4567451b96ee2c3c28d8b6e8cd7300422f4669944a073a321c285043118e632186388ccb21c443788750ac221544258ffb10e9198e00285528cc30b1c14046558aa61554042845e8ca3012c1ee464f8fba1f1c3d187750ec21eac3ea431d98ba308418e8c4a8c9b00b400f812c87cb178c695434986922a6c1f28aba8c8738dc321463f8c7e2cda325cce509ef231430240fd910620fc426885709ee157407e4649943209b44994645913e2d9c0f389008c8739d456b42c391ee28bc4f282c316b518fe5968b568c7b2b5c54a89b5141e37c449546399c6a2b4a15fc4ef1f46075415f463780e618da029c3070bc23004289805288b30c1c2f0862d098a0eac1378459083a003c016818e8c5b0e3c1b2462b8bc20eaa229c307030e0d5c22980ca8bff0f442ff440d8cee110420642a785160a9c68c46279e1636322c2c2cb0c0506ce18b8121087a06cc277403d807a18b46c6403d9bda161401e86271b1900f601e821d0c55189e2d588b31e0634b44df4585807a189c09285848c6f0ff429a90048acf37b42b346358a4a3632315cd8d0c5618b60b2852485130a242f4462b9bda189c2b345858b0a1242156c4ef01be10f20b6c4ef09ce037c0b684c5055a10da314cdb30c0d15f622185a089333f841fe42ad99620ff201ec03d1bda274a0bfc3c31dc500f66f6884d1bda179c11986291bda267c24c88b3139a07944e787970b8615f46c68cbf0e32330c1e185a90a4a0a24355865b0dc20df46d0849109ce3c841d48cd51396042425d855b055a275464584a5080606a433f817f007918a66f685e704660ddc313cded12aa15f4311cf490649186656d8463161118565b78b691c362dca309c1731b5503e607c812c8c1f000c54c45ff891210d41df84e68beb179c29e45b38b66223442f8a6086d316e41b443f9876a0fe22f8c003158902762e1809c8bb711d47a645cd8b923bb2031c56500c513d627a8b4a80fb01f430a45b3918620dc0f688f08b4b239c24988e0892f285c24b8856847b08f410c416586ea0592271c4e1083a031c09984e286d316fc1b48ec28b33012c1ef42d98bbe0b621b0c48706c1059629881648b0716fc23b847506f60c5a2acc5830911137e6f68232834b13bc26184e7091a34da0b2c1a509be168c0b245079e522a8a0d2c4df05ee178c1a08243066e0cec0ee81a5028e3fcc07a84f11b22086c2e186170dea141c5a044df834a15646c642d98882137a0d2c5a3034a16640b2c2f70bc60d0412183370676077416c836f17ce34740b2826885b30d4c1a085e304860c0417b8337087e110419d81dd06f60ef41b782d8887f02f421f42d985b214ba2ccc1a50b4614d41b782f70bc60d0412183370676077468e8f830736032416685a502be0c542f385988b4b0d046c88fc504d1168e29a80028b33122c0e641a586de06922cbc4ef00d1165665685288b2713147de82db85b618122c6cd8d0ba23bf424c884c8b0b0f0c2be458387aa0f34208835e834b170c6c685a90b561744144890913a6273c0d289908afb170c3988d8d0dda169c2e88505139d15de6cd8b308aeb0d346ca4521964228745298e1d126d130e6d08da3098614841e6841c8ae700b420e456b876a0f7a2b4caff092e221a2b3c9cd092626fa2b1c5670ac625da2b3c49312e9158e249897a8ab317444ea454f8abe2db22a4c5bb0b7a16d408381df03ba18122a2c49315f915065818493167514b64cb87388a5712347de45299d1a2be2292c5cf0a4912f659584bd1665149e0f58e6c81fb0bd407e45258ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x47424383dc800f006429d8207000e161c1b786da800f081c00c836f072e0dd4003821b062a11fc14680ef00e6095c27540ef86de0dd4103800704360c5423f828d013a0c3c11380ef02ee32fc39e85e506c613c4362870e81df0dbc003831508fe08cc0774007840e03bc00c8377000e146c1ec400781de00641bb80070a3701cc285c07103af07540ff84ee800f0c4410380ef00320dd41bb836f0bca075c0038119024203f428087531e560ff2003c09d1a72055437d84e700a212ec00387410ba5075e188820706ea0ddc1b78129023a12246d080fd0b7611d43a981cf03ae08e420d44eb9ec621746068c5918a6120c1698569164508ce11983e982960e5c1f486d8829723140a581d109d5137609486f081df0dbc1cb820701de1b72164c03d1342336c65f85ed0e761cf43508dcb059103be00c80ef08fe137410380ef08fe00641bb83d9061e1794034857504063cac34d43638d4e1704062836287b30dd41b783d888ff0084247822704561bba077c01901de11fc26ec07300d111fe10380ef062a00641ba836f00d2046409080fd005e14043a986b687ef1c1c4d0849313261cca077c36f072e0ddc0928da101de133c10086e281fb153407e43dd8bca17041ccc5010a990b2601e894f007a2e0c51d8a751c3a27c2103c535003105e67cd82e8826b04a41fb401986de0e5c00c8179026a081c1cc82c906ea0dbc1ee85eb0b6e16e4245831704560b2a1eec31507b9081e1b7813502f20e5c1ba8377073211fc10d8315044e08ac24885eb0b6a081c2c3820d0c7219bc6328483181d081e24886a7016e025c103843d0a1511fe1b7813502f20e5c164837507320dbc09a817900320e5c1bb891f08fe17ac2da85b901fa1d4c0e781d70aa6321413e846d89de326413443d9862e16f417c80fc8597351416583d888a33b8c73d8b4687bb0dd41b7845107ba0f62228c37506ee0dbc09280e50bd616d427781450cc6326431f43eb87d609a211cc553190a04b413441d78a961d1c002c1d7000a08e410c43dd8e6a19421ccc1790a7902a61d980a90a1e108a1afc451062d039607284ee8043008418b43498b06123a18ec583091505a62738d3709dd039e1b780ee80330dbc1ba80e704360c54113822b003230040b4828704a214cc1af81350cda0e5c32485870a3632fc39e8c5f0a9e273c30a8a668593161c36f420f945e09b44a341698032039c187822b06ea0ddc1b7820f059205a46a282cb87ba16d420941698436081c33386170dea32cc6d588d5141626cc5568acd02d22ada164c0e7044e08ac18a829f8dde122a107c5331caa3004115822703970c541af401981ce086c1b78397039605e43678019041e19b4333401986de0ddc1ba80e703960c54113822b053e00641af429f9b2e193c00b41cb86ea039c1158227062a086c1b78397039608bc1328135041e142a132c6ef091d08be1ed8839079213fc34c41cb8456089c18a836f0a66351c27c8e55002e20e41e4855705920a7a073c0e7062e05e42dc85eb0a7905e6299825081fb1d1c35385531f3618fa073c34902f20dbc07e810901ce0e5c1ba837701de072c1e1865104ea03b429086490e6232f4242846d165639ec59441cb869203f40bc80e7086a0ffc103863915462e7c333417981fa039c600836f06ea0ddc0e581190242117c0bc8041087a104c328417981ce0d241ba80fd0396048408c82cb1802117c13486bf1f36053464c817881fb0d24073836f072e0dd41bb8125025204741008d3904ca01d418e822f110a03f44434075808201d430c8439016a02e426e83cf090e04cc1cc431d800e34e415bc20100a1099669c8c01072e117c16580ef0c7a010403a82650872163c26e8415056e0c7231ec20104d201447cd82e909ba30fc4354619808210f223fc0410cc90b2e635866b0caa0b2c33143498a661d6a096cedd0879039e3af83490ebe14cc096837506de0e5c0738135041e18f4551891f0cce18e433f412d8ebe04b41a4c3170b7217aa107c5c50c321a2a096c36f06ee0dd43af853301de0e5c073891f08fe04b41a48121013617ac2db820f0ccb09945f9420f8a0200bc3a981cf083619940bc84b91932083c33146659aca18c40ef84b4825b080469c812d00861b1a23fc11903950d263af80e707b20ddc1b783750a6603bc1cb81cb024215345d986a7018a032425c84d708fe30fc1a48b3081cf0dbc1bb83750ebe14cc0778397024a04a41008d390b66026c48f8665045e01d40738bf28a9b117c2a680830ca91d7e3ad83170b7e122c72a475d829a05c23adce55024a0eda3a9c0c90172198c174820f841e09a239fc73f14291b6e01e83970db51d467cc82688e8f163c35e474189ea15a40f785610e811af616086bd059609a23a0cc7903dd1cfe52689bd125e3874577473b946625245bd8b7f1be227a239ccf7514751c567718b7a8a430e5c32487150a4119be3378a948e2b1c5458b8b1c8cdf19bc48e473784361b12290ccbf0bda1cf4350852115ea17e239ac4ff082703b42094733945629941bf89de8d33073c06486a68b1f02dc05c858e8a9b161c22f854d017a1a62397ccbf195a1cf4388472389fe1b0a160c2c105d1148629089c88c93171432440ef81de28a21c4c69b04a103be07783891ee227da38acb2516362c82036c06d03fa05e2307ca81124e) (q (ReplayFast.packedGroup 6 0x134e2f0849e893b086c2f082f702ee127c04180850caa155c2ad84f10b861b1465f8a57168212743bd4177827e0c041248176845b0d4c1bb82f71b2204642f0822d097f117c24f85c1005e327a116c5c30106021405880bd0caa155c174855b09e212b411688010b9e144437c872a895b0cec255ce3104d1127e22f803111da15442ab8581050105d61a983770bc20bdc1b18e550d5a0ac411383450812046409f81751a250ac6039835305ee364408c845f081600bc11d8269093e05e405c83f307fa0ac41ef44878bc6090c0b284f90b823fcc0928d470b050f3e1e78503006217042438fb889473d640eb44939b22049417b8413082208ec7f9853d0b6e334a236c50b08d900d62c180170b821ad401a442797fe134c6cb86b5084d11a66c88125023a178417b83cf082208ec10543cf879e23b421a43f78bc2134c270820b04763a721f5c37708e610547f78d9887d317841678017084e04fc68983390726064a1eec5cf16790f662f0845f0b823fcc11d82ce85232ffc14841f19ed21584777891080730bdc0f88415062e089c33085bb0b6a3f746c58d6500723eb21b1c36306c9057e29a815e86cb0d9418384c50c560e446b7826e874716ec7db4397882a089c330835305ee0d14204813f1f5a362c01ccbab00710d8e2f082f7060e13143158beb08d209bc205860d044e3eaa18cc49908690bd607f8125010602145d0848a8593170c6f687311b1a1bb42d385cf138a14141e389ba8587117406642bd8bbe15e427c8e051e420af4264852f072a14d465282c509590af66428ff683170ae40c58c6c8547285c2498a1e849b04946d4853c83db179c31a853504a103be03980ee82e70f4429e412788e6049c7f7415188e61b045ff80cd0bbe13e426982f9097d053e1a080cd0ada383207ec3131b31039e0b98341019a0d3407e837701ce0dbc01e86350bbe15e427c8e051e42054429a852f029e09320d7c5251d690616378853c81fb0d042f38173062636a412840e78682039a068c5df0af203f406840ab8ada02aa0b9c341069a179c26f40fda0260612073c34d0b1903560f681e511e90336073837506ee03540d78007069e033407e89e5014e22da07ec0d5035e001c1b780cd01fa0d3c29882a3057a229447b817311f10af60f283a50d563cd45a142a3945e029c45e40d5800e0d341a780cd06de06bc07e8859109e224c420853102e6225a066c37501fa0ddc0d7836f000e0d342988d8f019a21444f588b9057a3ac2066c0cd05460b0c06a88a711f63ac4640871f0a461c92161c5390be10a8e3738894819b216c06688be835f0ddc1518007069e231c534836f13fe29d44d380fd0a6229b42e281af14be0bd42ea85c50bda17dc6f786a1097611ac70542a39b1e37b44d4417389e6171465f85ed0d561a840b986c4831709ac0be818a83cf079c14681ed11e90a565b88ae916d62de47688b5a8523117c269428d90c2079c463424d891212ac39440d785a63c9c1d18c491772315435780d70c3e306c777419f94e231ec48c40fd81fa001c1a7836f051a0dd40cf41d18e163bba0cfc1d116ea2e142e2819e83a326841268b7903a2253a126c19f0b8a1c44517894714d20c643a2419f9342067c1268cbf0e6217b4355873d0dda1a84731894d14e627bc3098a38851b03f4313424d94da2df44f48f55129108ce53684a31499012e0258045087903f629a80fc840f2c7c49a8a1b138e387452840d383ca2292019c0330342034a0e8cf3b14e9073e1e68410833f251c0cf8a6913ca0e145bc419f96ea36fc53440e181520ebc21c80e10a3d053e2dd85b702be14bc22d850e822f13e414a4101826638ba07ec007069e0942078c6e51075020621e8849075d019e60080fe8093377c0828170806f3ee41a44035884e0c5a00cc64d0ca1001e0038539000e14dc128400786de0e5c1ba8377060a00640038081029e01cc103853b006e05ec0bb8d6501fa00f42c3823113422ef46078c2b006a03c403386250c82045c0cf804917e903f61b78377003202040e88073006e05dc6b2817b03ea03bc103800706ea08cc113822b05460f6469a810108723f74273840f09b100de00c808103a23ff429d8073040e053c003836f072e0dd41bb830506220c540258119012e03f401e8587046226845de8c4717ea00dc147829118a23e7462b40fd81fa0e643a981cf02f200141f541d18032020403980ef040e001c1e1836f06ea0ddc29d809d0592093410d8315044e08ac14683d902f605dc6b281d1020219e42ca8cad0ce60b0c32b424d86de0dd41038019010201cc077853b013a0b2400382330622012c08c83f704990b2601e82310591093604e839701fa0e640178753039e0f7c00284150aa6321413e82690d7e326426a8c3f0c4e27745318b6116ca3d5c5b340ef824a05ec0bb81d10499020600c836f072e14ec10386dd01de081c1bb80190102142c29d836f06c6086c18a828d07d10f6602683990d310d8e00c80ef040e0ddc040850b06ea08cc0aa86fb09dd03be10380190a760dbc1cb86dd000e00641ea80ef062a089c14f40ef800e00641ea82070a7603bc1194081803214ec0404233800e00641fd83d8810301a4103800707860dbc1cb89a30a5a0dbc1bb8007003208041cb823307f6020418e42579bbe0c72119c007040e00641ea80ef8622) (ReplayFast.packedGroup 6 0xb24209823b04320b2c63a8e6708690b2e2d08edd0a720b2c21e42d1810a02c41d742c988be104c018416981d2039c1b7800500120bdc6c8837706a6049408c827302d2009c017823b0a020b242a882e30ade0b42164cfd505c505a607480e706de001400482f71b220ddc1a9812502320b2432a827302d10b8e29c84e705c10b467ac84d905a214320b4c56f0a7205a4170c5e71ca90b2664284711f3212ac19a427384e6117c24e85b71fde106420b80310476086413e82a3066a38c40a0844304d10a8e7478fa9096909ce1d18bb282ab1954041845f069600c2074c0050ada09640028ddb01ce00241b782f71b220ddc10b80e9025204741ec40e98bc203a41c9856d0c02376c28981550502352c22b857c842f36442f080e91bb615b4289836f05ee0d4c09281190caa127c6428bab042e00bc006847c848f0ecc244400980120014066803d0ada0ddc29c81cf8b420b9c0eb8c40809b15b42d082e11f3200bc02641cb8bce06f629c81cc81db15b405585a10b6a3e647e44009800a033401e8ddb01ce0024092831c80130014066803d0ada039c2f381bd06de072c004801d005600bc17c85010caa0c5c2a8827d009a14e472a82cb055900260738005007a06f41b780cd1bb615b400483170242046432a803101da14e41648a9e839703340d19000837b001401e816f819a028e2b68258809b3f5420d8607018e0cca006cddb037a105c266844306b2032a004c5b90b7a05ba002c0e703da0bdc0048487009a00340f680e7000a028c01280bb087e1a5a051c0050456089c0e5800880cb02ec21f8bb3028e3eb2002c00d03da039c00483770bce013417b8d9106de047400281f10312073c05d80bf0fa610fc0a384d900ca139c2448cd30aee028c3f241898476062469d853d04d216dc1fd8488839f179c07381ed0012364409a81cf0a7907c62398da106120ecc0b984e2800b07b400480e71b220474094836f009a003417b85e707322ecc249800503a3074411d8ff3043216dc2448669018e362478441d1825204741cc8bb3026a073c11740058bce039c0f6800906de3644094811d009a0e645d98493001a0ddc17b84731b420c2405086d30786001411d865504fa11b42bb845502f71394599404d81ce07b417b85e1001a01340bd81d104963fca0e8c5e10d6a05920bdc04d001a07b4073800906ee0bdc13885e11b220dbc08e83f71a76024411d839302ea02c405f858b0c02075c2684175823a04a401887270269013600681ed01ce00242f082f7009a089c11580c3004a05961258d3a81870bdc1ec82cf023a122a050cbff1b321ae4208404d801a07b407380090bc20bdc2e18d91025204741ec8083010a02ec2aa85570e3616ec2788339091233c41e184e7184a15da006c1ed01ce00241bb82f706a60dbc09283171b32086c113849109160ed42db84770b06030c1e480bb001a10fc26c8337049205ec2738104801b02f424585bb0106155c2c58d990b6e11ac2e18601097611243d48767048e2052004c1ed05ee039c00685e30486059427c8ff302ca090c2f184f904e60bdc19b8ec103ba179c1bb8353009a10fc0b1837b068a14d41de8e550a5e15ec17180a1001213b20b1c2f7066e36441b78d1d0959013627c82430bc615e47428535077a0fb40c38e54801b0034026836f03a101361b78175001a01340f882a30bea01cc0b141f18b86295c5a08b45197e1c3439e81f11679058e07c83c30b86114207cc4ef09ce0ff422d8d36809b07b41bb800d01ce03e40268025010a10fc184824b134901360ba80f9044e086c0f6837706a610240b1837b04ea0c240268e990d360e420b1c21b023204fc6fd8507153d03e60f6800d02ea0d4c1bb85e705ee039c6c8811906ca03e421f8fb70fee01940b184ee86cb08ec1dc81898d7e3e7468e800b043103e62048031061209d41ff8e99076603e42698a9e81f3170c39886ed09a62a8c5548743173e157c0c4400d86de00340f685e102ea0bdc2f380f9003a006c00f85030b8208b423e40f986ee00340f685e102ea0bdc07380f9062e086c2f3849718e613ec42e8f630dee15a2006c36f01ce07b42f0817705ee05d40068365004e00a42818e2486cb00340f6837701ce0bdc13885e102ea0d94113823b1b220cec19b84ad02c6077417480b909de134401143918e122a7a1b2c1ed0bc20bdc073817706a600c41de872704e2145426a417785ee04640bb831684e317841c8823f066d00360f6837706a617840ba82f701ce179c2e183650a52003472a8c710d5a11141388275097a089c281840a897b0d4c1bb82750bc20bdc1f38d91023200c411d84ad043204b42788de684e301cc1a983770bc20bdc78d87310ab61bb4359821b1b2218042658e2d1e563f641fe856b0b8105d61b7817483a3179c0f7849710ba3d8c2b484f51ed215840e8417582ea09c46c642a384e2170c2a082a30a5200346388f3507061cf473184bd0bed143e11f8f9b07730ee413444eb844e102434f837a89bf01cc7fe8f5e89ab179c72a84d380e60ff224ec40b04763ddc10c41758bce05d424e821b09f6320427a449d82ea07b417b80e71b2217842f3806910ba3d8c2b484f5060e173c38d833906fa3c32116c45d00d105d607381ed06a6179c0ba822d044e127408c821b0bc20bdc269802908fa170427886c50ff5))) (q (ReplayFast.packedGroup 6 0xc4c1bb836f04ce094c131825d068203341a6834f000a029c00f80fd009e029c1a0834d06de03341bb8005069e0974131825304ce0c4c00f8061075614f403483d51b2d018602780a700360d041a6836f019a0ddc002834f04ba098c12982670626007c186806108e6164c03440618b82024c184404f814e0974189826706ee0dbc00e85b5000a0d041a7834d019a098c129801b003e01842a98281016e026402785b705c2131407383d500d101862db856d0bf6057425a8099016a063a00fc01f003a03b40ac80610c02180c7ea84710aa901860ac858101ae16ec0308175003a0a042ad801b032a007c7c5813d19e20e5405a8099009e0f542738068827b055c6fc813d091e165a0acc01f0b6a002406b81590aa6064e124860681af007c00e85810afe0a0420d8556814f0dbc1a080cd069a0d3c06b80a7015603f629c80fd0399029e18980a71b320d041a6834f058601a2053c0d706de0d0406680a70c02180c0f0839501920b142a9855509fe106a053c341019a035c1a680a702eb341427b40a7868203342bf85810ab60dbc1bb80d702ce026c189830d04ce094c131825d069a0d3c0028f2b014e055c1ca81750b823e542ab41758a92117a0abca5b02ae05d20b3c19303b2076c30240a7868203342c0855b069e0dbc002831306ee099c1298263069a09ac140802b032a07bc1be839503a6059c48c89471082029c452416794b606b45aa40d786ee026c189836f04ce094c131825d068203341a6834f000a16dc2da80e70a72035c0ae855302ce0b8631484b482cf1314245806882bb16dc2fd84b5096605f46da8fe102b9035e2da80d70aa615441248607118a059a124c471058a0e5401783f082cf16d42a9826b0aa216dc3038fe50012123c017802d013a0a040ca814503723d8c08282d302a617b442c884f0d4231b206bc5b50ab615fc2fe82490aae3f8420d802d029206540ae8a5b02ea035c48988a503022502073c5b706260d3c24580e682bb156c30685fd14b605740abc0d301af206c0b38b5502ae035c168c85906fe213a0aec15d12260c9c485424984d6156c2c085fd050200ac0a4819503df05d40f181b903de2464069c0d3108107be0d68104837323fc2038c02820b041452641ad85a63bbc0a9870d10b23974427417582ea2464489890b114a0cf44a0417582ea2bc40d68a4c82eb04140aec1ad16a9041646389a713fe297c0458104800b0dd4002415382ba301c5d78153182902b6056833282d7128c273410583022f72073c34d039902be27380098bf63f542a84005800a14c41b7800502ea02bc00480e703720ddc29c81ef06ee0bdc62081251b22122c18e85b708ee02ec0828bf1049205ac001843e83df300407f81ef04df06940eb41ef980203fc0f741f99dca190a0f7c2f70bc2095411d81cb049636420e5c129023a0f3a0dcc00502ea02bc00485e7200213bc0dc81ef03f207f41a98539012e02020dcc37708ba06420d2c2e71f4d05ee04b80e31f4d05d60028009039609bc057837705a205ec0d287d3153e05d4113822b059e06e20bac0050012072c13780af06ee0b440bd81a5153e05d42db81b989120f0c2e1839e82f7001400481cb04de15dc0bd84f30e6e001400481cb04de05ec2bb85c302ea16dc0dc848882eb00240e580e71b220474002826f05ee05d469d426f86a60494245847504dd0b4600480af01ce0bdc2f081cb05a209541258175801208ec07382f7000a36440ba85390fa50b4600485e101ce072c05782f7000a0d4c0928d91044e00d4014826f86ca12420f7c5e710ba3d8c27a849718e607bc27d84e70706159413684bb0dfd09562f0820b0d6a3fca0e5c0050a7202bc0e585e704aa09bc0e642558b862a7c5548a9b1546185c37a825508ca29e2137c0af06ee072c002853905c22a7c5548aa30b861cac30b8c770dfa1bd412a85f31d4e12ec1ff84e904dd09565408ea11521073e21f84090545072e00281698a72000a074c5031ce102be1b781cf015e05a4115822701d2002407381cb04ca047412a426580ca0b2212ac169044e08ac14f81ca8483095408382410669073e1b78169044e08ac0e58005039e091c18a8264839f14e400241cb800a02bc0e5400b849609642b881cf0592002c5d941cf827e0c047d78fb0815f073c074800902d20014073836f0456089c1258315015d002e21f800a815f0ddc16882c9027e0c047d883350b6a0d9c0ec8db1015e154a0e7c1690456089c0e78125053d091e1ed883907921c8a0e7c0e9000a073c29c855b0bce170c65f873d155239547b38e10839f002407381690456092c0e786550aa616d418041cf800a05a429c83770436170c1358a9f0d8a13cc3074169848e05a400482f701ce0ddc1b78d9101d200141718129023a14e4032834b0592117c11d8219039e31d42cf8269008210e20b1c2f706ee0cec68f81628697364408e812908be0bdc1bb836f08e61b04208823b043209f41a542478012039c6c882e3023a04a4074816900ca117c17b8005048e00bc11d8ff30b6e12241b2c53907b50d2e1518f09066a077c6b28e2e848f00240738d9105c6047409480e902d2019422f800506de1bbc01882470d850cce2dd82a31f5a359467984b485c705a40e5800482d300240738d9105ee0ddc1b780e9000a0d4c092811904e605a4165c2d108be) (q (ReplayFast.packedGroup 6 0x36ac71940a186ea0c5c2dc85bd05f2071c059809b82f209a2045c09d195501ae161801f0002013464e806106ea14f403985751bf607f40fa8ddf029a00ac17d8d35062e04dc03585b501fa139c2aa84c70b020662035c2610d3501861ba821502de0c5a026cd99003e00040778375009a085400083510a79015e5748a2f11ee27945af8b5b128e022c111404d86ea0c5c113822b009a03b406e85bb09fe0f6c247404d8b6e16d424788390792155c2a885811b85008627188ed09c1000600f8c9d009a01a402b8021000211cc271811d0252138401783c90911016610081ee80af007c64e802101760136010800103a5008600f8c9d000a00041ba804d1fda042401080570a720eda02bc8890402055c06a8b430b8a1cac477893f0dfa015c0458af115da28540818aee80a320bc3b787b30efe1fa43d58818809b008400f809b004202bc00f83750402001452d893f111223bc06a8ae301160d7c0238bec8043008401ac01f193900860108001003e013417b85e104aa08ec01a864d01d100d602682f7003e000401a404d800a0084026810906ea2d0c4448a5b00c21b540f08b00809b0014010800106ea01340de8b54809b296c5808889013a06e438c80f703ca043c32d8ebc804305a401040359b22092c12a40338b8a0912010c3750002007c64e800500420424094831506220264019825504760612019cc9d02123fb44448d3900c2000c2858051028a326402c40218002007c002803305ee36442f08307044e08ac1068035010a0082019c0051112007c00182570a1601aa010c0b103fe00ca000c04d06220084026801f00020da404dcc9d00d1000602682f905ee16e400f837501da00842de80050aa6035c04d8c9d1686098c580800111dd008602682f901420082059c0b50172066a010c04d0622013417c85bd0b7216fc00f837501da0c3c2268553004215fc512404d803e3274059822d009900a61158d3507be00a427540b3809a0dd400280b302123fb408e8129052217640d58201012624fc0ca88ef03b22b8a059c04d08e61b0400f83171abe365a026c01f0186013432685990166327400180690b2e139c18381ff1a8606b2059c0c3009a007c0848005193a02745a1826316021b5438c8ecf078e39f2026c0c30212007c002811d025201341ec8099015f14ec00140998ede1d643d987c1104220640f280b2809b007c64e80c3023a04a400281090132117c1ba80af0ada3f240268550815f0014061810901320dd40308fed020e0474094845f06ea02bc24f85c1005e0fe4181819f09ce15442648d4301b614f40d6c07107f9067e32a85170aad02be08e812908be14f426e802f015d041e100809303b60652061c01f000a0c5c10d8107018636bc0cec09d0e621bb45a18dab09e9030e00f8107062e08ac113824b041600940614107803e0dd418b8107193a011c10d8005037a02f404e8b550e621bb40cf88ef03ca06b2083c01f062e092c12f822b044e086c1ba81d70402099c2ec844702ce191c08388170e9a1d240ce874e820f0c5c115822706ea160c083849e84cf007c119c005168608cc36283c309e620ac1a441d783ae04140558c9d0a79075e37880b103ad098e43b8897095e21f20c7c18f1125029e66180a7080d04f604e813c833f1a2444b40bd833e2182019c0b1017a0ba4019425b9332279448589db182627b2129c9c7163e24d470e8a1a848b32a43804233995a2d0a10cc20505b5071e12281c70b0907be0ca886083c33b3c1e388ef03ca19620edc6d5040223bc0ecc0d504b5072616785590391074e7de84c5091a11e400784b30ae63f3a07bc19f03ca00045a88b07126a2b7450d8f4f0802060404580f68003043c000806101161b420e1c1e511dd06e645288fd11f231ec47b41ad813a029a0cfc919118e293428e8a50832b210443b883b05562242049c2010125007e189801e831f2c4424a8b5e82eb13241ca415d88aa1c5202cc145050a01620abca7314d2067c536415397023b8c5ba414b92963b8c4a3401f803e0d040b480cc829318ec6718602820b16dc24540bf91ee07945ad88f7145e0cf44f2401f86ea0ddc00f404f90b22274420884f10c21aa444d4033817a02fc3b787590f821dfc41788330b16004a00fc36f003e0d04066834d069e00141868033009d02ee6cc8068809f2d5402785c5168500ce133825304c60974019826704c62d540a580bb14b500ce01984c505ca14ac20f403389b614f424584910b7611d423b83f507aa37e40a48195006608640188817105620bc419855d02ad00ce0ca81491bf20a146718145037200cc0828918806737e40ae815300660b440694033971e2e445c98b8d00662e1a0aec2d3127d007e1ba801e82b30cac531409381262462069cdbf01a6330a027ca5b0bda32fc358870d127e013c2ce409f9bd63c6c04f40ed850211c406280c90b0203b209eca6904662942073cdbf01ce029a07ec28108e2182c06280c901db101430440e781aa0b4205dc09d014e039c0f183a10175039e04e8dbf127d02ee0a982d0814f17b466186b11a22244c1bf890a81331dbc3ac87b30f3e1f040e188188127231c526828d04b5018648c89131082242c45281c31281013e80780d51a21007e129834d069e0d04002836f06ee0c4c00f80b10176377c40b876f0f661e7c0ff819c803f) (ReplayFast.packedGroup 6 0x1704056821080c30dd411f82a300af16ec02b4049808e0c54023801f0002002402a800706ea16dc7f784170b6a01340248057066a359407a8e31096a09a467981df09ae14e47cd84de80af14e400640498b6a16dc1f182a2808f007c00080071b22011c002821b00120134030853900ad011e00f8001000e3644125801f00020024023806d1aca001c6c88061013a0014115822705ee012419b84b506fa12ec5ac8f610bed01b60038d910456089c17b833b067208fc0e74047803e00040038d910012018404e800506ea011c11582270b6e16d42e58fb709d601b43468d65027e12d405e8b59097617dc045c383144d01b60e78e29202101865ff831c80ab001c2398bff024a1b0408e837b06950126204843f134900ce5b88b6b0142390a00bca3311f22ed45ae4009803e00040038e03000a2a9c29c80050002007c1ba8009002e2a9c04e80610b0e08c402a813d00e600cc630806d01f2027a019c0610786057200bc00500120dd40288017025200cc11386f1009100ce0198539002e04941db80010012005c019812504dd01be5c18a71070628da019c01f0002001c00b8129024a0474002800906ea014417b853d03121bc2014c16b076d005e00f8001000e36bc004801f0002001c6c880050052005c29c821b093600ca00bc01f0002001c0048d91000a0dd4028822b044e086c00b83c3006700cc030c035052900a6004801f0002001c6c8821b000a00a402bc09d197e185c39e86f501661c42014c005003e000400383751b220024028822b044e0612004c04d0a76013401481090012000400280570436017629c809d197e185c39e86f50e2202bc0304057809a14e400f8001000e00141ba8009013a203c0268029197e1cf402a83530232117c006850f09be19cc1f78b591cf22d2a02ac09d197e1cf4386813d16b22d5427a8f690ac23bbc489404d803e00040038daf009300145534029805214e400f8001000e364400282f70456012455340298012007c000800705ee364411580490436001401440498bba092c19d83371c5207741cd80c9059a195403785548053027465f86170e5e1cf437a8e331b561c42004c0090a72007c000800700520494094811d00ca117c0048049044e1bc2024c125023a007c003837505ee0742014c01f0002001c011cd91044e08ac14f4009803e000400382f700120474092812900ca117c0118ff30b8208ec3774023803e00040038375004600240948125023a019422f85b700520154244403594622de2014ccf70911008e00080090252007c0038125023a019422f800705ee0dd40068ff30bba14f2006c23b047e1a9a004c01f000e0dd46c88227045611fc123822e8003007c64e837502d20014004800100460494006809d14b60fbc5a5809f0aba2d42006c0090002007c002800d05ee09c422c80510a29003600480010046049400282c3011500261ba80350002008c090801f0012003402b80290146085a014c5e105ee04640928121003e001472a804d068a0ac2006c0090002008c08c8121003e00a42b68ddb02de19540aa845f18d609f40068550805300240008023005204640908005024a0b0c026845f00e6012452d809d07de027c2ad84990aa101262cc83b508323fba014c0090002008c09282a8801300040118125000a0464090800905ee178402684be8013012429c805d000201240398023024a048408c809d000a007c52d80290e56185c1f78c890dea020c6d5809f0ab6002410d865518d61d42004c119024a048401782f90a02327c2e080090caa064c2a84083946623e45ae833113d1017602480010046049404e80050212007c01480270436018402e8e3280db19d457840618e32185c36b86f50a1216b427984851631009e29c8119024201cc7fe80610caa16042bf86bd004e0662030c08318d6117c04d402994d228bc47b89e516b600a467e40498002008c09081250232007c29e80ab0ada16d42a8865504923954303818d0c62131c036835d0b4100a6517837f13c9008e000801f000a0dd401480491b22008c1908c9d0436000c29c809d0e56185c37e86f500c202ce057870080c32dc45ba8b6b01423c12011c0030a72000402485e1003e0bdc1388003000a00a41ba853b00a214542ba8203040a008a024c01f193a012429c806080d729a45b88a2f13ca2edc4a3406180020184190806b1ca902861078b7080d7007c000806100922fac1b483171f7a09640fe81f50795012600f800100520184190809d000a0dd429e80730586296c395861719121bd439f82530092086c03583c70e0101ae03589e4809301241ba83170b720be417d81c70de609a40a6813902e2132c25c835a80c305a4014801f06ea00140308c9d0117027452d8b55160206e43958c890dfa1cfc12d806b078e39ec519833116b901ae5b88a2f1c3a251a030c02906ea0004002835100a203fa02bc1a306c500a600f83750052178400082f51b22089c1a982f7000a1c5c0bb849f009b1fc441587e9095e2082014c01f193a00a2016c203043100a6035804d003e00040308e5500e6012402b808b045615d401484eb040600b41f9838881170dd418b85bf0b7216f417c82fb038e11343798269082e053409c8f9b06b605c202bc001000a0134035801f00c239540398375027a015c050821b013a185c37a808b015f)))) (q (q (ReplayFast.packedGroup 6 0x61b783770046002c00b800d001240041ba80010a72006409080208047002c00b8001001a00240668375068236441158021834a05ec29c80808017002c18a800b002e00040068009019a0dd417b83410042046409082730595008600b800d00160dd400090010a72006600c82ac8017005c000800d001203341a083751b22089c11585390016073200bc017062a00040338009019a005c01083410496000411385db0a060bdc0828ff2802f008400480cd06ea0034000853905ee0d046c8811d0252005c2da8023004e00a411f802d04ea2ffc208402d9a4a3df42c883af018e348a014c26905ce3b741d783c90879009e11d81f88047049409480e500e9008600480cd001a14e41a08021024a01540144021801203341a08022801b0084004800d06ea00145ac8f610462027401981568043008408e800d03e200240108125000a00341188587000214f42ff8201099e19cc5cd8c430c8a3d8473b4021801a00240668341000a364410d8027013a1cc439586ed18ee1aec388400d800200240668375068200140108109005a0274017811902420e645d9800d08260dec164853d00e609a43a98c95025a0f0c7078731197a19c4580402f813a2d545ac84f50ac224fc78d8a5a805b0004066834106ea049408e812900ca0e6413282270925008600480cd06820dd40008d91044e009c0108039082a19842dd85b51f6e0e5a010c027000a002406683411b2208ac113821b05ee067401685bb0b6a15340108160805b03341a08d9100020bdc1ba8bb3001a104c1bd813f0481009e00480cd068200040b980368043050c6b18fb4802f0bdc0008125023a34ec11d81ca801305a41ba8017004200242f08001000a009c13a802d0232049404e86170dea2d0c29e880f06f600140928119000209d41a982f7006208ec256812d07860ac45a48714805b005c0108353004e0d8c00082750bc2002401686ad1b22089c17b83530002102c1bd83970d6900b66c882270bc20bdc00083eb084d009e00b8005004e049404e86170dea00bc10d802c805f001400b8027024a00842f08119013a1cc465e810906a6002417b8a27005e2d0c5a588ef16022cbc19586ad07de250c25f8046805f0014092810905ee09c401783c30ce21fc428a402f83660002013c005001200846c8821b004e027430b86f5005b2d0c6d58b4a804f00246c88227002e0bdc1a98001000a00dc17a83e9078620bc3bf882b0f662084419855d00b50086013821b0002008413a8017000a00b408c812506f62fac017402d804e086c0008021000a00b4024802f813a185c37a804d013a185c37a802f0bda1a8401a80571b562df202bcdab11f227a44a48b6106fe0b4c293403593ca062c035402f946636ac517402d804e08ac1138021002e2fac2048ec31b6a37ec0014027802e0004004802f0042001422e809d0c2e17b430f86b10d4223bc52d8a2716aa009c0f5893f13ae0dfc1d3402796c2250c4ee8f1503162d8a010c0050092027452d86170bda008437a86a1043600d2010c02d02120014024809d0bda00843508a2711de2c040138159165d009e5808b2f0656060415c89dc804300b4024809d002e0024001810900020014013816d07860082016c0050092027430b85ed0dea1a84016821b006a01367a88a68806b020c0268dab11ed00b601a801700120c5c2dc82f905f600b429e80730de61d7201ac0050092005c0048035043623bc04e86170bda1bd43508a5b009b020c6d58a2f13ca0cc45ad403580020c5c17c82fb0a7a00d47fe83af07a60f22024c017049a0002017c12506bd008639885ed197a1a843388206802f0014010821b033a0084004801705ee17840008173006e04740b240218012005c17b8001000a3644010822d0c9a178464f85c109e22d0c04e8ca90a0a0f0c21e80df0b2d0086002801700123644084800108d22ffc04c4017800a007c0108009000200bc10d8227002e09d45ff84111b31005e0028b430b8a1b1411984f3021229b41508016805f00040178da30a79011e63d8b62805f00241af8129000200145a185c516aa24fc29e83d114b6000478d855b086a10f40208edd008e025c134802f042602e411c842280430014010801e808f010476e804504d21b3404b403580020c5c2dc82f9087a071c020826901c60b046ad86028043000429e8da907a20ab2004c37500120d341a08001000a01a400f8e0d0ada117415f401f813a2d5452d8011814e034c0e182d0801300041a680090a720c4c6cc83b7029e0642004c0010a7a0c4c6d44007927e039c52d400186ee0dbc026853b000a0024024801f0002001c17b804700220084026853916b23d8404e813d046200ce0458cd880230014000804702120134008821b00ba011c00485b71fde012401a83b31b41004600480470b6e3fbc02483ff00020dd40028011013a1c6439580330d961bf45ac8b4b1d4e2c7c47e8aef0862252a01acfef083a3c440638133096900460008047001216dc7f78fe107fe172c002837500923fb4084804d0642130c271820100b200bc1e6867701260a1c06a803500ae16cc61d8c2d186230f45f78cd9051e00445a580631295015e1518ccf018a040201ac03500de0e0c39c8b9e8093011c18a8047003e000400382f706ea002402a8049009a058c11f80610672015c07a82f71fde) (q (ReplayFast.packedGroup 6 0x2462f381cd1b1a173c29a84f4811725d42c489308107346450f40818a76016203ac00106a90196032849080df175c2b08385169d01b6720822105a60a642e4868f0616068479c406b82263a7a02dc05b12ad01a669c8f23091d008e6d1802280cf01846df40498ac60122032c12f025603ec244404f8706013a031ca2716023a1c4c2406186fa181430184bb0ab633241d0859a80bf01542f6405d8b9218842d78ca680b722dc08989c680b3016c54f80591542000c5548f1700ba2814520806100be2a92030c3830b921a9202fc7cd0fa20164550800315523c5c02e8a051482017c29b8aa680bf0e0c16b871d0b1231e4648861d01b2070415a85610d0901760018aa900be2a9c775805c80bf14dc0018aa9148201645508aa50ac20bac02ec371123d016e000896280b314cc55380031552345438f80011bb2258a02bc187060e0d5c06540558d621a4c35082a680a31694477404f8b92157c2148cbf0e561cf464485f909420a2a026c5c91cb5012e2e48f8880170c1c316800a8047139c01181d509b202e420783ae806f012c01b4049931239344bc4047886a10f41ff8087191a36040d4403981721ada01bccd3068636a201ac00107a2334c6d4843d0c6e0252019c3d11b5206d421e40318a8a2cd2016c32f0aa609fc0184013800e402a004c0011bda004c2c4802d001200cc1b88ebb0b1200844834033807a228413d832311690026004802d002600d401e8021064a044c11489c1030236346ba8033138900260168009007a105418d81ae806b0c9400c810909060f0c24888b0806709ac7fb402d9e6a1c7c144402387a2139c244849109de0efc06f8436801f002456f80010012008c0078a5712fa388c6c78b3111d22d140f58cc70bc20ea41be8dd91b1a1ba438683dd19aa017c5a04023805a003c6c780090b862d1459f872b1b1a1bf42d38022805b002400788e91b1e2d143fd897d064a00b40868ffd1101003e004800e805f145405b802d860e178400386011306131c2604029878e1212004c0010011009e2f08579048614d408b40098012009c0108970804f00040048019004e25c4192811315b1009e455823511b900260008008804716a42f085c308b202942008eb3191d0026011801f00420022012cf45003100262f380090305008e00f8019064a0f0c084849100320f1c6c78b028043188c00c40098a6a002200fce610bce170c0c1872d0bd2006e29a8518801b09ec00640198b863ad42d38c24802f00044c340139e063632008c47502b5003e74b8d8c8017178417e838f13060cfc048813f058e0db2004cd8d0b9e25fc4758ebb15f5001e2c0857f019500160c088ea80030dbc0008533000200240088007000a033417b85e304863b0419b81dd087e0e6c06482cd0016057c079400b85ee3b042f1833703ba051c622847b0cf1001600580050022001c00b800108e62ffc07940058012002c17b800104863b042ef833703ba0014060871b09e2364410d86c51685002e00c837706ea001c6cc800708e600042ef800b05be2ffc08e8129024e003c1e082750a6a3b4a005c00702a20002003c0090002001c00580cd05ee178c1218ec107ca050421f839b01e60324166815e8017000400980110015004e003801306a60ddc17b83750012000400281251b22089c1f48d4718020142009c0130033004400bc00b0001004e004800701de0942003c0110012000400380cd05ee178c1218ec1066e34ec21f80f5063a01a2003c0050022002400085df0026001c17b82431d82082c7f980f5031e13c439b8d9080270004004800705ee090c1058025023a0c72003c011000206ec1bb8005000e0046004800100220bdc2f18243066e004c00c801706a60c0400d8163087e089c204840c80372fac22940198026000400885e305ee002412183371d82077400b8353060200640b1843f07360dec22082cd077a14ba00cc001003614c400c401b80020044121800905ee3b042f18337002e061c13880050f82006a00cc01100120dd400085e305ee090c76083370026005c180801907ce061c1388377032e001400d80b10ede1dfc3d9882f103220cc6ad818104da0b4c614401b9ffa354200cc4f90af20cb474283bb08f9005e00980010022178c17b800904860cdc76081dd000a3fcc38d8d9104362d0c278809d1a19004e004801105ee00041218ec10bc60cdc0ee83771aca004c1908e2f0e363f8a009c0110012001400980ff024a2084248844b1b21004e002801106ee00042f182f70012090c19b8ec103ba0dd47f98d3b0e3616ec27e84f903ee009400d8d91091e072410d83c3015203842f18243066e3b0413881870a62354421c80e31d8e12c40098cad14d1004e656814b02a623dc5b880131125004600085a30199003e00084410bbe0b642e08227054900362bc8ff903623c8413b817480130ddc18680010a620022005c5351ca90026002834100120d34003cb4306ea2d542e2800680130004298825d0682033422e800506820dd41a6801f0682033400085df02ce00241ba80d102920d343258005101e002c2488489026a16ec11e400b80020f5c005811d06c1002e24582bb047a0b3a004c00500020d041a680cd06ea061c2ef82bd0012131400782af027500260278a5b16aa02fc2e28010800300247018000801300041a78c9d0199) (ReplayFast.packedGroup 6 0x25205fc1130045007e00f848a817b14d4002401d896e007205dc415003902e67328f1a816f000404a40b5815e088401540b395ee293c662802081630884057401183d60042001c003161502be0018b428027000c0094031800600c202dc00300b5006e001801a815b000c44440638006018a055c003041102a6001839c814f000c21540a580061fa2051c0030ed5028600187f0813f000c580409d80062d5204dc00313ad02660018a26812f000c59c409580062612049c00313fd02460018adc8117000c4de4085800625ca041c00315c501fe0018a4c80f7000c573407980061f9a03bc00311bd01d600188a480e7000c4bc407180062d42034c00312690196001894280af000c48c4053800628ea022c00316b101060018b26807b000c50a40398006286a01bc0030f5900d600188c68067000c45e402d80062402015c003127d008e00188ee8043000c472401f88e60072008c5cd1de5003e0308e088017016429d8a5b0007170c00181ec8013117400e40078a760044003800b0012003c2bb400b800200cc0078889000e00441e88069001601d415b400f9b5204240928033001e368c00e8011003e26144778a270302275c1948a5a803f0024029400780420f4424485bb0066001c01a8022801f0dcc00f800f06e2008a007cda3003e133c00e801107a200ac339800f1b521224235843507fe1294370812513161c62007c075001e080461c402b802207b200fc3710022007c01e83d1087a0f4424484770b7636a47dc8045008200b42bc8318800f17fc5d98006803f14d41b88b4b00020044032898480230f447dc802100e60d1c08f8da90246046c14184890022007c21e82ff047616ec774829d044a09a2010c3d1092200040198036803f0f44038853500710076040801f165d004e2ad85610041001e1418501005600740c68ffd0026001c02b80ca80df120c6f04049809201dc037404980ee1764024845d1f1a177c5a585e10b96275c0988b4280ef17642e585e90e420004732873080df17640008984809317640378077127e00042f089d71cca01245278af706e2289c1bf8cc5073901262ec806f1686177c5a584550bb201bc5a18001009217844eb82ed0bbe2d2c2e584811bdd01de2ec806f1686000402485e113ae0bb42ef9007169501be2f0856680cb275c49f86911685015e13e865480a73a5c4be8ddd1d2900ee01d804c800b00145a585c900a637d44e840038e5a000a029cbf70007014c001802700ae0f742f4405780ae17a400180530002173c013897e80af000c02b802700a5015e2f485cf0b56169c653810906d614141e1848309222bea029c0531a2a17a42e785351699014e68a8aa88033006432f401580320052021c0190c2100c65a18b55127e01b411088ef180a0dcc51340258a720162010cff91695007e0528d8c803723fc47e855f1201006600c801b0e3e00942f485cf0ffe007c013801900361c7c010402580361c7c00c8e890f35008668a8812803f000c00c401b8c3600663dc80190042203429d87728033203401280190036007c0188e030e9500c640680250032006c00f80310ea9007e03b807b1afa1a0c3898717049e14cc3ff8eef0ac21e8401888228037006c00f803180ee01ec343401b803614dc3ce401b8a6e1c5c3ab4019804a0064406807700f60794086801b052e007a012c00100322034012853700621e340f2801a804b000400c880d0f02010c42281e500360092021c001049e14cc29b87930ffe01bc3c640318e2e2112010c07900f60dd40108d750f11006600c876480430dc43d340198042006200dc07700f6006a010c379000200843c440258a6e1e32010c77900420dcc3d3402180f201dc03d8e491cd61a741108681003e35f43dd401f8a6e207200dcd7d0cfa344200cc0010f2200641b987b0803301e403d8d748013006c004801906f2245a00dc00906e6002400c801b06f2243a00dc0090032006c1bc8908803700f429f80190b86174479a85ed1d6e1a5411b40198b12000400f4017810625ea007c1e701e1002e248804300c90016000897e800700f400280170006363c5a98b451dc63ca41e1821b092207140848325130d0016001801b007a001410e8053001d0016001801b000a01fc042821d100a003c21d817f0ff5001600d803d09ce12ec22e80030b86363438c85a90b9e029437084a708ce002c511821d0009005e000801b000600f400b801900421fec6c6846707b90086010878b1b1a119c28c4021860e36347948ee3064a173c10d848301161fac57d8347030e015c12182dd06b1006659f8afd130208d400c4017802e363c4c38b45160608d4771401b803614a400d80310002179c0248e551dc6363419285cf0906402200dc03d004a008408480011b1a0c9400d402580420424000832512c5008602c8da900420dcc0074021804201646d4800e8043000c1a38379092236640108025167d00860018d7f0b6e16fc1f383c31dc62a7c49d8a2116520f44136842118162b7a001c02100063b5a010c0030aee000c54f80910bfe000c0078d8d1d2e0f743fd81f2802f363c5a94003800600040108980800700f40488093002e00047718d8d0786124408483250a321e2c02b800309de17fc0fd800e802f02446c78ee3078612440848325002d024e048800118ce188c77140218042))) (q (q (ReplayFast.packedGroup 5 0x1a4c5f2806301360e3c1b8802f1e3600aa00ac00b004a003400e801f016e171c03885ed0d421a4c65f873d003600842af801480433f0c02940158b8e17b434981130616185c381865d00420e0c1c380371a5a01ac0858ef500ba16bc01f8543075a01f400a86530cf636dc2d581a7127a39da013c2d503d20ea2010c5c719b216ac696401b80e200b4019801b07060a2c02784290bf205f41ff80c4803f0034011800106e202bc04a806d005500760388041004a02ac00e8371149e01a400080b8803b00e40008a4f001a0084732805f00e50036012800c802f06fc30b8681009a0a4c14c81150566033c046838d0d4618ba007c00f0045004604b80990046027c022829b0015003e08980108013345c060830a8007000c00b400580020254002800f0716031a002c009018e020c1778ca7021217241f086c90196118c00783c30e0a0ffc00f842d00e202bc22a831b0009003e041809f00023994004800f0196118c30b86c9004e00740384027885a0f1c057401d819202ba007c00b0002002426d8e650e321bac30b861f0092032c007801d004202cc41281eb01d500760078009016e031c0008e6509b61cc465a8fc300a1003e00480cb08c602dc00080c71cca1cac64486170c3e012400784bb1f96078c00e802700dd0076065800908c6000473280090c2e187c02480cb06f2019c034400f8012032c23180c7016e0bbc0008e650bda1ac430b861f0d9201246538109001e05f400e83ff085e021c0db81e300c20e92007c0c70002399400480b70e56322430b861f0092003c065402782fa003a006c00106f200c2004c025013a009c0068071018e000402580af1316016c00484010e562e7c65c855b0aba001470284bb09520604054405b80fe0de40008085014a00240638077076237840c0810d0d42042404880ad0572122c28a808b0b7e0d1c138404b800225ec1f0861f0e0601ec0068071015e3b8c7e980bd00b1009e0068071018e00040258027015d012e01580b7001201c4063826d0b920f846ec8d75009617b434087030d560df4349802f1906151c03c807f08060e046be8d11043e11ba017c55b0aba030c301402792f6113c032400d812e03340178027001900be0008095000a03341bc8009018e000417780a9030202bc0058de108aa369c6968109021a0f0c64480ad0572124402d80a1005d033600080250061031e063802306e60262063c025013a031c01580b7001601b405740cb804a0272064c3c7095e1c1418f8004818f0dc404c40bb817610d2048c091022601da062c4bb0039030e2ef8004818300cc089803880df3784037810904f210ca018c00b0062) (ReplayFast.packedGroup 3 0xa641c3803b0026022400c84611bc9004605b80b5015202dc1b8809f0022044c2e487190dae17b43498d2d1f8616c401e8029015d004605b85c9000617b4349809f02261c6436b865d002a34b472780110b620f0c02380ba80230dc400680108007003400180b7000a10942f7809f0b9217b4358801b00ea0b4c6df8d11016217242f686931a2e367400b401b8152000e00a8005084a02dc04f800d0b920c14089806b1dce37841e18ecd0e62013469686ab196a00fc2d882f305e2009c057806d078a00ac1b88037008618cc0478e810176011c00140158002025404f800d017e0034011801500023994038800b0bda)) (q (ReplayFast.packedGroup 2 0x1c02c4003804a0274001800900ae02dc0068035149e3b140574009816e0c140068003014e37841b880928007003405b85c90022000c1b885ed0d260022001c0110006027c05b800d001e397c016400f801a004405b809f0b9200542f68e5f009a1ac434180a300ea04446888c69001e0b4c6df81bf04d6) (ReplayFast.packedGroup 1 0x10203341b8800b000202540548099015e171400185ed00aa0112001c003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23161 : (runProg 6 (evenMask 217) (s23161,get4 s23161 0) p23161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 23] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h43 h44 h46 h54 h61 h64 h84 h94 h96 h104 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s23161 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4604 u43 43) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z807 u96 96),(R Z5521 u36 36),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1879,Z7056,Z1879,Z1879⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4870 u43 43) u107 107) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R Z5658 u36 36),Z1070,Z1070⟩,(R u44 Z2138 44),Z3531⟩,⟨⟨(R u65 Z428 65),Z5056,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5759 u43 43) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2551 121),Z3805⟩,⟨⟨Z609,(R (R Z5386 u43 43) u107 107),Z609,Z609⟩,⟨Z1555,Z5869,Z1555,Z1555⟩,Z2866,Z4255⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4688 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R (R (R Z5553 u43 43) u107 107) u114 114),Z882,Z882⟩,⟨Z1922,(R Z7254 u28 28),Z1922,Z1922⟩,Z3341⟩,⟨⟨(R u7 Z306 7),Z4922,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R (R (R Z5675 u36 36) u43 43) u107 107),Z1114,Z1114⟩,Z2310,Z3596⟩,⟨⟨Z480,(R Z5250 u36 36),Z480,Z480⟩,⟨(R Z1363 u28 28),Z5785,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2651,Z3860⟩,⟨⟨Z663,(R Z5436 u96 96),Z663,Z663⟩,⟨Z1614,Z6719,Z1614,Z1614⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),Z4367⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R (R (R (R Z5589 u36 36) u43 43) u96 96) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1981 7),Z7458,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3413⟩,⟨⟨(R u71 Z327 71),(R (R Z4979 u36 36) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R Z5695 u36 36) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2427 u43 43),Z3661⟩,⟨⟨Z525,Z5290,Z525,Z525⟩,⟨(R u84 Z1422 84),(R (R (R Z5804 u43 43) u107 107) u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2735,Z3884⟩,⟨⟨(R u7 Z714 7),Z5465,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z6885,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4836 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1013 84),(R (R Z5632 u96 96) u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2033,(R Z7747 u28 28),Z2033,Z2033⟩,Z3470⟩,⟨⟨(R u71 Z362 71),(R (R Z5012 u43 43) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1215 84),(R (R Z5722 u43 43) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2463,Z3739⟩,⟨⟨(R u44 Z564 44),(R Z5353 u36 36),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5845,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2830,(R Z4076 u36 36)⟩,⟨⟨(R u71 Z751 71),(R Z5494 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1764 u114 114),Z6905,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u121 Z3057 121),(R Z4506 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4612 u43 43) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R Z5526 u36 36) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,(R Z7072 u28 28),Z1895,Z1895⟩,(R Z3263 u125 125)⟩,⟨⟨Z263,(R (R Z4874 u43 43) u107 107),Z263,Z263⟩,⟨Z1075,(R (R (R Z5663 u36 36) u43 43) u107 107),Z1075,Z1075⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3550⟩,⟨⟨Z440,(R (R Z5213 u43 43) u107 107),Z440,Z440⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5768 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R Z2585 u54 54),Z3825⟩,⟨⟨Z625,Z5401,Z625,Z625⟩,⟨Z1566,Z6029,Z1566,Z1566⟩,Z2873,(R (R Z4279 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4702,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R (R Z5558 u43 43) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1931,Z7332,Z1931,Z1931⟩,Z3355⟩,⟨⟨(R u7 Z314 7),(R Z4940 u36 36),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5679 u36 36) u43 43) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2319 u46 46) u61 61),Z3614⟩,⟨⟨Z486,(R Z5254 u36 36),Z486,Z486⟩,⟨Z1375,(R (R (R Z5790 u43 43) u107 107) u114 114),Z1375,Z1375⟩,Z2657,Z3868⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5442 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6738 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2940 57),(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4800 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R (R Z5596 u36 36) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),Z7579,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3428⟩,⟨⟨(R u71 Z332 71),(R Z4991 u36 36),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5699 u36 36),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2437,Z3675⟩,⟨⟨(R Z543 u107 107),Z5305,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1429 84),(R (R Z5808 u43 43) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2744 u54 54) u61 61),Z3976⟩,⟨⟨(R u7 Z722 7),Z5472,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,Z6889,Z1732,Z1732⟩,(R u62 (R u57 Z2972 57) 62),(R Z4473 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4841 u36 36),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1017 84),(R (R Z5641 u96 96) u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z2055 u36 36),Z3498⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5023 u43 43) u107 107) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u96 96),(R Z5741 u114 114),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3759⟩,⟨⟨Z578,(R (R Z5357 u36 36) u114 114),Z578,Z578⟩,⟨Z1485,(R Z5853 u114 114),Z1485,Z1485⟩,Z2851,Z4110⟩,⟨⟨Z772,Z5501,Z772,Z772⟩,⟨(R (R Z1790 u36 36) u43 43),Z6923,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4618 u43 43) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5530 u36 36),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z7158 u104 104),Z1902,Z1902⟩,Z3321⟩,⟨⟨Z288,Z4887,Z288,Z288⟩,⟨Z1088,(R Z5667 u36 36),Z1088,Z1088⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3568⟩,⟨⟨Z456,(R Z5229 u114 114),Z456,Z456⟩,⟨(R u94 Z1320 94),(R Z5777 u114 114),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R Z2635 u52 52),Z3830⟩,⟨⟨Z647,(R (R Z5422 u43 43) u107 107),Z647,Z647⟩,⟨Z1597,Z6189,Z1597,Z1597⟩,Z2877,Z4307⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R Z5576 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7425,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3373⟩,⟨⟨(R u71 Z318 71),Z4956,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5684 u36 36),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2336,Z3619⟩,⟨⟨Z491,(R (R Z5268 u43 43) u107 107),Z491,Z491⟩,⟨Z1386,(R (R (R Z5796 u43 43) u107 107) u114 114),Z1386,Z1386⟩,(R u116 (R u84 Z2699 84) 116),Z3876⟩,⟨⟨(R u94 Z690 94),(R (R Z5448 u36 36) u114 114),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u65 Z1689 65),(R Z6783 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2947 57),Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4812,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5615 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1996 7),Z7659,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3445⟩,⟨⟨(R u7 Z337 7),(R Z4995 u36 36),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1191,(R Z5703 u36 36),Z1191,Z1191⟩,(R Z2449 u107 107),Z3691⟩,⟨⟨Z547,Z5313,Z547,Z547⟩,⟨Z1436,(R (R Z5812 u43 43) u107 107),Z1436,Z1436⟩,(R (R Z2766 u118 118) u125 125),(R Z4002 u36 36)⟩,⟨⟨(R u71 Z736 71),(R (R Z5476 u43 43) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1749,Z6893,Z1749,Z1749⟩,(R u57 Z3022 57),(R (R (R Z4479 u36 36) u43 43) u107 107)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4846 u36 36),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1044,(R Z5648 u96 96),Z1044,Z1044⟩,(R u57 Z2102 57),Z3505⟩,⟨⟨(R u1 Z392 1),(R Z5036 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),Z5750,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2507,Z3776⟩,⟨⟨Z593,(R (R Z5364 u43 43) u107 107),Z593,Z593⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5858 u114 114),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2855,(R Z4206 u36 36)⟩,⟨⟨Z783,Z5508,Z783,Z783⟩,⟨(R Z1816 u107 107),Z6976,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3231,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z5545 u114 114),Z859,Z859⟩,⟨Z1914,Z7203,Z1914,Z1914⟩,Z3326⟩,⟨⟨Z297,Z4897,Z297,Z297⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5671 u36 36),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u44 Z2261 44),Z3591⟩,⟨⟨Z469,(R Z5245 u96 96),Z469,Z469⟩,⟨Z1341,Z5781,Z1341,Z1341⟩,(R u116 Z2645 116),Z3839⟩,⟨⟨Z652,Z5429,Z652,Z652⟩,⟨(R Z1602 u96 96),(R Z6581 u104 104),(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4334 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4746,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z944 84),Z5584,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z7450 u28 28),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3385⟩,⟨⟨(R u71 Z322 71),Z4965,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5690 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2346 u110 110) u125 125),Z3645⟩,⟨⟨(R Z515 u43 43),(R (R Z5278 u43 43) u107 107),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1390,(R (R Z5800 u43 43) u107 107),Z1390,Z1390⟩,(R u116 (R u84 Z2711 84) 116),Z3880⟩,⟨⟨Z705,(R Z5453 u36 36),Z705,Z705⟩,⟨(R u65 Z1698 65),Z6830,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2957 121),(R (R (R Z4435 u43 43) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5622 u43 43) u96 96) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2019 71),(R Z7733 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3454⟩,⟨⟨(R u7 Z342 7),(R Z4999 u36 36),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),(R (R Z5708 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2453 u107 107),Z3732⟩,⟨⟨(R u44 Z553 44),(R Z5328 u36 36),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1461,(R (R Z5816 u43 43) u107 107),Z1461,Z1461⟩,(R Z2771 u125 125),Z4044⟩,⟨⟨(R u71 Z745 71),(R (R Z5480 u43 43) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1759 u114 114),Z6898,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u121 Z3045 121),(R Z4494 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4859 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R (R (R Z5654 u36 36) u43 43) u107 107),Z1056,Z1056⟩,(R u121 Z2126 121),Z3521⟩,⟨⟨(R u65 Z421 65),Z5049,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5755 u43 43) u107 107) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2544 121),Z3784⟩,⟨⟨(R Z597 u108 108),Z5380,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5862 u114 114),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2862,(R (R Z4219 u43 43) u107 107)⟩,⟨⟨Z797,(R Z5514 u96 96),Z797,Z797⟩,⟨(R u116 Z1854 116),Z7038,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z3235 u61 61) u64 64),(R (R (R Z4598 u43 43) u107 107) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4606 u43 43) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z808 u96 96),(R Z5522 u36 36),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1885,Z7059,Z1885,Z1885⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4871 u43 43) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,(R Z5659 u36 36),Z1072,Z1072⟩,(R u44 Z2151 44),Z3534⟩,⟨⟨(R u65 Z430 65),(R Z5196 u36 36),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1282,(R (R Z5760 u43 43) u107 107),Z1282,Z1282⟩,(R Z2556 u114 114),Z3806⟩,⟨⟨Z615,(R (R Z5387 u43 43) u107 107),Z615,Z615⟩,⟨Z1557,Z5871,Z1557,Z1557⟩,Z2868,(R Z4265 u36 36)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4691 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),(R (R Z5554 u43 43) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1923,Z7294,Z1923,Z1923⟩,Z3351⟩,⟨⟨(R u7 Z308 7),(R Z4925 u36 36),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u94 Z1119 94),(R (R (R Z5676 u36 36) u43 43) u107 107),(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2313,Z3606⟩,⟨⟨Z481,(R Z5251 u36 36),Z481,Z481⟩,⟨Z1370,Z5786,Z1370,Z1370⟩,Z2652,Z3861⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5437 u96 96) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6720,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2933 57),(R Z4376 u36 36)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4787 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R (R Z5590 u36 36) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1984 7),Z7487,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3422⟩,⟨⟨(R u71 Z329 71),(R (R Z4985 u96 96) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R Z5696 u36 36) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2429,Z3663⟩,⟨⟨Z531,Z5296,Z531,Z531⟩,⟨Z1423,(R (R (R Z5805 u43 43) u107 107) u114 114),Z1423,Z1423⟩,(R (R Z2740 u54 54) u61 61),Z3885⟩,⟨⟨(R u7 Z716 7),(R Z5467 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z6886,Z1712,Z1712⟩,(R u62 (R u57 Z2966 57) 62),(R Z4469 u36 36)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4837 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5636 u96 96),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2044,Z7773,Z2044,Z2044⟩,Z3471⟩,⟨⟨(R u71 Z363 71),(R Z5015 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R (R Z5723 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u44 Z2472 44),Z3754⟩,⟨⟨Z573,(R (R (R Z5354 u36 36) u43 43) u107 107),Z573,Z573⟩,⟨(R (R Z1472 u30 30) u61 61),Z5848,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2832,(R (R Z4086 u43 43) u107 107)⟩,⟨⟨Z758,(R Z5496 u114 114),Z758,Z758⟩,⟨Z1765,Z6906,Z1765,Z1765⟩,(R u121 Z3059 121),(R Z4510 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4614 u43 43) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5527 u36 36),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z7073,Z1897,Z1897⟩,Z3317⟩,⟨⟨Z267,(R (R Z4875 u43 43) u107 107),Z267,Z267⟩,⟨Z1077,(R Z5664 u36 36),Z1077,Z1077⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3563⟩,⟨⟨Z446,Z5220,Z446,Z446⟩,⟨(R (R Z1314 u28 28) u30 30),Z5772,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2586 u52 52) u54 54),Z3826⟩,⟨⟨Z631,(R Z5406 u114 114),Z631,Z631⟩,⟨Z1577,Z6041,Z1577,Z1577⟩,Z2874,(R (R Z4280 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z5571,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1937,Z7369,Z1937,Z1937⟩,Z3357⟩,⟨⟨(R u7 Z315 7),Z4941,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z5681 u36 36) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2320 u46 46) u61 61),Z3615⟩,⟨⟨Z487,(R Z5255 u36 36),Z487,Z487⟩,⟨Z1377,(R (R Z5791 u43 43) u107 107),Z1377,Z1377⟩,Z2658,Z3873⟩,⟨⟨Z679,(R Z5444 u36 36),Z679,Z679⟩,⟨(R u1 Z1663 1),Z6753,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2941 57),Z4408⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4801 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5597 u36 36) u96 96),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1992 7),(R Z7594 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3430⟩,⟨⟨(R u71 Z333 71),(R Z4992 u36 36),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5700 u36 36),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2441,Z3677⟩,⟨⟨(R Z544 u107 107),Z5308,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1430,(R (R Z5809 u43 43) u107 107),Z1430,Z1430⟩,Z2757,Z3991⟩,⟨⟨(R u7 Z723 7),(R (R Z5473 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u36 36),Z6890,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z3018,(R Z4475 u36 36)⟩⟩,⟨⟨⟨Z182,(R Z4842 u36 36),Z182,Z182⟩,⟨Z1023,(R (R Z5642 u96 96) u114 114),Z1023,Z1023⟩,Z2083,Z3500⟩,⟨⟨(R Z386 u104 104),(R (R Z5024 u43 43) u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1235,Z5743,Z1235,Z1235⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3762⟩,⟨⟨Z580,(R Z5358 u36 36),Z580,Z580⟩,⟨Z1487,(R Z5855 u114 114),Z1487,Z1487⟩,Z2852,Z4113⟩,⟨⟨Z774,Z5502,Z774,Z774⟩,⟨(R Z1791 u43 43),Z6934,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z4556 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4619 u43 43) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5531 u36 36),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z7173,Z1903,Z1903⟩,Z3322⟩,⟨⟨Z289,(R Z4892 u114 114),Z289,Z289⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5668 u36 36),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u44 Z2254 44),Z3570⟩,⟨⟨Z459,Z5233,Z459,Z459⟩,⟨(R u94 Z1326 94),(R Z5778 u114 114),(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R u116 Z2640 116),Z3832⟩,⟨⟨Z649,Z5424,Z649,Z649⟩,⟨Z1598,Z6305,Z1598,Z1598⟩,Z2878,Z4311⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4724,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z5579,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7438,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3375⟩,⟨⟨(R u71 Z319 71),(R (R Z4957 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5685 u36 36),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2342 u110 110) u125 125),Z3620⟩,⟨⟨Z492,(R Z5271 u114 114),Z492,Z492⟩,⟨Z1387,(R (R Z5797 u43 43) u107 107),Z1387,Z1387⟩,(R u116 (R u84 Z2701 84) 116),Z3877⟩,⟨⟨(R u94 Z692 94),(R Z5449 u36 36),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1692 65),Z6794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u57 Z2948 57) u61 61),Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4813 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5616 u96 96),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1997 7),(R Z7688 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3446⟩,⟨⟨(R u7 Z339 7),(R (R Z4996 u36 36) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,(R Z5704 u36 36),Z1197,Z1197⟩,(R Z2450 u107 107),Z3696⟩,⟨⟨Z548,(R Z5315 u36 36),Z548,Z548⟩,⟨(R u84 Z1440 84),(R (R Z5813 u43 43) u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4014 u43 43) u107 107)⟩,⟨⟨(R u71 Z739 71),(R (R Z5477 u43 43) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1751,Z6894,Z1751,Z1751⟩,(R u57 Z3029 57),(R (R (R Z4480 u36 36) u43 43) u107 107)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4847 u36 36),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1046,(R Z5650 u96 96),Z1046,Z1046⟩,(R u121 Z2115 121),Z3506⟩,⟨⟨(R u1 Z398 1),Z5037,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z5752,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2509 57),Z3778⟩,⟨⟨(R Z594 u108 108),Z5371,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5859 u114 114),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2856,(R Z4207 u36 36)⟩,⟨⟨Z788,(R (R Z5509 u36 36) u96 96),Z788,Z788⟩,⟨(R Z1817 u107 107),(R Z6992 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4590 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5549,Z864,Z864⟩,⟨Z1919,Z7204,Z1919,Z1919⟩,Z3331⟩,⟨⟨Z298,Z4899,Z298,Z298⟩,⟨Z1103,(R (R (R Z5672 u36 36) u43 43) u107 107),Z1103,Z1103⟩,(R u44 (R (R Z2264 u36 36) u43 43) 44),Z3593⟩,⟨⟨Z470,(R Z5247 u36 36),Z470,Z470⟩,⟨Z1352,Z5782,Z1352,Z1352⟩,(R u116 Z2646 116),Z3854⟩,⟨⟨Z653,(R (R Z5431 u36 36) u96 96),Z653,Z653⟩,⟨(R Z1603 u96 96),Z6705,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4335 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4749,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),Z5586,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7453,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3386⟩,⟨⟨(R u71 Z324 71),(R Z4967 u36 36),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5692 u36 36),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2401,Z3647⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5279 u43 43) u107 107) u114 114),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1391,(R (R Z5801 u43 43) u107 107),Z1391,Z1391⟩,(R u116 (R u84 Z2712 84) 116),Z3881⟩,⟨⟨(R u7 Z707 7),Z5459,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z6839 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2961 121),(R (R Z4447 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4825,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1010 84),(R (R (R Z5623 u43 43) u96 96) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2021 71),(R (R Z7736 u28 28) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3456⟩,⟨⟨(R u7 Z343 7),(R Z5000 u36 36),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u20 20),(R Z5711 u114 114),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2454,Z3733⟩,⟨⟨(R u44 Z555 44),(R (R Z5340 u36 36) u96 96),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1464,(R Z5826 u114 114),Z1464,Z1464⟩,Z2825,Z4054⟩,⟨⟨(R u71 Z746 71),Z5486,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u114 114),Z6900,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u121 Z3046 121),(R Z4498 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R Z5655 u36 36),Z1058,Z1058⟩,(R u121 Z2128 121),Z3524⟩,⟨⟨(R u65 Z422 65),Z5050,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z5756 u43 43) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2547 121),Z3787⟩,⟨⟨(R Z598 u108 108),(R (R Z5383 u43 43) u107 107),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5864,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2863,(R Z4232 u114 114)⟩,⟨⟨Z799,(R (R Z5515 u96 96) u114 114),Z799,Z799⟩,⟨(R u116 Z1860 116),Z7042,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3254,(R (R (R Z4600 u43 43) u107 107) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4608 u43 43) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u96 96),(R (R (R Z5523 u36 36) u43 43) u107 107),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1893,Z7070,Z1893,Z1893⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4872 u43 43) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,(R Z5660 u36 36),Z1073,Z1073⟩,(R Z2161 u46 46),Z3545⟩,⟨⟨(R u65 Z431 65),(R Z5210 u36 36),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R Z5762 u114 114),Z1288,Z1288⟩,(R (R Z2581 u52 52) u54 54),Z3823⟩,⟨⟨Z618,(R (R Z5388 u43 43) u107 107),Z618,Z618⟩,⟨Z1560,Z5872,Z1560,Z1560⟩,Z2869,(R Z4266 u36 36)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),(R (R Z5556 u43 43) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1924,Z7295,Z1924,Z1924⟩,Z3352⟩,⟨⟨(R u7 Z309 7),Z4935,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5677 u36 36) u43 43) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2316 u46 46) u61 61),Z3610⟩,⟨⟨Z482,(R (R Z5252 u36 36) u114 114),Z482,Z482⟩,⟨Z1372,Z5787,Z1372,Z1372⟩,Z2655,Z3864⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5438 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6733,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2935 57),Z4382⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4790 u43 43) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R (R Z5592 u36 36) u96 96) u114 114),Z969,Z969⟩,⟨(R u7 Z1986 7),(R Z7522 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3425⟩,⟨⟨(R u71 Z330 71),(R Z4986 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R (R Z5697 u36 36) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2430,Z3665⟩,⟨⟨Z540,(R Z5300 u114 114),Z540,Z540⟩,⟨Z1424,(R (R (R Z5806 u43 43) u107 107) u114 114),Z1424,Z1424⟩,(R (R Z2741 u54 54) u61 61),Z3886⟩,⟨⟨(R u7 Z719 7),Z5468,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,Z6887,Z1720,Z1720⟩,(R u62 (R u57 Z2970 57) 62),(R Z4471 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4839 u36 36),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5637 u96 96),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z2052 u36 36),Z7775,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3472⟩,⟨⟨(R u71 Z365 71),Z5019,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,Z5730,Z1224,Z1224⟩,(R (R Z2478 u46 46) u64 64),Z3756⟩,⟨⟨Z574,(R Z5355 u36 36),Z574,Z574⟩,⟨(R u94 Z1475 94),Z5850,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2836,(R (R Z4087 u43 43) u107 107)⟩,⟨⟨Z770,(R Z5497 u114 114),Z770,Z770⟩,⟨(R (R Z1787 u36 36) u43 43),Z6919,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R Z3069 u107 107),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4615 u43 43) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z5528 u36 36),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,(R Z7128 u28 28),Z1898,Z1898⟩,Z3318⟩,⟨⟨Z269,(R Z4883 u114 114),Z269,Z269⟩,⟨Z1079,(R Z5665 u36 36),Z1079,Z1079⟩,(R (R Z2186 u108 108) u122 122),Z3564⟩,⟨⟨Z452,(R Z5223 u36 36),Z452,Z452⟩,⟨(R u94 Z1315 94),(R Z5775 u114 114),(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z2613,Z3827⟩,⟨⟨Z644,(R Z5419 u36 36),Z644,Z644⟩,⟨Z1579,Z6057,Z1579,Z1579⟩,Z2875,Z4303⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5574 u114 114),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),Z7402,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3359⟩,⟨⟨(R u7 Z316 7),Z4952,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5682 u36 36),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2332,Z3616⟩,⟨⟨Z488,(R Z5256 u36 36),Z488,Z488⟩,⟨Z1379,(R (R Z5793 u43 43) u107 107),Z1379,Z1379⟩,Z2659,Z3874⟩,⟨⟨(R u94 Z681 94),(R (R (R Z5445 u36 36) u43 43) u107 107),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u1 Z1666 1),(R Z6754 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2945 57),Z4413⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4804 u43 43) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z5606 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1993 7),Z7604,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3441⟩,⟨⟨Z334,(R (R (R Z4993 u36 36) u43 43) u107 107),Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5701 u36 36),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2443,Z3689⟩,⟨⟨(R Z545 u107 107),Z5310,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1434 84),(R (R Z5810 u43 43) u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2758,Z3992⟩,⟨⟨(R u7 Z725 7),(R (R Z5474 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R Z6891 u28 28),Z1740,Z1740⟩,(R u57 Z3019 57),(R (R (R Z4477 u36 36) u43 43) u107 107)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4843 u36 36) u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1032,(R Z5645 u96 96),Z1032,Z1032⟩,(R u57 Z2089 57),Z3501⟩,⟨⟨Z387,(R (R Z5026 u43 43) u107 107),Z387,Z387⟩,⟨(R u57 Z1239 57),Z5745,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3763⟩,⟨⟨Z583,(R Z5360 u36 36),Z583,Z583⟩,⟨(R Z1499 u125 125),(R Z5856 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2853,Z4114⟩,⟨⟨Z777,Z5504,Z777,Z777⟩,⟨(R Z1813 u107 107),(R Z6936 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z4578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4628 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z5540,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,Z7191,Z1905,Z1905⟩,Z3323⟩,⟨⟨Z292,(R Z4893 u114 114),Z292,Z292⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5669 u36 36),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u44 Z2255 44),Z3574⟩,⟨⟨Z460,(R (R Z5235 u36 36) u96 96),Z460,Z460⟩,⟨(R u94 Z1331 94),Z5779,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u116 Z2642 116),Z3833⟩,⟨⟨Z650,(R Z5425 u114 114),Z650,Z650⟩,⟨(R Z1600 u96 96),Z6313,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2888,(R Z4322 u36 36)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4739 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z5580,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z7443,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3382⟩,⟨⟨(R u71 Z320 71),Z4961,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R Z5687 u36 36) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2344 u110 110) u125 125),Z3632⟩,⟨⟨Z499,Z5275,Z499,Z499⟩,⟨Z1388,(R (R Z5798 u43 43) u107 107),Z1388,Z1388⟩,(R u116 (R u84 Z2702 84) 116),Z3878⟩,⟨⟨(R u94 Z695 94),(R Z5451 u36 36),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1694 65),Z6795,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2955 121),(R (R Z4422 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4814 u36 36),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5618 u43 43) u96 96) u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2016 71),Z7698,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3447⟩,⟨⟨(R u7 Z340 7),(R Z4997 u36 36),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1202,(R Z5705 u36 36),Z1202,Z1202⟩,Z2451,Z3710⟩,⟨⟨(R u44 Z550 44),(R (R Z5318 u43 43) u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1443 u96 96),(R (R Z5814 u43 43) u107 107),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R (R Z2769 u118 118) u125 125),(R Z4027 u114 114)⟩,⟨⟨(R u71 Z740 71),(R (R Z5478 u43 43) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1753,Z6895,Z1753,Z1753⟩,(R u57 Z3031 57),(R Z4484 u36 36)⟩⟩,⟨⟨⟨Z189,(R Z4848 u36 36),Z189,Z189⟩,⟨Z1049,(R Z5652 u96 96),Z1049,Z1049⟩,(R u121 Z2117 121),Z3517⟩,⟨⟨(R u65 Z415 65),Z5040,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5753 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2512 57),Z3780⟩,⟨⟨(R Z595 u108 108),(R (R Z5373 u43 43) u107 107),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5860 u114 114),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2859,(R Z4208 u36 36)⟩,⟨⟨Z791,(R Z5511 u96 96),Z791,Z791⟩,⟨(R u116 Z1847 116),Z7008,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4594 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4683 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z5550,Z873,Z873⟩,⟨Z1920,Z7227,Z1920,Z1920⟩,Z3333⟩,⟨⟨(R u7 Z304 7),Z4901,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R (R (R Z5673 u36 36) u43 43) u107 107),Z1105,Z1105⟩,(R u44 (R (R Z2267 u36 36) u43 43) 44),Z3594⟩,⟨⟨Z476,(R Z5248 u36 36),Z476,Z476⟩,⟨Z1358,Z5783,Z1358,Z1358⟩,(R u116 Z2647 116),Z3858⟩,⟨⟨Z654,(R Z5433 u96 96),Z654,Z654⟩,⟨(R Z1604 u96 96),Z6713,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4359⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4772 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R (R Z5587 u36 36) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7454,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3388⟩,⟨⟨(R u71 Z325 71),Z4977,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z5693 u36 36) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2404,Z3649⟩,⟨⟨(R Z519 u43 43),(R (R Z5282 u43 43) u107 107),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1392,(R (R (R Z5802 u43 43) u107 107) u114 114),Z1392,Z1392⟩,(R u116 (R Z2713 u114 114) 116),Z3882⟩,⟨⟨(R u7 Z710 7),Z5462,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z6855,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2962 121),(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4829 u43 43) u96 96) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5624 u43 43) u96 96) u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2022 71),(R Z7738 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3458⟩,⟨⟨(R u7 Z344 7),Z5002,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),Z5715,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u44 Z2459 44),Z3735⟩,⟨⟨Z557,(R Z5350 u96 96),Z557,Z557⟩,⟨(R (R Z1469 u30 30) u61 61),Z5830,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2826,Z4066⟩,⟨⟨(R u71 Z748 71),Z5492,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u114 114),Z6901,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u121 Z3048 121),(R Z4500 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,(R Z5656 u36 36),Z1062,Z1062⟩,(R Z2131 u107 107),Z3528⟩,⟨⟨(R u65 Z424 65),Z5052,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R Z5757 u43 43) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2548 121),Z3801⟩,⟨⟨Z599,(R (R (R Z5384 u43 43) u107 107) u114 114),Z599,Z599⟩,⟨Z1553,Z5866,Z1553,Z1553⟩,Z2864,Z4246⟩,⟨⟨Z802,(R Z5516 u96 96),Z802,Z802⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7043 u28 28),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3255,(R (R Z4602 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4610 u43 43) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5524 u36 36),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z7071,Z1894,Z1894⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z247,(R (R Z4873 u43 43) u107 107),Z247,Z247⟩,⟨Z1074,(R Z5661 u36 36),Z1074,Z1074⟩,Z2171,Z3546⟩,⟨⟨Z436,Z5212,Z436,Z436⟩,⟨(R (R Z1310 u28 28) u30 30),Z5766,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2582 u52 52) u54 54),Z3824⟩,⟨⟨Z620,(R (R Z5389 u43 43) u107 107),Z620,Z620⟩,⟨Z1562,Z5985,Z1562,Z1562⟩,Z2872,(R (R Z4278 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4700,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),(R (R Z5557 u43 43) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1925,Z7298,Z1925,Z1925⟩,Z3353⟩,⟨⟨(R u7 Z312 7),Z4936,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,(R (R (R Z5678 u36 36) u43 43) u107 107),Z1129,Z1129⟩,(R (R Z2318 u46 46) u61 61),Z3613⟩,⟨⟨Z485,(R Z5253 u36 36),Z485,Z485⟩,⟨Z1373,Z5788,Z1373,Z1373⟩,Z2656,Z3866⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5441 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6737,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u57 Z2939 57),(R (R Z4387 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R (R Z5595 u36 36) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1987 7),Z7538,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3427⟩,⟨⟨(R u71 Z331 71),(R Z4989 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5698 u36 36),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2435,Z3670⟩,⟨⟨(R Z541 u107 107),(R Z5301 u114 114),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1428 84),(R (R Z5807 u43 43) u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2743 u54 54) u61 61),(R Z3927 u36 36)⟩,⟨⟨(R u7 Z720 7),Z5471,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z6888,Z1729,Z1729⟩,(R u62 (R u57 Z2971 57) 62),(R Z4472 u36 36)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4840 u36 36) u43 43) u107 107),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5639 u96 96) u114 114),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z2053 u36 36),(R Z7788 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3489⟩,⟨⟨(R u71 Z366 71),(R (R Z5022 u43 43) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1227 84),Z5736,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z3757⟩,⟨⟨Z577,(R Z5356 u36 36),Z577,Z577⟩,⟨(R u94 Z1476 94),Z5852,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2850,(R Z4100 u114 114)⟩,⟨⟨Z771,(R Z5498 u114 114),Z771,Z771⟩,⟨(R Z1788 u36 36),Z6920,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3071,Z4545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4616 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5529 u36 36),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1900,Z7144,Z1900,Z1900⟩,Z3319⟩,⟨⟨Z270,Z4884,Z270,Z270⟩,⟨Z1082,(R (R Z5666 u36 36) u114 114),Z1082,Z1082⟩,(R (R Z2187 u110 110) u122 122),Z3566⟩,⟨⟨Z453,(R (R Z5226 u43 43) u107 107),Z453,Z453⟩,⟨(R u94 Z1319 94),(R Z5776 u114 114),(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2632,Z3829⟩,⟨⟨Z646,Z5421,Z646,Z646⟩,⟨Z1592,Z6125,Z1592,Z1592⟩,Z2876,Z4306⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R Z5575 u114 114),Z935,Z935⟩,⟨(R (R Z1948 u46 46) u54 54),Z7423,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3372⟩,⟨⟨(R u7 Z317 7),(R Z4954 u36 36),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5683 u36 36),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2334,Z3617⟩,⟨⟨Z489,Z5266,Z489,Z489⟩,⟨Z1381,(R (R Z5794 u43 43) u107 107),Z1381,Z1381⟩,Z2665,Z3875⟩,⟨⟨Z689,(R Z5446 u36 36),Z689,Z689⟩,⟨(R u1 Z1672 1),Z6782,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2946 57),Z4414⟩⟩,⟨⟨⟨Z87,Z4811,Z87,Z87⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5608 u43 43) u96 96) u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1995 7),(R Z7646 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3443⟩,⟨⟨(R u7 Z336 7),(R Z4994 u36 36),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5702 u36 36),Z1182,Z1182⟩,(R Z2448 u107 107),Z3690⟩,⟨⟨Z546,Z5312,Z546,Z546⟩,⟨(R u84 Z1435 84),(R (R Z5811 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2761,Z3996⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5475 u43 43) u107 107) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z6892,Z1743,Z1743⟩,(R u57 Z3020 57),(R (R (R Z4478 u36 36) u43 43) u107 107)⟩⟩,⟨⟨⟨Z185,(R Z4844 u36 36),Z185,Z185⟩,⟨Z1041,(R Z5646 u96 96),Z1041,Z1041⟩,(R u57 Z2100 57),Z3503⟩,⟨⟨(R u1 Z389 1),(R (R Z5027 u43 43) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5748,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),Z3775⟩,⟨⟨Z584,(R Z5361 u36 36),Z584,Z584⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5857 u114 114),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2854,Z4116⟩,⟨⟨Z780,Z5506,Z780,Z780⟩,⟨(R Z1815 u107 107),Z6937,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3211,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z5542 u43 43) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,(R Z7192 u28 28),Z1911,Z1911⟩,Z3325⟩,⟨⟨Z294,Z4896,Z294,Z294⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5670 u36 36),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u44 Z2258 44),Z3589⟩,⟨⟨Z461,(R (R (R Z5238 u43 43) u96 96) u107 107),Z461,Z461⟩,⟨(R Z1338 u122 122),Z5780,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u116 Z2644 116),Z3837⟩,⟨⟨Z651,Z5426,Z651,Z651⟩,⟨(R Z1601 u96 96),Z6457,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4333 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4745 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5582,Z943,Z943⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7444 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3384⟩,⟨⟨(R u71 Z321 71),Z4964,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5688 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2345 u110 110) u125 125),Z3642⟩,⟨⟨Z514,Z5276,Z514,Z514⟩,⟨Z1389,(R (R Z5799 u43 43) u107 107),Z1389,Z1389⟩,(R u116 (R u84 Z2710 84) 116),Z3879⟩,⟨⟨(R Z700 u110 110),(R Z5452 u36 36),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),Z6818,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2956 121),(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4817 u43 43) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),(R (R (R (R Z5619 u43 43) u96 96) u107 107) u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2018 71),Z7704,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3451⟩,⟨⟨(R u7 Z341 7),(R Z4998 u36 36),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),(R Z5706 u36 36),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2452 u107 107),Z3713⟩,⟨⟨Z551,Z5325,Z551,Z551⟩,⟨Z1447,(R (R Z5815 u43 43) u107 107),Z1447,Z1447⟩,(R (R Z2770 u118 118) u125 125),Z4039⟩,⟨⟨(R u71 Z742 71),(R (R Z5479 u43 43) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z6896 u104 104),Z1756,Z1756⟩,(R u57 Z3033 57),(R (R Z4490 u36 36) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4857,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R Z5653 u36 36),Z1053,Z1053⟩,(R u121 Z2119 121),Z3519⟩,⟨⟨(R u65 Z418 65),(R Z5045 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R Z5754 u43 43) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2518 57),Z3783⟩,⟨⟨(R Z596 u108 108),Z5375,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5861 u114 114),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2860,Z4214⟩,⟨⟨Z795,(R (R (R Z5512 u43 43) u96 96) u107 107),Z795,Z795⟩,⟨Z1848,Z7037,Z1848,Z1848⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4596 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4686 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,(R (R Z5552 u43 43) u107 107),Z881,Z881⟩,⟨Z1921,(R Z7248 u28 28),Z1921,Z1921⟩,Z3335⟩,⟨⟨(R u7 Z305 7),Z4903,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 Z1107 94),(R (R (R (R Z5674 u36 36) u43 43) u107 107) u114 114),(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2295,Z3595⟩,⟨⟨Z479,(R (R (R Z5249 u36 36) u43 43) u107 107),Z479,Z479⟩,⟨Z1359,Z5784,Z1359,Z1359⟩,(R u116 Z2649 116),Z3859⟩,⟨⟨Z657,(R (R (R Z5434 u43 43) u96 96) u107 107),Z657,Z657⟩,⟨Z1605,Z6717,Z1605,Z1605⟩,(R u116 Z2911 116),Z4364⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4775 u43 43) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z5588 u36 36) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,(R Z7456 u104 104),Z1977,Z1977⟩,Z3390⟩,⟨⟨(R u71 Z326 71),Z4978,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R Z5694 u36 36) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2426 u43 43),Z3651⟩,⟨⟨Z522,(R (R Z5283 u43 43) u107 107),Z522,Z522⟩,⟨Z1393,(R (R (R Z5803 u43 43) u107 107) u114 114),Z1393,Z1393⟩,Z2719,Z3883⟩,⟨⟨(R u7 Z713 7),(R (R Z5464 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z6884,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2963 121),(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4832 u96 96) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5630 u96 96),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2023 71),(R Z7740 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3469⟩,⟨⟨(R u71 Z361 71),Z5010,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R (R (R Z5719 u43 43) u107 107) u114 114),Z1212,Z1212⟩,(R u44 Z2461 44),Z3738⟩,⟨⟨(R u44 Z561 44),(R Z5352 u36 36),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5841 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2827,(R Z4074 u36 36)⟩,⟨⟨(R u71 Z749 71),Z5493,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1763 u114 114),Z6903,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u121 Z3055 121),(R Z4502 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4869 u43 43) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,(R (R Z5657 u36 36) u114 114),Z1067,Z1067⟩,Z2136,Z3530⟩,⟨⟨(R u65 Z427 65),Z5054,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z5758 u43 43) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2550 121),Z3803⟩,⟨⟨Z603,(R (R Z5385 u43 43) u107 107),Z603,Z603⟩,⟨Z1554,Z5868,Z1554,Z1554⟩,Z2865,Z4248⟩,⟨⟨(R Z805 u96 96),(R Z5519 u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1871,Z7055,Z1871,Z1871⟩,Z3257,(R (R Z4603 u43 43) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23161 ok23161)
