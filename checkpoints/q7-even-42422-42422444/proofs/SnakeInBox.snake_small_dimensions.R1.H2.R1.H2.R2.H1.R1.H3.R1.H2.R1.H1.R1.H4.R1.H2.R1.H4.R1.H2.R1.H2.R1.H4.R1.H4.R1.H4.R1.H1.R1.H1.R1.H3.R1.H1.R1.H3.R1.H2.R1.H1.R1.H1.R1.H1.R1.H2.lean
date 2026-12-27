import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37849 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 828755800930730020) (lf 90117)) (node (lf 15369412773) (lf 981870486713761816) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 8855337977568157040698) (lf 1646665) (lf 1646665)) (node (lf 6644359207) (lf 6272568601973985820684) (lf 6644359207) (lf 6644359207))) (node (node (lf 106507) (lf 85770966892568) (lf 999917875941326890) (lf 106507)) (node (lf 3154468903) (lf 6863008536317934354460) (lf 3154468903) (lf 3154468903)) (node (lf 114362968260748) (lf 9371999941716876279880) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175186128) (lf 972891878117212172) (lf 16175186128) (lf 16175186128))) (node (node (lf 10134659219) (lf 109963243511880) (lf 999906876395864132) (lf 10134659219)) (node (lf 101717107957911) (lf 9150638997438796218412) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 972854494452875272) (lf 14698569923) (lf 14698569923)) (node (lf 1148553160883421374) (lf 999917874464931860) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 156132597465100) (lf 139647037456448) (lf 156132597465100) (lf 156132597465100)) (node (lf 860289795624386718) (lf 1117012566435889242) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 972870987127537672) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 882790196339834906) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3342697) (lf 118758262505508) (lf 1597575)) (node (lf 12416508041) (lf 123157382692888) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 1053952271081603136) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860028488) (lf 101165808320524) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 112711552868493) (lf 128651921014808) (lf 118760007991358) (lf 112711552868493)) (node (lf 1450033) (lf 8265060165114212745244) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 9371972926716181774420) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 747685509006147604) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 136351522578552) (lf 1071975472126869578) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 900822192135667770) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564352199) (lf 972859992011096072) (lf 14564352199) (lf 14564352199)) (node (lf 3260681) (lf 6272631657866327261206) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 1117002668079775816) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1144050656874578040) (lf 13624713411) (lf 13624713411)) (node (lf 17114587355) (lf 101164197412872) (lf 17114587355) (lf 17114587355)) (node (lf 3522875) (lf 891803996422455334) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 8781505954281794551846) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 136347495432216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 1117021358502264896) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 747674510937079820) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 1026906486276390940) (lf 999913478834339920) (lf 1302667)) (node (lf 1466419) (lf 9372062967922403770396) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487312) (lf 9150666053121420951658) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974903) (lf 7674584206371291693076) (lf 974903) (lf 974903))) (node (node (lf 10671546515) (lf 1144014370239397942) (lf 10671546515) (lf 10671546515)) (node (lf 12819325083) (lf 128654940913728) (lf 12819325083) (lf 12819325083)) (node (lf 1108007568621060246) (lf 101165808287752) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3227925) (lf 972891878788300822) (lf 3227925) (lf 3227925))) (node (node (lf 123156108132508) (lf 1053962168901124186) (lf 123156108132508) (lf 123156108132508)) (node (lf 55530505150469) (lf 8412616117599299239990) (lf 55530505150469) (lf 55530505150469)) (node (lf 123709622460577) (lf 972886380290555912) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342663) (lf 107764488863812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 3391869) (lf 8781442906086034505770) (lf 319495)) (node (lf 26941055082509) (lf 810742501396021276) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478159274122) (lf 9150539933640156676168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1144046262788374734) (lf 882806691430170636) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5436219409) (lf 981879282806915083) (lf 8781560010671462629438) (lf 5436219409)) (node (lf 99517816152213) (lf 900814488306450476) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906966728) (lf 936842188833816618) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16711876792) (lf 7674701299961603538964) (lf 16711876792) (lf 16711876792))) (node (node (lf 120407060603027) (lf 1144016568389681163) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 1026932877306921036) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909905995) (lf 828753600028393480) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326235) (lf 7010510430214329516058) (lf 3326235) (lf 3326235))) (node (node (lf 12013887651) (lf 1080989264223535204) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 9371972910223507357750) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 720657313635139596) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 107762877792324) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 828759099465662500) (lf 155659)) (node (lf 8412526040113556504708) (lf 837764092583575576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 9150539925943575281722) (lf 57729796874311) (lf 57729796874311)) (node (lf 13208400238713250562086) (lf 6125012663782550487052) (lf 13208400238713250562086) (lf 13208400238713250562086))) (node (node (lf 1155211) (lf 12080734232) (lf 7674737344151785357360) (lf 1155211)) (node (lf 7449468967) (lf 837755296893321244) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 9150539935839179931724) (lf 5436465227) (lf 5436465227)) (node (lf 16174940336) (lf 118756651892748) (lf 16174940336) (lf 16174940336))) (node (node (lf 10403111059) (lf 119858848129114) (lf 972891882009526342) (lf 10403111059)) (node (lf 135802102669479) (lf 100067638247478) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531287650685304852) (lf 828743704423596040) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3260675) (lf 720660612841160726) (lf 3260675) (lf 3260675))) (node (node (lf 10537361557) (lf 954873077803057159) (lf 10537361557) (lf 10537361557)) (node (lf 1144019320927797406) (lf 1080987067951743072) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12913288357932668928030) (lf 828759097586614280) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522861) (lf 8191291202118238208026) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3457387) (lf 7453250308979743342630) (lf 1335443)) (node (lf 12416589961) (lf 136351522422808) (lf 12416589961) (lf 12416589961)) (node (lf 119310502109321) (lf 1026932871938015296) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630363545429098538) (lf 909815095054909452) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046280383705464964) (lf 139647305891864) (lf 909834889216999492) (lf 7527046280383705464964)) (node (lf 62126769446929) (lf 8412697168098940895260) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714443) (lf 9150612001129799385178) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 855771900063236116) (lf 1859763) (lf 1859763))) (node (node (lf 954848892909928580) (lf 837769590141796363) (lf 1071971067906293840) (lf 954848892909928580)) (node (lf 16711622837) (lf 1008908583192756282) (lf 16711622837) (lf 16711622837)) (node (lf 14967054487) (lf 6272586614173472079880) (lf 14967054487) (lf 14967054487)) (node (lf 3195149) (lf 765694407004733462) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 1026932874555457612) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 8412553067204515938358) (lf 14161600707) (lf 14161600707)) (node (lf 17114587343) (lf 7674701293364533772296) (lf 17114587343) (lf 17114587343)) (node (lf 3375425) (lf 855777398426681386) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3539315) (lf 8191246172719034187814) (lf 11074084997)) (node (lf 129204361715875) (lf 1117004865827602456) (lf 129204361715875) (lf 129204361715875)) (node (lf 113813212455107) (lf 8043699260418551283784) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523751535) (lf 7453250294686092181516) (lf 8523751535) (lf 8523751535))) (node (node (lf 1433735) (lf 1116978478823964700) (lf 130856380727406) (lf 1433735)) (node (lf 12148170915) (lf 918833291573428268) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573321) (lf 747672312786239496) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089207) (lf 6494019607249497178132) (lf 2089207) (lf 2089207))) (node (node (lf 13745439023113) (lf 900822189115768890) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 918844287226576968) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 936836692550746120) (lf 15101272277) (lf 15101272277)) (node (lf 3227927) (lf 747685509408800794) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 1117012563415990362) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 8265060179407863906358) (lf 125907571876035) (lf 125907571876035)) (node (lf 1013431976446263456) (lf 7674755336560062316552) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195211) (lf 14497022112) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 3506557) (lf 972881984525680682) (lf 1368199)) (node (lf 97318390292645) (lf 837768497206870044) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 8855419050058031251528) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788145326) (lf 118759604977676) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14026940557) (lf 1080958477897957420) (lf 8781587032269226901566) (lf 14026940557)) (node (lf 12148056213) (lf 8043681230626878980140) (lf 12148056213) (lf 12148056213)) (node (lf 8855446076609906933904) (lf 909831586185822270) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 69826438225983) (lf 7674728321559367811092) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073901723) (lf 116557292929088) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956087) (lf 1144026467618766924) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224275482) (lf 7453232278088559411208) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473693) (lf 972874286870429722) (lf 3473693) (lf 3473693))) (node (node (lf 55528357404707) (lf 1144039658134208523) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412634141899923931268) (lf 9372062982216054931510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604255219358924836) (lf 6493920523659648335884) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3359067) (lf 936859783905542218) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 8781442902787499622436) (lf 77978150488493595035746308)) (node (lf 12282290339) (lf 1144008871808172056) (lf 12282290339) (lf 12282290339)) (node (lf 44535120437257) (lf 9371972912422530613306) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258185) (lf 7453178237092054122508) (lf 7047258185) (lf 7047258185))) (node (node (lf 1155085) (lf 9328656408) (lf 972888581998198832) (lf 1155085)) (node (lf 12819243183) (lf 1008892084880932892) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 9150611993433217990732) (lf 5302214727) (lf 5302214727)) (node (lf 958515) (lf 1071933684510949388) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 125356406300772) (lf 999917877820375110) (lf 14161240211)) (node (lf 105015642742935) (lf 981884786405228598) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 972858892499451912) (lf 117112149942421) (lf 117112149942421)) (node (lf 3416479) (lf 792721505414152214) (lf 3416479) (lf 3416479))) (node (node (lf 10537312397) (lf 981894678989979720) (lf 10537312397) (lf 10537312397)) (node (lf 175926223028272) (lf 1080989266974998628) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862875) (lf 972874285662470152) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309873) (lf 118757591416858) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3309935) (lf 909828290939273254) (lf 1089541)) (node (lf 101166211170440) (lf 1116992771199516696) (lf 101166211170440) (lf 101166211170440)) (node (lf 936859236700815496) (lf 1026937269984591936) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411962027) (lf 87970326315020) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253963) (lf 98966516621340) (lf 909835988728627270) (lf 253963)) (node (lf 11879702701) (lf 8634085118581622439964) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 9150612004428334268512) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 936836693356052500) (lf 958565) (lf 958565))) (node (node (lf 954862087519248516) (lf 100064886784054) (lf 1071978764487688286) (lf 954862087519248516)) (node (lf 34638576050203) (lf 1116994974249844794) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005383) (lf 7305604282303086018568) (lf 14967005383) (lf 14967005383)) (node (lf 3326221) (lf 936849887629803542) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 1026937272333533268) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1008906378532094006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556818512) (lf 7305793433487435923464) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506497) (lf 118758665617450) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 8781587019075087368230) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 1053962166686400536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206375243971) (lf 8855355999663247949896) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361578709332567638062) (lf 8781415867995595816972) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695919) (lf 98967590363180) (lf 7674728344649111994430) (lf 1695919)) (node (lf 12282388627) (lf 1053941280394788908) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 891789699885613068) (lf 132505178579145) (lf 132505178579145)) (node (lf 1693419988264583272) (lf 7674638249566820237332) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50031738740763) (lf 981886982677020730) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532077) (lf 1026930678283665480) (lf 1532077) (lf 1532077)) (node (lf 16711950553) (lf 1071944681372106760) (lf 16711950553) (lf 16711950553)) (node (lf 3408153) (lf 855771900465889306) (lf 3408153) (lf 3408153))) (node (node (lf 6644097059) (lf 1026943867054456843) (lf 6644097059) (lf 6644097059)) (node (lf 117111747322053) (lf 9150539923744552026166) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 8191291192222633558024) (lf 7181475939) (lf 7181475939)) (node (lf 3391821) (lf 909831589071503422) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 882798992432857130) (lf 79791760533807327459983364)) (node (lf 11879686285) (lf 954862087518715932) (lf 11879686285) (lf 11879686285)) (node (lf 1495237412451287052) (lf 9150593976835685220424) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856913457) (lf 972881982512414732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879587985) (lf 100067638829110) (lf 7674737355146901635140) (lf 11879587985)) (node (lf 30239992635415) (lf 8043699245025388494892) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586627) (lf 720652915320127496) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884026638398) (lf 8191246162823429537812) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 8043618172539944263818) (lf 123151745286155) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96114251522628260181950494) (lf 1053958873117704276) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245066907) (lf 747672311913824264) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 936849887898239002) (lf 3162407) (lf 3162407))) (node (node (lf 12148056227) (lf 1117024658043895920) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 1008908577555349562) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 7305577262904345001996) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490139) (lf 999913477223727184) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 7674737337554715590692) (lf 1335429)) (node (lf 12416508069) (lf 109963242962968) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614661) (lf 918844280247222336) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642341) (lf 693631315408535564) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000833945388945089052676) (lf 119855827861528) (lf 882809992917844030) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 8265042150715703230492) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 9150593983432754987092) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 720660612706942996) (lf 811091) (lf 811091))) (node (node (lf 83418980732527781374738436) (lf 131953476067440) (lf 972891882277961802) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 1080963978207559734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972894631594852500) (lf 6272568599774962565128) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3383707) (lf 936836693490270230) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 1053952273028038728) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1117021362528911466) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 891813890416492552) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 891802896910827556) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 7453340380972290916390) (lf 4630585349)) (node (lf 58827831877675) (lf 1116994970222805016) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1144034160575987776) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 972867688861040652) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1187975) (lf 918820095219302428) (lf 936859785516154954) (lf 1187975)) (node (lf 16174686381) (lf 9371972895929856196636) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 9150639028225121796196) (lf 62128917192777) (lf 62128917192777)) (node (lf 991351) (lf 1071944682177413140) (lf 991351) (lf 991351))) (node (node (lf 10256524826167014998022) (lf 1080963975456096310) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1414164371814563866) (lf 116560312827968) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16577716375) (lf 693629116385280008) (lf 16577716375) (lf 16577716375)) (node (lf 3260687) (lf 972881983183503382) (lf 3260687) (lf 3260687))) (node (node (lf 123705863954589) (lf 1117009264881107028) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412161093) (lf 7527172402059630149686) (lf 46734412161093) (lf 46734412161093)) (node (lf 23623114832) (lf 8191237149027105013768) (lf 23623114832) (lf 23623114832)) (node (lf 3162439) (lf 936845490254381104) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 828759099868315690) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1117021358502264856) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 8265096218100487585864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735759) (lf 972874285930905612) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473613) (lf 900814492534374444) (lf 7674737351848366751806) (lf 3288473613)) (node (lf 12416622771) (lf 7822239236948668891180) (lf 12416622771) (lf 12416622771)) (node (lf 132506252353737) (lf 108862389526598) (lf 132506252353737) (lf 132506252353737)) (node (lf 136905775325369) (lf 936849887495585812) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590957989897410068490) (lf 1080966172666970123) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1417373) (lf 1144024268595511368) (lf 1417373) (lf 1417373)) (node (lf 136903762026697) (lf 828752500516749320) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 936836693758705690) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 1117015862219309152) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853765) (lf 9150566945342316298294) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 999873891047030792) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 104464342908990) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13490004101) (lf 9059893259) (lf 8781541985277836836906) (lf 13490004101)) (node (lf 3288719403) (lf 1053941279321047068) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 9150611991234194735176) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662138928) (lf 891789699013197836) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1204243) (lf 12080701504) (lf 909834883848290372) (lf 1204243)) (node (lf 11437512784544503578662) (lf 9150539918246993887276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 6493884492663606050824) (lf 14295916691) (lf 14295916691)) (node (lf 140204243271902) (lf 972891878654083092) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 15944730714125) (lf 131948912050187) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 1008926175378800730) (lf 140200551866543) (lf 140200551866543)) (node (lf 122060489244826) (lf 7010528434717234380808) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162411) (lf 7453340374375221149722) (lf 3162411) (lf 3162411))) (node (node (lf 12148121765) (lf 1144050654123114616) (lf 12148121765) (lf 12148121765)) (node (lf 13490512067) (lf 7822320309438543102010) (lf 13490512067) (lf 13490512067)) (node (lf 7449944135) (lf 8191020978444014092300) (lf 7449944135) (lf 7449944135)) (node (lf 3318163) (lf 130856380530798) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 7010528450110397169700) (lf 155653)) (node (lf 15369281669) (lf 1116978477548142616) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 9150485882748046737466) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864199) (lf 6493929530858903093260) (lf 7986864199) (lf 7986864199))) (node (node (lf 221195) (lf 85771235328024) (lf 118758665158698) (lf 221195)) (node (lf 4228243499) (lf 819740898383806492) (lf 4228243499) (lf 4228243499)) (node (lf 112713499443340) (lf 9150666034429723279432) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175186096) (lf 8191291194421656813580) (lf 16175186096) (lf 16175186096))) (node (node (lf 10403094675) (lf 112162266767436) (lf 1071964470836527172) (lf 10403094675)) (node (lf 105015777091751) (lf 9150666019036560490540) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 630578721601978376) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 118757188763668) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 139646432968715) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019321196298414) (lf 1144034164200161370) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690034767) (lf 8191120055436793167880) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375405) (lf 972886381498515482) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3359083) (lf 828755801064947750) (lf 1204363)) (node (lf 12416589989) (lf 125356405981208) (lf 12416589989) (lf 12416589989)) (node (lf 119310502125705) (lf 1080973869248479296) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 855771899526365196) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093893) (lf 131950724382744) (lf 104465953521726) (lf 112710479093893)) (node (lf 62126769446959) (lf 8855355975473992138780) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730831) (lf 9150639019429028773972) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 765699907515662356) (lf 2023635) (lf 2023635))) (node (node (lf 117110136348821) (lf 139650057429118) (lf 118761215295568) (lf 117110136348821)) (node (lf 12416639157) (lf 918836590645182522) (lf 12416639157) (lf 12416639157)) (node (lf 14564352151) (lf 675614717875765256) (lf 14564352151) (lf 14564352151)) (node (lf 3293449) (lf 6493992586751244533782) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 1144024265575612488) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 7379535399074901999670) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 7231979435594699227144) (lf 14967070879) (lf 14967070879)) (node (lf 3277119) (lf 118758397181990) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 7453376409769309945894) (lf 4630814725)) (node (lf 129204361732267) (lf 139646432968728) (lf 129204361732267) (lf 129204361732267)) (node (lf 99739700883462732043010058) (lf 1117024657037197376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211051) (lf 828755799320117260) (lf 7584211051) (lf 7584211051))) (node (node (lf 1433739) (lf 1053928084040663068) (lf 114361558171728) (lf 1433739)) (node (lf 3959873587) (lf 819754099771097132) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 9372063010803357253738) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114800375) (lf 972867689397911572) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282159251) (lf 102263641604154) (lf 12282159251) (lf 12282159251)) (node (lf 12550824107) (lf 131953475846208) (lf 12550824107) (lf 12550824107)) (node (lf 1108004269683425430) (lf 855771899257929736) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3277077) (lf 936831192845123606) (lf 3277077) (lf 3277077))) (node (node (lf 1008894837821505680) (lf 1080983766396960858) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 8855337975369133785142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958062288) (lf 8191246156226359771144) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424585) (lf 108864000491590) (lf 3424585) (lf 3424585)))) (node (node (node (lf 581639) (lf 3416479) (lf 891813892698193962) (lf 581639)) (node (lf 1351106279510458404) (lf 7379472334386467536924) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1679437) (lf 9371900862525073948744) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374702) (lf 891813890684928012) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9731940489) (lf 981879286095626284) (lf 972891881472655422) (lf 9731940489)) (node (lf 12416622757) (lf 1116987273641459756) (lf 12416622757) (lf 12416622757)) (node (lf 8265082710607389065360) (lf 93466340950058) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3113076) (lf 972881983049285652) (lf 3113076) (lf 3113076))) (node (node (lf 120409073885339) (lf 1144016569262653498) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244511) (lf 1053954475071193164) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 7010510420318724866056) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 828755800259641370) (lf 3375389) (lf 3375389))) (node (node (lf 15235113123) (lf 1117018060974129252) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 9150639002936354357302) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604255219359170628) (lf 6051198665889813790732) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3473749) (lf 936857584882286662) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 7010555471708161441828) (lf 286731)) (node (lf 1368103) (lf 1026915279751708696) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 9371900854828492554298) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242011785445414) (lf 6272586616372495335436) (lf 13208400242011785445414) (lf 13208400242011785445414))) (node (node (lf 1269899) (lf 100064886702104) (lf 972886382974910512) (lf 1269899)) (node (lf 7449600047) (lf 9150422815860589019164) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 9150566957436944203852) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 1071975467966119948) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 119858848161882) (lf 8191291226307494019142) (lf 12013723795)) (node (lf 105015642841255) (lf 900819993112412214) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308434414017740820) (lf 7010429355525432049672) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293443) (lf 972862191973908502) (lf 3293443) (lf 3293443))) (node (node (lf 10537361549) (lf 954873081225707592) (lf 10537361549) (lf 10537361549)) (node (lf 9371806279240076607646) (lf 1117015864970772576) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 12913288357382577569822) (lf 7010555456314998652936) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178801) (lf 936833391868379162) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3539307) (lf 8781415882289246978086) (lf 1597587)) (node (lf 828759099600830600) (lf 139650057355288) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119311039013001) (lf 1117004865827602496) (lf 119311039013001) (lf 119311039013001)) (node (lf 1630363545428901930) (lf 936836692819181580) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7527046286980976582794) (lf 774704907143184412) (lf 936856486981271620) (lf 7527046286980976582794)) (node (lf 11215908654132681342992) (lf 8634058096983858167836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 9150639022727563657306) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 882793497827508244) (lf 1728691) (lf 1728691))) (node (node (lf 954862087519248530) (lf 837769595577647158) (lf 122060287049822) (lf 954862087519248530)) (node (lf 136351858475188) (lf 1026922981702271034) (lf 136351858475188) (lf 136351858475188)) (node (lf 16577667271) (lf 828747002958528520) (lf 16577667271) (lf 16577667271)) (node (lf 3244301) (lf 855785094336987158) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1053954472319729740) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 9150422830154240180278) (lf 15235342531) (lf 15235342531)) (node (lf 17114587295) (lf 972881982243979272) (lf 17114587295) (lf 17114587295)) (node (lf 3408193) (lf 882798996190953514) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 891803992664358950) (lf 13221568645)) (node (lf 129205167055019) (lf 1080980466318344216) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 8265060189303468556360) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 972870987395973132) (lf 7584210991) (lf 7584210991))) (node (node (lf 1695879) (lf 1144000076319801372) (lf 122058139566174) (lf 1695879)) (node (lf 12148170899) (lf 954862088592457772) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595529) (lf 891787500862357512) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114783927) (lf 7674611227969055965204) (lf 17114783927) (lf 17114783927))) (node (node (lf 153933305774088) (lf 900822189384204346) (lf 153933305774088) (lf 153933305774088)) (node (lf 102816351084699) (lf 954873084245606472) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 118757994332168) (lf 14564368585) (lf 14564368585)) (node (lf 3277079) (lf 765699907918315546) (lf 3277079) (lf 3277079))) (node (node (lf 2885984291) (lf 1117012563684425818) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 9150503894947532996662) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709555343520) (lf 972888579313844232) (lf 123709555343520) (lf 123709555343520)) (node (lf 3244363) (lf 122058140024926) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 3539325) (lf 8781505956480817807402) (lf 1630343)) (node (lf 11611234469) (lf 98966516006940) (lf 11611234469) (lf 11611234469)) (node (lf 44535388872717) (lf 9150566955237920948296) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696787118) (lf 101164465848332) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10805715081) (lf 1116987274648551468) (lf 118760007335998) (lf 10805715081)) (node (lf 828761849185206420) (lf 8412616112101741101100) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8855446076609772716176) (lf 1071961172771455038) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1720444884563640414) (lf 972885281584218132) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120409073868947) (lf 119855827861568) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956079) (lf 981901279079645268) (lf 69823350956079) (lf 69823350956079)) (node (lf 1558297154224209946) (lf 7674593206973476683784) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490077) (lf 8191147086930162090010) (lf 3490077) (lf 3490077))) (node (node (lf 55528357404677) (lf 1144039659006836836) (lf 55528357404677) (lf 55528357404677)) (node (lf 8412670170696942895236) (lf 900822184887844922) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909316706469) (lf 828743704692031500) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391835) (lf 118760813101130) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 101166076461092) (lf 1106053)) (node (lf 12282355879) (lf 100067638165528) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 9150639005135377612858) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121098345) (lf 7674539165976971395084) (lf 8121098345) (lf 8121098345))) (node (node (lf 42333143932933) (lf 109960223064088) (lf 972891880533131312) (lf 42333143932933)) (node (lf 16040468655) (lf 1116978477548437532) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 9150639015030982262860) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7674521155976508391444) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 128654941151338) (lf 118760544206918) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 1008906384169500726) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 666607518621007880) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 101165808402454) (lf 3449251) (lf 3449251))) (node (node (lf 720662262378037388) (lf 1008916277022687304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028272) (lf 1117018063994028132) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 8781442887394336833544) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 1071975468905644058) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3342703) (lf 118759605190694) (lf 872488965)) (node (lf 101166882275464) (lf 1144014369366392856) (lf 101166882275464) (lf 101166882275464)) (node (lf 972888033719779464) (lf 1117009263874179136) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407411765419) (lf 1071944681640542220) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 819740903148535836) (lf 936857586492899398) (lf 647215)) (node (lf 132503030849709) (lf 8855446047466539712540) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 9150639026026098540640) (lf 53331750395977) (lf 53331750395977)) (node (lf 958549) (lf 118757994430484) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 900819990092513334) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1144016572014116922) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967005335) (lf 7453178234893030866952) (lf 14967005335) (lf 14967005335)) (node (lf 3162383) (lf 118759605059606) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 1026937272601968724) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1026920777310011446) (lf 1613893) (lf 1613893)) (node (lf 23623114846) (lf 7453367386077380771848) (lf 23623114846) (lf 23623114846)) (node (lf 3522881) (lf 882802294725836848) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 118758396723238) (lf 11074183301)) (node (lf 8633913991695816810634) (lf 1117012562409111576) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314784459) (lf 9150503904843137646664) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735787) (lf 828759097855049740) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7600842271574581133446) (lf 819749699509993516) (lf 972885284402790462) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 1116991675178090540) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353741) (lf 936833392740794394) (lf 132506252353741) (lf 132506252353741)) (node (lf 1693419988264583272) (lf 972874286467776532) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50031738707987) (lf 1008908580441292858) (lf 50031738707987) (lf 50031738707987)) (node (lf 1532061) (lf 1053952276047937608) (lf 1532061) (lf 1532061)) (node (lf 16711885001) (lf 6125057697579801018376) (lf 16711885001) (lf 16711885001)) (node (lf 3424537) (lf 882793498230161434) (lf 3424537) (lf 3424537))) (node (node (lf 11208532131) (lf 1026943869671735392) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 9371900852629469298742) (lf 125907840344261) (lf 125907840344261)) (node (lf 876643) (lf 936823496263729160) (lf 876643) (lf 876643)) (node (lf 3457357) (lf 936853186835775550) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205138888510980100) (lf 3441023) (lf 7453376411968333201450) (lf 9740205138888510980100)) (node (lf 11611185293) (lf 981883685282988060) (lf 11611185293) (lf 11611185293)) (node (lf 1495239061920055308) (lf 9371954905720602493000) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856716849) (lf 8191210129628363997196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027071633) (lf 100067638165515) (lf 972886384317087812) (lf 14027071633)) (node (lf 34638307581975) (lf 8412634126500250615852) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745107) (lf 6051162634893771505672) (lf 1745107) (lf 1745107)) (node (lf 140204310388959) (lf 891794097059708948) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8043618171440365453450) (lf 125353386082368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309487) (lf 1080980470881976404) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 8781397851398063046664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 118759605092378) (lf 3227943) (lf 3227943))) (node (node (lf 15369281699) (lf 1117024658312331376) (lf 15369281699) (lf 15369281699)) (node (lf 4899528771) (lf 1026922976333267002) (lf 4899528771) (lf 4899528771)) (node (lf 125909249589412) (lf 7453151215494289850380) (lf 125909249589412) (lf 125909249589412)) (node (lf 3211615) (lf 114359947558992) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 891802893152731172) (lf 1597573)) (node (lf 11208532105) (lf 112162266251288) (lf 11208532105) (lf 11208532105)) (node (lf 119310502125765) (lf 954873077803057216) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454227529) (lf 8781343810401557757964) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000834017446539126980612) (lf 123154362794008) (lf 891817192172601406) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 8412616103305648078876) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 9371954912317672259668) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7674539170375017906196) (lf 811059) (lf 811059))) (node (node (lf 10182981046450943836164) (lf 136351522422791) (lf 936859780147445834) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 1116992775226589238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112082825364) (lf 828744803935240200) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178761) (lf 118757994446870) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 1080973870792310856) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1144042960293183594) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862863) (lf 909828288926007304) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440955) (lf 118758262964260) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 7674701309857208188966) (lf 1409392645)) (node (lf 58827831861283) (lf 1144016568389681176) (lf 58827831861283) (lf 58827831861283)) (node (lf 50033081294923) (lf 1117015860944044096) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857655943338) (lf 738667311682322444) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1302673) (lf 954848891969896476) (lf 118760813297738) (lf 1302673)) (node (lf 132503030833297) (lf 9150638988642703196188) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192721) (lf 9150666049822886068324) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 6272631656766815633428) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632912558071889926) (lf 1116992772206690358) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1414162721943142426) (lf 119858847760448) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16577519767) (lf 738678308946083848) (lf 16577519767) (lf 16577519767)) (node (lf 3293455) (lf 7674737329858134196246) (lf 3293455) (lf 3293455))) (node (node (lf 123705863938193) (lf 1117009265149542484) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 7822320307239519846454) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025179345) (lf 882780300735184904) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211591) (lf 96767761514544) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3187075) (lf 7010555475006696325162) (lf 1105927)) (node (lf 26941055131685) (lf 1117024657037197336) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 8412670170690432434248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735727) (lf 8191147079233580695564) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957261) (lf 918828891043889196) (lf 891817186803892286) (lf 5435957261)) (node (lf 101716973740181) (lf 9150404810258172526636) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085524113) (lf 14496825461) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712122584) (lf 118759605043220) (lf 16712122584) (lf 16712122584))) (node (node (lf 87421711769747) (lf 1080966174479351866) (lf 87421711769747) (lf 87421711769747)) (node (lf 102266662387868) (lf 954875283268862028) (lf 102266662387868) (lf 102266662387868)) (node (lf 136904298930377) (lf 7305649318299359805448) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244315) (lf 118757994479642) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 1144037459715145824) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 8634085132875273601078) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442819) (lf 1071931485487693832) (lf 15772442819) (lf 15772442819)) (node (lf 3342673) (lf 891820489096872004) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13490069641) (lf 85770966892555) (lf 7674755355251759988778) (lf 13490069641)) (node (lf 3288719399) (lf 1080962877085319196) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 9371972920119112007752) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792661942320) (lf 7674755338759085572108) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1543675923) (lf 12080119819) (lf 8191291225207982391364) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 9150566939844758159404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794259) (lf 828739306377019400) (lf 1794259) (lf 1794259)) (node (lf 140204243271870) (lf 8191291198819703324692) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 156132597514260) (lf 131950724382784) (lf 156132597514260) (lf 156132597514260)) (node (lf 140200551866527) (lf 1026940573888315482) (lf 140200551866527) (lf 140200551866527)) (node (lf 122060489179290) (lf 7305676339897124077576) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195179) (lf 7674701303260138422298) (lf 3195179) (lf 3195179))) (node (node (lf 11611185285) (lf 98966515712024) (lf 11611185285) (lf 11611185285)) (node (lf 13893181639) (lf 8043681238323460374586) (lf 13893181639) (lf 13893181639)) (node (lf 7449944103) (lf 666609717644263436) (lf 7449944103) (lf 7449944103)) (node (lf 3342687) (lf 122056528953438) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 972870989006585892) (lf 286725)) (node (lf 125905692565637) (lf 98967589584920) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 9371846811632964010042) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449665575) (lf 972859992279531532) (lf 7449665575) (lf 7449665575))) (node (node (lf 352267) (lf 94567060045848) (lf 1071975469979385898) (lf 352267)) (node (lf 7449468971) (lf 9150404801462079504412) (lf 7449468971) (lf 7449468971)) (node (lf 114362968211596) (lf 9372026963314640552008) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507124760752) (lf 8781587004781436207116) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013707411) (lf 116560313245780) (lf 972888583474593862) (lf 12013707411)) (node (lf 105015777091735) (lf 9372062976718496792620) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 720657313366704136) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 1071975468502990868) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 139647305891904) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019321196298398) (lf 1026943872423198816) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69825498701915) (lf 765686710423339016) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 972888580521803802) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3391851) (lf 7010528451209908797478) (lf 1335435)) (node (lf 11879620745) (lf 128654940913688) (lf 11879620745) (lf 11879620745)) (node (lf 119311039013061) (lf 1117002666804314176) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076604459) (lf 882793497290637324) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 136348502523928) (lf 1071961177267748926) (lf 6346382602072256233604)) (node (lf 35737416605713) (lf 9150503880653881835548) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198023) (lf 9150666041026793046100) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 792721505279934484) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283269) (lf 139650057355275) (lf 1071975472529522768) (lf 117110136283269)) (node (lf 136901614297269) (lf 954865387664212026) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967054535) (lf 720660611901636616) (lf 14967054535) (lf 14967054535)) (node (lf 3326217) (lf 7010510428015306260502) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 1144024265844047944) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 7822257256844736544822) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612367) (lf 7305766411889671651336) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309887) (lf 91270203375654) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 7674737338654227218470) (lf 9463472261)) (node (lf 129205167038635) (lf 1117002666804314136) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 1144050653250650176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 7010528436916257636364) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695883) (lf 1080949681804935196) (lf 122060287705182) (lf 1695883)) (node (lf 12282405043) (lf 98967589748780) (lf 12282405043) (lf 12282405043)) (node (lf 123709085573325) (lf 9372063014101892137072) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040055) (lf 7674593213570546450452) (lf 2040055) (lf 2040055))) (node (node (lf 12282224791) (lf 102258876825611) (lf 12282224791) (lf 12282224791)) (node (lf 12550758555) (lf 136351522422848) (lf 12550758555) (lf 12550758555)) (node (lf 1108007568620961942) (lf 882793497022201864) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3162391) (lf 118757322981398) (lf 3162391) (lf 3162391))) (node (node (lf 123156108132496) (lf 1080983764853276683) (lf 123156108132496) (lf 123156108132496)) (node (lf 112713432342723) (lf 9150485880549023481910) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709958062240) (lf 891787499989942280) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457353) (lf 111063023747146) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122439) (lf 3441021) (lf 118759605223466) (lf 1122439)) (node (lf 1351106279510458380) (lf 9150359765465805717532) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 8265123239698251857992) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913600174) (lf 909828289194442764) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10805715085) (lf 1008900880973791243) (lf 8191291221909447508030) (lf 10805715085)) (node (lf 12416622741) (lf 7527172396562072010796) (lf 12416622741) (lf 12416622741)) (node (lf 8855378520966094717072) (lf 1071950177655177258) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2089087) (lf 855765300040679444) (lf 2089087) (lf 2089087))) (node (node (lf 102815008776339) (lf 109960223064128) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956091) (lf 1080976072835465292) (lf 69823350956091) (lf 69823350956091)) (node (lf 50033349713947) (lf 7231871349203642138632) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 972870988335497242) (lf 3391773) (lf 3391773))) (node (node (lf 8338730055520019054755) (lf 1117018061242564708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167502018) (lf 9150666024534118629430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604255219359170596) (lf 6124985642184786214924) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490133) (lf 118760544665670) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 972874287541518372) (lf 548875)) (node (lf 3691372583) (lf 1080958476085461016) (lf 3691372583) (lf 3691372583)) (node (lf 57729259986953) (lf 9150566947541339553850) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161893) (lf 7010456379322219577356) (lf 7584161893) (lf 7584161893))) (node (node (lf 1400971) (lf 102263909990424) (lf 891809490222497840) (lf 1400971)) (node (lf 11879702699) (lf 9371783744745506291740) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 9150593979034708475980) (lf 6376005711) (lf 6376005711)) (node (lf 958563) (lf 999876090070286348) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 123157383012448) (lf 936857581124190278) (lf 14161207443)) (node (lf 105015642841239) (lf 918834391621926966) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531287650685190164) (lf 7305577260705321746440) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3318163) (lf 738678309885607958) (lf 3318163) (lf 3318163))) (node (node (lf 10805813397) (lf 954873077803057163) (lf 10805813397) (lf 10805813397)) (node (lf 175926223028272) (lf 1144037462735044704) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 7305703361494888349704) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 8781587012478017601562) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3162479) (lf 8781442903887011250214) (lf 1597603)) (node (lf 101166882275492) (lf 837769590141796376) (lf 101166882275492) (lf 101166882275492)) (node (lf 972891882211819716) (lf 1144026463994478656) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1630361895557480490) (lf 118757994364940) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980775231620) (lf 98966516588572) (lf 118760410644548) (lf 7527046286980775231620)) (node (lf 11216124826914795126800) (lf 9150566931048665137180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 9150666044325327929434) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 891800697082265620) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 954862087049461892) (lf 100064618348598) (lf 1071978771601277022) (lf 954862087049461892)) (node (lf 1531963) (lf 1053944579466543162) (lf 1531963) (lf 1531963)) (node (lf 14564253847) (lf 7010456377123196321800) (lf 14564253847) (lf 14564253847)) (node (lf 3260685) (lf 891813891356016662) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 1117004867103031372) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 900819985864589366) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161129118) (lf 855758702970912776) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440961) (lf 891806195445710890) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 8781559997477323096102) (lf 10000375941)) (node (lf 129205167022243) (lf 1117009263874179096) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509478091) (lf 8412634141893413404744) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574767) (lf 8191120057635816423436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433759) (lf 98967590330412) (lf 130854232637544) (lf 1433759)) (node (lf 12550856883) (lf 1008905284121002028) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353743) (lf 666609718516678668) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023607) (lf 972870987932844052) (lf 2023607) (lf 2023607))) (node (node (lf 1269787) (lf 918836587893719098) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 981894682009878600) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885013) (lf 999887087334047752) (lf 16711885013) (lf 16711885013)) (node (lf 3293463) (lf 792721505682587674) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 1144034160575987723) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 8265096208204882935862) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 909801898499457032) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 12349341800) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 3359103) (lf 7305793452179133595690) (lf 1122313)) (node (lf 11611234445) (lf 900818891990171676) (lf 11611234445) (lf 11611234445)) (node (lf 1495239061920104516) (lf 9371927884122838220872) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 7453340366678639755276) (lf 1974385) (lf 1974385))) (node (node (lf 11879456905) (lf 1116987274916986924) (lf 1071975471321563198) (lf 11879456905)) (node (lf 1499191) (lf 9150485875051465343020) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 7674737328758622568468) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6862900449933387776138) (lf 119852807749643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956063) (lf 1008922876843917396) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558295504352788506) (lf 972868788104249352) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 891813891624452122) (lf 3522845) (lf 3522845))) (node (node (lf 1315075282931302404) (lf 1080992562758418538) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8412670172895966150788) (lf 954865381221597242) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369781444) (lf 7010429357724455305228) (lf 15369781444) (lf 15369781444)) (node (lf 3440987) (lf 111061412675658) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 7674701308757696561188) (lf 1138821)) (node (lf 819750800901554310) (lf 102266661453848) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 9150666026733141884986) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 972862191302819852) (lf 7584161865) (lf 7584161865))) (node (node (lf 42334217805837) (lf 112159246352408) (lf 118759067811888) (lf 42334217805837)) (node (lf 11745452199) (lf 1144000075715313692) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 9150666036628746534988) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 972859992816402452) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 128654941184106) (lf 999907975907491910) (lf 1220629)) (node (lf 135802505322647) (lf 1026920782679015478) (lf 135802505322647) (lf 135802505322647)) (node (lf 118761551708356) (lf 720658412878348296) (lf 118761551708356) (lf 118761551708356)) (node (lf 3482023) (lf 855771900197453846) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 1026930675263766600) (lf 1302559) (lf 1302559)) (node (lf 21475369008) (lf 1144039661758300260) (lf 21475369008) (lf 21475369008)) (node (lf 15101321423) (lf 855785093397463048) (lf 15101321423) (lf 15101321423)) (node (lf 3424567) (lf 8781650062872800903194) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 101166210678822) (lf 1409359877)) (node (lf 101166882259080) (lf 102258876825624) (lf 101166882259080) (lf 101166882259080)) (node (lf 972891882211819656) (lf 1144030862041055296) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 129207851638955) (lf 828752500785184780) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81605370723245044590002182) (lf 837755301926486044) (lf 118760544862278) (lf 81605370723245044590002182)) (node (lf 16174686383) (lf 8855464061865049227292) (lf 16174686383) (lf 16174686383)) (node (lf 62127843418185) (lf 9150666047623862812768) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 999887088139354132) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 954863185621057590) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371814629418) (lf 109963242963008) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577716423) (lf 7674539163777948139528) (lf 16577716423) (lf 16577716423)) (node (lf 3211535) (lf 101165136936982) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 1080980467862077524) (lf 14966841503) (lf 14966841503)) (node (lf 42336097181763) (lf 1116992771199598646) (lf 42336097181763) (lf 42336097181763)) (node (lf 193520556818512) (lf 7674728314962298044424) (lf 193520556818512) (lf 193520556818512)) (node (lf 3547567) (lf 891809493980594224) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 999890383721447462) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 1080989262411497496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314800843) (lf 9371864833728054919240) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 7010555458514021908492) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187857) (lf 837764098019508268) (lf 882809987549134910) (lf 1187857)) (node (lf 12550824083) (lf 1144013272942362668) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 999883787524096026) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161204) (lf 855785094202769428) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85231410240267290920763402) (lf 1026922978950807610) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482925) (lf 1080973873812209736) (lf 1482925) (lf 1482925)) (node (lf 123709622493385) (lf 6272631650169745866760) (lf 123709622493385) (lf 123709622493385)) (node (lf 3490073) (lf 891800697484918810) (lf 3490073) (lf 3490073))) (node (node (lf 11476967587) (lf 1080987063388209163) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342661) (lf 8265123229802647207990) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772459235) (lf 8781587002582412951560) (lf 15772459235) (lf 15772459235)) (node (lf 3490125) (lf 118760007794750) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205143287027277830) (lf 3506559) (lf 7674737340853250474026) (lf 9740205143287027277830)) (node (lf 792728653582860428) (lf 1008905283047260188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 8634103157169387765832) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 7674737324360576057356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 102266661453835) (lf 891820485338775620) (lf 14027202705)) (node (lf 65425170161703) (lf 9150503889449974857772) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698586323) (lf 6124949611188743929864) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388927) (lf 7674755343157132083220) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8043618172539877081226) (lf 125353654517824) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 1117009267901005908) (lf 105015911309471) (lf 105015911309471)) (node (lf 120410684874907) (lf 6494019600652427411464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 101165405372442) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565667) (lf 1144046255204073483) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302198343) (lf 1116994970222854202) (lf 5302198343) (lf 5302198343)) (node (lf 15369535652) (lf 7674512144379207122956) (lf 15369535652) (lf 15369535652)) (node (lf 3244383) (lf 1071971071261786192) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 972891879727824932) (lf 1204359)) (node (lf 12416589991) (lf 116560312827928) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 981894675969933376) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738633) (lf 765699906978791436) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112709673787525) (lf 125353386082328) (lf 909831590682116158) (lf 112709673787525)) (node (lf 16040452263) (lf 8855337961075482624028) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 8855464092651374805076) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 972862191839690772) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 136351522545784) (lf 999917878088810570) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 1144014372990861366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118761551593620) (lf 7305586267904576503816) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211529) (lf 999887088273571862) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 1080973871060746312) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1117024661063794800) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862815) (lf 936849886690279432) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473723) (lf 90170691747876) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 972881984257245222) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 109955995140120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 1117018059967332416) (lf 50032947060803) (lf 50032947060803)) (node (lf 129207784521898) (lf 7010510422517748121612) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1433745) (lf 981870490002604060) (lf 111063023288394) (lf 1433745)) (node (lf 16174686353) (lf 9371999917527620468764) (lf 16174686353) (lf 16174686353)) (node (lf 101553310987325458780586000) (lf 9372026978707803340900) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1040503) (lf 6493992585651732906004) (lf 1040503) (lf 1040503))) (node (node (lf 10256632915856606773254) (lf 1116992772475125814) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325107) (lf 123157382692928) (lf 12819325107) (lf 12819325107)) (node (lf 1108007568621060294) (lf 747685508200841224) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3326223) (lf 972886381230080022) (lf 3326223) (lf 3326223))) (node (node (lf 88521290514576) (lf 1144030862645379156) (lf 88521290514576) (lf 88521290514576)) (node (lf 55531042054213) (lf 8043681236124437119030) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025179297) (lf 7453376393276635529224) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227975) (lf 1071953479075741744) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 3219847) (lf 972874287944171562) (lf 73735)) (node (lf 26941055131661) (lf 1144046255204073496) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456714) (lf 8634031099575349706824) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485263) (lf 792710507210866700) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288473609) (lf 918828887084204043) (lf 8781541996272953114686) (lf 3288473609)) (node (lf 12148170917) (lf 7379535393577343860780) (lf 12148170917) (lf 12148170917)) (node (lf 132505178546321) (lf 10738376808) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712122552) (lf 101165002719252) (lf 16712122552) (lf 16712122552))) (node (node (lf 120407194837147) (lf 1116994971229945914) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 981896881033134156) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 6272640657369000624136) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277083) (lf 999887088542007322) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 1144037459110920203) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 8855464076158700388406) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 5534689831825006821388) (lf 15772442787) (lf 15772442787)) (node (lf 3375445) (lf 936856485370658884) (lf 3375445) (lf 3375445)))) (node (node (node (lf 900799099506311300) (lf 9060220939) (lf 909820590197129258) (lf 900799099506311300)) (node (lf 4228259887) (lf 1116991674104348700) (lf 4228259887) (lf 4228259887)) (node (lf 114362968260804) (lf 8855491107652069310536) (lf 114362968260804) (lf 114362968260804)) (node (lf 1657386792259289136) (lf 909804097522712588) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1812111379) (lf 12080734272) (lf 936856481612562500) (lf 1812111379)) (node (lf 105015777091763) (lf 9150593961442522431532) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 7305541231908302716936) (lf 1728707) (lf 1728707)) (node (lf 140204243140798) (lf 936830093333495828) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 156132597514252) (lf 136348502523968) (lf 156132597514252) (lf 156132597514252)) (node (lf 140200551833775) (lf 1053962171652587610) (lf 140200551833775) (lf 140200551833775)) (node (lf 120410617757850) (lf 7453250292487068925960) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244331) (lf 972881983451938842) (lf 3244331) (lf 3244331))) (node (node (lf 15369347237) (lf 819740897712504856) (lf 15369347237) (lf 15369347237)) (node (lf 13893165251) (lf 8412616119798322495546) (lf 13893165251) (lf 13893165251)) (node (lf 7986815047) (lf 8781316788803793485836) (lf 7986815047) (lf 7986815047)) (node (lf 3375457) (lf 130852622024808) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 765702103586127908) (lf 548869)) (node (lf 125906229436549) (lf 819749693805658136) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 9150503897146556252218) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986536487) (lf 720660612170072076) (lf 7986536487) (lf 7986536487))) (node (node (lf 614411) (lf 12080701464) (lf 1071950177185366058) (lf 614411)) (node (lf 4228243495) (lf 9371765730346996776988) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 9372062992111659581512) (lf 1695823) (lf 1695823)) (node (lf 132507124760752) (lf 999917873928060940) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161191059) (lf 116560313278548) (lf 8781560015069509140550) (lf 14161191059)) (node (lf 101717107859607) (lf 837769598329110582) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531287650685304900) (lf 6124985639985762959368) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3252619) (lf 999880488116797460) (lf 3252619) (lf 3252619))) (node (node (lf 10805813403) (lf 918844284475113544) (lf 10805813403) (lf 10805813403)) (node (lf 1144019321196232862) (lf 1053965470187470944) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913153249393756454942) (lf 8781415865796572561416) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 972891879056736282) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3441003) (lf 7231889380094826070054) (lf 1597579)) (node (lf 12416491657) (lf 131953475846168) (lf 12416491657) (lf 12416491657)) (node (lf 114912455598217) (lf 1144024264971190336) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545429098570) (lf 891800696545394700) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7526974222789667537028) (lf 139647037456408) (lf 891820490707484740) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 9150539909450900865052) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 9372062998708729348180) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 101165808386068) (lf 1859795) (lf 1859795))) (node (node (lf 810733704834072708) (lf 139650057461886) (lf 999913473465630800) (lf 810733704834072708)) (node (lf 16711622839) (lf 981886985428484154) (lf 16711622839) (lf 16711622839)) (node (lf 16577716441) (lf 6125012661583527231496) (lf 16577716441) (lf 16577716441)) (node (lf 3178765) (lf 6494019608349008805910) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 981896878281670732) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 8264979114614571089974) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 7453340364479616499720) (lf 140202699612319) (lf 140202699612319)) (node (lf 3350935) (lf 792727003643379754) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3506547) (lf 972886382303821862) (lf 10000343173)) (node (lf 102816082649251) (lf 1080976068271767576) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385788735498) (lf 7822338331533634011208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929871) (lf 7305676342096147333132) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 14497022056) (lf 1302663)) (node (lf 12550840499) (lf 900818893063913516) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595533) (lf 87970057986056) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130743) (lf 972868788909555732) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 102263910039610) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 139650057355328) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568218308758) (lf 891800696276959240) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211543) (lf 1071975468637208598) (lf 3211543) (lf 3211543))) (node (node (lf 123156108116112) (lf 1080983766665396314) (lf 123156108116112) (lf 123156108116112)) (node (lf 117111478853827) (lf 9371846809433940754486) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709957996704) (lf 8781541966586139164680) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162443) (lf 114361558630480) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 3473789) (lf 101166479114282) (lf 1237127)) (node (lf 1351104630041640972) (lf 819754098697355292) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 8412697192288196706376) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762365821102) (lf 936849886958714892) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879456909) (lf 1053936880133685292) (lf 936853183077679166) (lf 11879456909)) (node (lf 101716973625493) (lf 7822320301741961707564) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966672) (lf 104465953628222) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 69826975096895) (lf 7453367392674450538516) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 120407194820755) (lf 112155286831115) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356211759) (lf 1117004869854494796) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558297154224275530) (lf 7305658325498614562824) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440925) (lf 7674638252865355120666) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 1144039658738401380) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 9372026953419035902006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604253569890156580) (lf 6272559594774731063308) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3539285) (lf 108862389420102) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 792723701350400036) (lf 286739)) (node (lf 10846928735012479320070) (lf 1116987273641295896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 9150611983537613340730) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032805) (lf 7305604284502109274124) (lf 8121032805) (lf 8121032805))) (node (node (lf 1663115) (lf 9060220952) (lf 8781541988576371720240) (lf 1663115)) (node (lf 11879702695) (lf 900805692213428252) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 8855464088253328293964) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 8781650055176219508748) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 123157383045216) (lf 8781587036667273412678) (lf 12013756563)) (node (lf 100617327796375) (lf 954863188640956470) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 7674512142180183867400) (lf 119311307530437) (lf 119311307530437)) (node (lf 3350935) (lf 747685509140365334) (lf 3350935) (lf 3350935))) (node (node (lf 10805813389) (lf 954873081494143048) (lf 10805813389) (lf 10805813389)) (node (lf 21475369022) (lf 1053967669210726500) (lf 21475369022) (lf 21475369022)) (node (lf 123710025195727) (lf 7674638242969750470664) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 999917874867585050) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 855785095410728998) (lf 7158066364012550996100)) (node (lf 96768164659336) (lf 100059853537304) (lf 96768164659336) (lf 96768164659336)) (node (lf 7969930299079227113608) (lf 1008922871206674496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407411962059) (lf 999887087602483212) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647185) (lf 98966515712011) (lf 107764488405060) (lf 647185)) (node (lf 11216124835161333678096) (lf 8412724189696705167388) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040845519) (lf 9372063002007264231514) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 909815095591780372) (lf 991349) (lf 991349))) (node (node (lf 7822230220957683957892) (lf 100059853537291) (lf 130856380121192) (lf 7822230220957683957892)) (node (lf 34638576115739) (lf 1080966177230815290) (lf 34638576115739) (lf 34638576115739)) (node (lf 16577667223) (lf 7231817306008113594376) (lf 16577667223) (lf 16577667223)) (node (lf 3293453) (lf 909828289865531414) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 1008922873824018516) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 954863182198341686) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 8781505937789120135176) (lf 1843297) (lf 1843297)) (node (lf 3473729) (lf 909820593955225642) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 936839988938145830) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 1144030862041055256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410282221763) (lf 8633995070778330677320) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523735147) (lf 765688909446594572) (lf 8523735147) (lf 8523735147))) (node (node (lf 1695903) (lf 98967589584907) (lf 7305793463174249873470) (lf 1695903)) (node (lf 12282388643) (lf 1026919682630516780) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 87970326421516) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039929) (lf 828759098391920660) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 954865384912748602) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532085) (lf 1008916279774150728) (lf 1532085) (lf 1532085)) (node (lf 15101272265) (lf 87970057879560) (lf 15101272265) (lf 15101272265)) (node (lf 3326231) (lf 101165808435226) (lf 3326231) (lf 3326231))) (node (node (lf 3422871587) (lf 1026943869403299936) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182403) (lf 8855392018564662329398) (lf 125908377182403) (lf 125908377182403)) (node (lf 827491) (lf 972891877848776712) (lf 827491) (lf 827491)) (node (lf 3375437) (lf 891817190561988670) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 7453367404769078444074) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 918833290499686428) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920104460) (lf 8412724213885960978504) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913489) (lf 7674701295563557027852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940553) (lf 1144008871808172043) (lf 1071961172301643838) (lf 14026940553)) (node (lf 34638307680295) (lf 7822338316140471222316) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107603027) (lf 5682227753418909384712) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563509310) (lf 972886381095862292) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 8043492070650799079562) (lf 123154362794048) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 1026937275353432148) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 8191102041038283653128) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 909828290133966874) (lf 3227941) (lf 3227941))) (node (node (lf 1315106069256880132) (lf 1117021359777448042) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412670172896167501956) (lf 981886979388473402) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369781412) (lf 7231790286609372577804) (lf 15369781412) (lf 15369781412)) (node (lf 3473755) (lf 118761215754320) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 972881984123027492) (lf 1204357)) (node (lf 11879637157) (lf 12080119832) (lf 11879637157) (lf 11879637157)) (node (lf 12101532530700077006856) (lf 9372062984415078187066) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8121032777) (lf 8191048000041778364428) (lf 8121032777) (lf 8121032777))) (node (node (lf 80999653353768227677749252) (lf 116557292929048) (lf 1071975470382039088) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 7822320292945868685340) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 9372062994310682837068) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 675621314945531924) (lf 974899) (lf 974899))) (node (node (lf 46731190542357) (lf 131953475846155) (lf 8781650087062056714310) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 1053942380443287606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118761551708308) (lf 6124994647185017716744) (lf 118761551708308) (lf 118761551708308)) (node (lf 3514795) (lf 891800697216483350) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 1026930675532202056) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1080992565509881962) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 882806691161735176) (lf 17114603743) (lf 17114603743)) (node (lf 3359035) (lf 882795697656070180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 7305766428382346068006) (lf 2483101701)) (node (lf 1400875) (lf 1053944574500093976) (lf 1400875) (lf 1400875)) (node (lf 972891882211803272) (lf 1117012562409111616) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 130857656139978) (lf 7010501415318493364236) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1187979) (lf 85770967187484) (lf 108864000032838) (lf 1187979)) (node (lf 11879686289) (lf 9150611967044938924060) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 9372063005305799114848) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 87970863185940) (lf 8523817079) (lf 8523817079))) (node (node (lf 84022336846697872777953286) (lf 1008906381149601846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414164371814629402) (lf 112162266251328) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14966907031) (lf 972862191034384392) (lf 14966907031) (lf 14966907031)) (node (lf 3244303) (lf 7674701301061115166742) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104918) (lf 1080980468130512980) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021443) (lf 1144014369366474806) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556818512) (lf 972885280778911752) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342661) (lf 909823892490108976) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 8781650069469870669862) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 1117018059967332376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 8043735289215570313288) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 7674638245168773726220) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140957193) (lf 94567328645164) (lf 8781532989073698357310) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 7527091331768779194412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579089) (lf 104464343015486) (lf 132505178579089) (lf 132505178579089)) (node (lf 206716307144808) (lf 891813891221798932) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 85232590831888008332066826) (lf 1053944576715079738) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482909) (lf 1117002670831239240) (lf 1482909) (lf 1482909)) (node (lf 136904298930389) (lf 6493992579054663139336) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522841) (lf 909815095994433562) (lf 3522841) (lf 3522841))) (node (node (lf 12013838499) (lf 1117015861950873696) (lf 12013838499) (lf 12013838499)) (node (lf 125908377215173) (lf 8412697182392592056374) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 118756383457288) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 999903581619077182) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9731907717) (lf 3539327) (lf 891806191687614506) (lf 9731907717)) (node (lf 1433647) (lf 1026919681556774940) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 8855464086054305038408) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792662138960) (lf 972886380558991372) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7674638256168252833928) (lf 102266662117434) (lf 7674755369545411149892) (lf 7674638256168252833928)) (node (lf 11437260579116744491030) (lf 8412670155297269645356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916739) (lf 6272523563778688778248) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 972888580119150612) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1286173) (lf 131950455947328) (lf 1286173) (lf 1286173)) (node (lf 140200551866551) (lf 1144030865665278036) (lf 140200551866551) (lf 140200551866551)) (node (lf 122060489244874) (lf 828755799051681800) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309863) (lf 7305766421785276301338) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 1144050653854679160) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027628456416746422278) (lf 7527172404258653405242) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7047241799) (lf 972858892767887372) (lf 7047241799) (lf 7047241799)) (node (lf 3277151) (lf 14496825448) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 999917875538673700) (lf 1335431)) (node (lf 11879637129) (lf 119858847760408) (lf 11879637129) (lf 11879637129)) (node (lf 119311039013063) (lf 1026930672914726976) (lf 119311039013063) (lf 119311039013063)) (node (lf 66528037642313) (lf 792721504743063564) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479126669) (lf 125353654517784) (lf 936853188446388286) (lf 112710479126669)) (node (lf 16040583343) (lf 9150485866255372320796) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 9150611997831264501844) (lf 14027448519) (lf 14027448519)) (node (lf 13651122103079349665842) (lf 693635713455046676) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117110136283283) (lf 136351522422795) (lf 118760812642378) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 102266661503034) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967054547) (lf 7674521149379438624776) (lf 14967054547) (lf 14967054547)) (node (lf 3227913) (lf 87970997403670) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 1117002667811340360) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1144046258828066928) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 118759604944904) (lf 14967070927) (lf 14967070927)) (node (lf 3506491) (lf 101166211137574) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 855775195645329446) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 131948912050200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 1144039658134208576) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 7305658327697637818380) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 1008892087766876188) (lf 118761215950928) (lf 1695889)) (node (lf 1080961229026328720) (lf 9150666010240467468316) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901283135817486237712) (lf 9372063007504822370404) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 828752501322055700) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985488019) (lf 1144014369366392843) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325099) (lf 125356405981248) (lf 12819325099) (lf 12819325099)) (node (lf 999917878626533526) (lf 792721504474628104) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3195157) (lf 891795196571336726) (lf 3195157) (lf 3195157))) (node (node (lf 1008894837821505680) (lf 1026940571136852058) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042086981) (lf 8265042165009354391606) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 7674737322161552801800) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260743) (lf 104465953980478) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 3375485) (lf 792726999885283370) (lf 188423)) (node (lf 24741897609229) (lf 1144050653250650136) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058123378647646346) (lf 8855392028460266979400) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485231) (lf 8781442889593360089100) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957257) (lf 918828891312324652) (lf 972888582937722942) (lf 5435957257)) (node (lf 12148170901) (lf 9150422824656682041388) (lf 12148170901) (lf 12148170901)) (node (lf 132506252353681) (lf 792727000757698602) (lf 132506252353681) (lf 132506252353681)) (node (lf 136905708208312) (lf 7305766418486741418004) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 102814874558611) (lf 1116994971498381370) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 1008918478797406284) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 6494001586253917896712) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 87971265839130) (lf 3293467) (lf 3293467))) (node (node (lf 15235080355) (lf 1080989263955099748) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 9150611981338590085174) (lf 117111747289221) (lf 117111747289221)) (node (lf 1053967672365564066) (lf 5682263784414951669772) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3391829) (lf 118760410447940) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 136348502523915) (lf 936842187961401386) (lf 1138699)) (node (lf 7449485359) (lf 1144013271868620828) (lf 7449485359) (lf 7449485359)) (node (lf 936861435992506508) (lf 9150639012831959007304) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507191877809) (lf 8781559983183671934988) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 109963243479112) (lf 118760409989188) (lf 1812127763)) (node (lf 101717107957927) (lf 9150611975841031946284) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 7674476113383164837896) (lf 1728659) (lf 1728659)) (node (lf 140203706269886) (lf 8781587009179482718228) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1279038238836817932) (lf 136348770959424) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551833759) (lf 1080983769416859738) (lf 140200551833759) (lf 140200551833759)) (node (lf 999919527894007962) (lf 7674611221371986198536) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260715) (lf 7674728324857902694426) (lf 3260715) (lf 3260715))) (node (node (lf 12148056197) (lf 954848888546885656) (lf 12148056197) (lf 12148056197)) (node (lf 927851487757353094) (lf 8633977048683239768122) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047012391) (lf 6051207673089068548108) (lf 7047012391) (lf 7047012391)) (node (lf 3408225) (lf 7010510435711887654948) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p37849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4e15a80d28e8720bc3a1529189b21a22947c5bd0a854a361ce921ea5171ee438d483f907e4a263da87b30729480e07f81970e911f2614092028f7b1eec39bc85d0f911cce046828d01a51176047845c85770aec0694007816a1ccc39b885b10961c6c3de800707ed11860478460a50f01a414780d2a50b134c34452818332020c9404007800e01ca941c2f324214a0607f82f30e9149fe019809aa4fb1c7c3be527b8fae12fa3c8c2810f211cf639e80b4a4f302d4399885b0e3601ca937c0bb018249ba93bc33322b549d61768748a4e71ccc05a51fda3fa0aba421c86310861a7a938c05305ce049a916c05d245949be23d80a680eb017403a522d806e01ba908c05d245a1fe43bb820f001e0014908522d80ba1c8c3a6922c8f4720bc3d1526da44a1d6a90cc011016a486438147818ff21e02935c1b1063149a6149866aa473034427447c18f4e1f023d2c7a50ff21d7a90dd23901691cd639a80b4a2e70cc405a921b02a9130e05a84c322e61cca933c2930d01499692b839480e3017406b809700e21c7c395423d866208f2931c1ad24c30a441c3525f810a08f23f5c6af0fd549761b2838ca4b721c43ccc8630f314966417877e8e5f1e043fc872ea47b0224073826f2479495e42887ac8e1f1c3c3ed470b8ff21c2a369c6d310c31b8c427886310c11b5635784ef0da91c5e38b87e4a4ab13ac2d947eb8d6e1b4a3f0c8630fd51e5e3f0879690a3214c428473b8e7602d23efc8630fbd473e1c691cf0f2d454e3079152a2c70b0c1b7833690db21bc4369162a4a7128c0695251895e16b291ac0e3246947ee05d80c123f5493e03381b1060a051a3bdc0b524321dea3bcc85b0ef149362dd85428f2302d43c892028ee7212c3b9471f90961c7a922c06124891d2602f8748a49721bc3cb524981e617040e24749816a1cdc383c7070e9204f23c6c77b0f1a0ab2923c0472325491601a806e8e53217439451ffa3fe0ab28adc69f0dc6456c4205243a3aa1bba8f2c6af23c949068a1880aa41f1a7c907880aa47f46342f2523d809e029291dc85d0ef51e463c88772a4731ccc42d8726a46f036413082aca46b022402280a48e1f02d4387873ca4671cdc05a523190961ef2917c5ad0a7948b60378003026d48ae394878d90ba1e32914c08f244f1274069522590961d223c8c84b0e6d1c3638687908e8b216c3a2521780be485a911c82f0eb9488614d831c8ee3216c3b8475990ba1d623dcc85b0f71487e05a87370e0e1ef41fb521d816a486e3ac921990ba1cd20b8c08b02e1485e07f9215816a1cdc38387490271484e0808146a42304dc037874510b61c6a39fc85d0e7d483e4378840a40b0234902518b811e462a906c70d0eed482e2e892098c4e1c6638c8822a40f21c4412c8631049481614b8252a40707341075201855647fe05a91fd8f16216c39951fb809a029241dc6790e2b1c5441d51f98d6e1bb48a286d0a3ef1af48fad1d50dd94526258847c82eb022c0ba43858d6e45221c1c385019a0e0a8f9c689094619aa8f8c3d10a2947be2a686dea3db07740ef86aca3d712e42d851e98ab21b6a36ac5090fca1b5438bc71710ad479e19b869d0ad147968ea9162a3c7027c24251e1857a1a0a8efc6b90c2e1b428eec14f02f5458e35b86ee8e231c444309162a3b70a841c651d981e6070a8e1c6e30b6a470c43051d78d8e1b6a8eac86d0e331c6442fc85f0dc5474e8de87fea3a3076401751cf8e321ea28e6c8050e2e1ec41c751cb89de15a28e4c6bf0ddd1f8638c87a9071d1c4e3f0871310cb219437151c78b6247163ef91c390c61ffa8e0c38f237f1eac8dec71110c21b8a8ddc4b10d0146e635786d4908b211434f47678ece46de42987e0a36b1b0c37d51b38222043c35647558e2e1d528d8c7f1100e1e7a8d7c7dd0fd321bc3f451ad8d5a46ae014802b0bbd46a60f1829904a1469e14b824ea34b0a5412851a388a611f28d0c5b109d72144429880089c3138405f84eaa33f1afc1b482f8a33b005c01583e684d70754135824e85c30b840828126a2e30e9c8b8519b811e12941d38460a33304040934c8f991e18343078c94991f32443098c8ea32f373c2048dc0a32b02fc06781be87ff01ac1ff519380ca03ac03e47bf8f7e1d2e417874aa3230314065802ea31f1ac42f4918d8dc6203c429886483b3075c0ec86ac8a7f14fc03584a507fd462e2538460a3131b1436d518781d606940de51858d021a241499183895e034a8c0c6a10d4e15028bfc5850b6945f60758065085201f28bdc1010251071e05c80c7038507060e380bb038145e62ad86e0a2ef1b0c36f517581e20afa8b9c85b0fad45c604784a508b115162a286a30a7d45be10085f4a2db45ac29f5165811e0e848b2516b893e01ac20c839f07fd45a60d485bf094216b28b3c06501de109c03e516588ea127422c42078dc60e3443088630f5507de10381f7005d458e35786e2a2c310fc8afc56722bb1b8c3f4915b90de217a8acc29904a5455e0ed824ea2ab10fc31551538d5e1b4c2f29151909e2036431880ca29f1b8c3c3883d10cd453621f856ca297132426d80d2a2931b4c8a3c6ed228b21348a1c86f10d94506088816ea27f1abc35d86d4a27b13dc27c802ea2770a9c33e513985860d7c19a513783b60a5410a5135854e098a368c6af0da144ce25a84b91919) (ReplayFast.packedGroup 6 0x45742b5537d896216c29bdc4f50aed4de60b1937789f615e215dc5970b8d0ace15982baa6eb196c32c80d326d6137c2e353738cb6034a9b8c5490b854dbe92b838ea6db15242e2536b837606e4069536981e206f29b3c2a704c94d963c3879ca6c70a7c33253618d921bf29afc3b308f94d761ae838ea6b7492c3b15359848a18e29abc76d0dc54d562ea85eea6a7168437e5351a37611ba9a7c6530d014d36358885ea6970754128534990a2209a9a3c86123714d16041808102f94d0e42891b8a683128426f80d2a67f13bc2b6533d810e1254403533b81120394069533980a2029a1b8c33106e14cce22e84610742121297cc0f325f1362e9998d8b0516364a99bc03901ba4cd62098072a66709fc13e8daea6630424950532f8b3e4cb627d8576a65706ac084816c8f1b1b2437d476f8d5a076401785d7041104de0ce82f3026d1d0627d858d0aed060e08181a3030605b20f7c25b03961e3208dc7410ede1c140f7811aa6530d4c0525327834e0712952c5dd25494c962ef86aca6470a4415f53218d961be28b9c5970b850ea61d583a90d594276042828322e51dee042828306621dea797cf2f21394c7e95683e6a63b127c1ff531b831a06f298cc4f30a294c5e32c86f8a62b13bc2b353138d421b7273fc48f1cfd4c4638d848d100d4c3e03381b101a54c362df81c4a6171b242cb86fca61306cc0a353078cba1be2982c5d50bd94c0e329863aa60319fc15f52df85020734042806124661cec3b9878125bd4bfe3a6920d0f9147f603391fca5fb118c04c52fb81a2138a97cc5bf03854bde0da8380a5eb0cc40cc8154a5e70a440da921aa30706d48c152f18a9613cc8f852ef8caa034a976c05707cd4aae0d8806725554b8e95683ea862b12bc971430d862a0c343565183853e460a975c5d50c7907be1db81eea5c71bdc97152e985da0e02958c25d25614b9e925885ea5cb00b41f4527b900e49ea34fc7a10d3d4b8e14f8668a5c300a410452cfa59e0e0296fc20f04820bb495d52dd834e07140de835306ae0e0c1c0832b053e1b0c37c85bd0db54b6e95d8240a5b3076410452d78e3e01ca96ac4ad25a70e7c1ff52d187060e0436492cf853e1be2966c6c90df14b2e0d89212a593065c07f8138a58f0a7c962c4ad01a54b0e26886888f1b09e43c6823ea5831bdc14f8388a57f46342f352bd8fd2159a95dc32d07014ae638f806ea56f03a423d80a8a56b0e7c1f552b3a37a1e4a93ed27d00dd4ac604b872f047d4abe3d9838ea55b0e941d186aca547063c0de529587020e0c14f92818d9249fe2cb86f88efb1c6c3a2813883db07b43b7877c863f05e418f5273900a16c2544c0f309c521be236886b8faa2122434d2250279219e080927090c71df43b987c890bb013c0c792a290b70cc47ab48538d9a0c623aec18f01490c7e07e875c862f0c5c352831e909703fc09e484581022a223aec2830eb908f6042823c907b0a1c9404071810201c2419c06b252920c6040927e80e70174039406f80ba01ba2f3c6b10bcd05560418154841f0184107409b8102026a11fc085047d055e041815682b3020c0ac40978102025a222c08708890fde03183f6827b017c09e413980be04e209dc05f027504de02f81368887021c221409981020262417c4b708d91436359850c8a171acc28545098d661422120c0850481111e04384468daf1abc36b45078d66141a2f4c6b10bd1178e35885e28bcb1ac42f2482d90a621123e1c8530f851e5642987948ea7214c3a9480f90a6203a3e8c8630fa11e1643187848ecb218c3b2470590961c123b7c84b0edd1d064258740900f216c93947c790b620b23dac85b0f8d1ece3da87b28f431ed43d047898f6a1e223b6c7b50ed91d5e3da8756900b201c40247f1900e1fc23f2c8070fc91f5640387d48ed7201c3b54829907a20a240dc83d10351f4e41e87d28f8b20f43e24811907a2042384c86f0e11208e4378822902f21bc40b47a78f4e20ca410c7a710411fee3d387fa8fb71e9c3ed47b78f4e1eda3fcc7f910611fde41787f68e07217438146e390d61b8a424c8690dc5211e43386e28d3f212434f4841908e1a7a384c8410d3d004638480108e0b1c1400847038e0600423e4c0610f9149be028926ea3df1b148f751a9811a46a28d2c08d2349469e04691a685c3014c170426b811a09aa22cc08f08b102b604480ac81530224054445b811e116a22fc08f08bd0856034821484af023412b424f811a093a128c08d04a1094e0468252a2af02348ab4255811a09520a3c067028d01f6032807c814f022405340a581120292055c08901554506045914082df022c0b7416d811605b20b9c08b02e545f6025917ca26f01a489b52ab853e494a954c6c122b54a9e0d2921380ce484a952c5db005d1e1e41e8786a48b037492252a381ca022413980a4a543019c0d28146a53f154c8c4529d9c5205e4757475d810a0664198875d02a91c1e0418199066203fc0308287039a0bcc12087070ef91d763ae8240a53716b492cc4fb0af940c632986fe8ebb49643ae4f2fa0620bcc79747cd8f4e1f323bbc4d108f91c2e008870b0eed4a6601583eca3fb0694069477b8ef609028acc08d22b1459e0259166816b02d433991fca52f15948ad47398e7202d294ac0f5093e034a90dc0f50942034a544d21b01352a0654083691511)) (q (ReplayFast.packedGroup 6 0x1940358d471a9e01a42ff8d3caa4b0e540f382a1045d548e0c9835302e954862068f42920b2414443551f8d861b72a8ec06900ce0b1418e551b8d4e1aac0f252d784ae0d4412847cb81ae124c2b1839b08d2110c96b87ca8fb34b5c3ec5519808a038c03e5517a3220ffa3afc4ad07fd1cbe37b866a8e5b0e8422c45718d961bea11ec57102e9025e198825d012e0554001800f0e5d025e3af92230f021cb411e8005012d54562b181588e5f09e4397484b832e212aa89c4fd075e1ab2a88c19d0279543e225932eaa1b0f8c02985f2aa174dbc36b5509831204c2a83c54f0b863a148a55363a6c64a02a82c4a90c5e0ebc22d55038b2e15242e184f30a7a45ac28a5501a6d6171aa7cd4f90f3d1fbe41487eea9ff053419b54fd944629dc08b8b6e920b22b408b8904a9f7213c40685e2a9f31fc42b454f78d861b6aa7ac4f329e71b3435646df864e1b7a8f8c55923e153c62e885e2a9df13ec2bb93e10a8d53b61dd861d0bc54ffe2c293ff0d321a5431392070dd54ffe2c293ff10d553ae2298482a7ab17bc2f6805727a953a604a94e7908e1f4c23954e58d9a14f29eec5d127ba189aa71c02f227a145c08e81bc90d716142b3482f90d620baa70c6430ba6189aa6fc3c907b600ba94cc017253153761b4838ea9b701440564839901e20e2a6cc5810b69535e047808d0c9e18ec4ab54d58d82174c8ad54d384c2390aa68c6c50db9533e2e786b122b553363538546a997154c37054c9811e022c2bd54c78502201aa62d1d30b65530e2a886e0a9831a9c2f754bf899e172aa5ed1430dd952ee1df85e2908321043f28506a9731abc9a354b786ba4c2a7a4cea3291e0cc47a454b58aaa1452a59c1fd04e9402e2a493ae887b10ec21e9218870b1abc1b783849e93022c7a4948e9cab097c12d8e549c6f38dc12e900aa963023c04484d30901526e047808b0b2215ea751c08d293652c40bc8ea2a96302240468e1ca95f1abc9c4c84910ca1f949c454ad887e159aa55c4ef0a11528e047808b294552a64588889022e241aa53d47f139552962e88239087e18b2a51c4f50af93d267a482f31e1152860608023028d3d260458f48a93f211c38a86768f3b20a43ce483b9076211aa4ec8471022178aa4dc08d01163d2aa4cc8290c5126161b78984a92f174c11c87198e3218a2a4ac08f0116524e27d85a10afd5246047808d2605523e044808b291b52247a8548b9dc605e473854899d5205e4711548789de52168ae8568a907022c7a7548189d21202a3fc08f01164962a3ec36523c951ee1af91c0a8f3190431d5477811e0224240547589de4e4e9c98864a8e71c4c28354718cf646f441b546f8b2e1712a36c6af0da538b60bc8e2ca8d715942e6915aa8d3014405454678c9e47daa32c23910be492c19a546383c2078c35654618fc2517e3ff85b28e77021413c873aa8bb4f641ac80a6a8b74ddc2305459810e124c4035457850e0684919545581b233c2a29c1ad069205b2a28c6bd0dd9513e078944d834e034aa25c0f10352034aa24c28d04d2511e0ea824ea88b012403e54438c26185c3078c7690db21b4426544186ae06f2a1fc3f9005d3a160338e84a87b17442f3543b88ce11946f754398d5e50de430913ea86b0a9c10354338cf250c638a8854a85f4dbc89f542d838a50ae362941ca8531af49214e8580d6151273fc4ad0df10bee07980e51be90bde17b869705f539ee73f8e85092a39eaa13c3ab07fd509631281eea847119c04c54218ac6110a397c25d0e5d39fe2448e7ea823014c096472f812e1cbc92f527f8d4a069c176927f05da069c0e280bd2821507e0cb80ff02a949fe93f82c7065650762a886daa8370a441c052fd81ae00cc97c85bf09c605dc97e54198c4a1942a0bc08d052e034aa0ac0dd00dd504e087834702ea16841c15411867a0e02a07c10f02e95036381871ca8171eac1c7521580be4852a04c25d039a497aa03c057005d50160e5825f24bd49fe1c08383053e49fa11fc2790396096c11f5403813648ac15653e1894a4f82a00c1ad06920a5c1c053ff8fe221d43f788290c8a189c34986eaa7fb15242a783e6a7f7039c05453f98472191483553f7a2861baa9fac5cf0bc94fce2d9880510e94fc68db8872a7df1b1c36e53ed8d6e1b52098c10302d904ae098801702554fae1e985eca7d31d943ff53e786ca1b8c3d08338a7cb13d428a53e381d2139a9f0c3a707fd4f7e3598846a7bb178c407882687df1c4c28643e587ca006c1f753db908e1c5433e53d981d202a29ebc05108f24f561d083e6a7a71b6c9e8c6a10bdd4f3e35485f2a79b16142d953cb89ea145a9e4c86b08e14f1e388884f27214f163ef880d0bc61a6428353c389ea146a9e0c36506714efe32086eaa77b0f7428d462b90be208c31553bb8d9a151a9dcc6cd063514662798518a76f13642e553b5908e20a431653b38d4e17bc2f6805707460f9a9d8c1f3005d4ebe2798516a75b0b1417553ab87ba17ca9d4c5810af14e9e8db879aa74b175431b53a388a615da9d0c5d70bd94e7e3ff85b0a73b0f5c2f6539b8bb200ba9ccc5850ad54e5e3f2885723714e563f69393a36e142219dc69d06754e4635b91b8a71f0a5c1c3538d909e46e29c5c7ff10021f7c9c4c8510a121a548dc53878d26178a9c2c3b30bc54e0e090851aa70317642eb802ea6ff) (q (ReplayFast.packedGroup 6 0x1ac7f3557ba5fe104c2088d132b3d55e6130809aa5ff344c303806b25fe55a6878841521e94bfe03586071a26562403586071a26561c2e08fda9a27103420584070c0e43f4ac384070c0e1034ac189098b823f823a9c7fb0e9d181e20089092b0e1d4c289801d002604b4173802107d6181c2c095688ea71d4cac38d1325fe55e42068efd0b823adaabcc0651a1e170468252ff8ea65604032806925fe341a689c75300ca102c2048d128e1f1c3c260475380d601943a995791dda565c68655799212561c30385810802008400e80130a260fac09682e72ad342c42f75509847244e2858c06b00ce1a9c35085469edb19246edc36928a11d4eac38ddb0ea601ac2e08eac9dbb0d4c0b74ddbab0e01ac3a9957a92131004303806b0042004c6ed956907ce0fac23a8edd1dae5424032806b216216040348f6d0af6158c118820112113b7676e80651b42019403485ff1ac13b76ac387531db955a6032958700d6144cabc8d089bb70194ab495991bb63672accd56908165542ab4c06500d63664ab490b2ab2b1aac35285468e2f1c5c28355878c0e56162c08e84a42b037413d8807242a1c6c001806eaaff01ac032959b2b293bc6203840d21fd1cbe00e801306aa55fa303d5852b32102c77886070e5e567485f95870b95567677886070e5e5614acc959d081a3fdaacec5bf2b0e4312acdc40d0816448aaccc72f2b0a01ac88486070e5e566403585bf1fc956660359110ab0b1cbcac2806b00ca56568cb8dd690db21b43f55587803a004c172818d024d5616303872f1d0a01942df8d4a9b6f36dc6e0557f86b2049a6edc40d21851cbe778872f0c0d276e7ed840b1fb91d4e28995348e5f1524a9a46079de21d4c898957f0c0e1cbc20389d70c2e1004ab295848e5f1d4cabf913113ae185c3038ef10802032c05c806900ca56646d08dd91ae236ec28f86050806376c6e9872f09d126be6d084051b2d181eabf8753135e561c206806920a644c44eb86070c0a1b44a9d884d27ee276a6dbcdb7080a375a4d7c9af2b0f55fc03480651ada17fc6eb49af8ea644c44eb957f080e10344d795950dad55fe03580652afe561cacd8dc121e743cc2099112ab3744c4200855cab0f3bc4acd95872b39567e035910cab3b1d4c89889d700d6019430b8dc4ab3755fc98c559988025592abfc75322621004abf855d2262275c0358617222555fe3a98ef12262275cabf806b0a260f744e7861d222555fe20080cb0172138c010801307ce144c03580651b824426884841522253bc603580652afe34347788eed2b2f10547795595909e1f7c2864ef1aafe1d4c778559389e6146a778c06b1de23bcc77785bb2262185c4eb557fab26102c2068f031dfa3c1c2dd957e83a350ac89841cf83a2073c384559380ca01a4683806b1a1a4bfe2ff8d128ea716bc3a9489580d201ac0328d6700ce3474064801d0026007c172812706560d4c1ac818905da093c6988d7b25fe212a3a9d57d112a44c43a95591880a36d2397d13101960324035806900ce019400e8013003e19fc172812706b25574366822f0a8e08242f686a90baa1cbc19047538b6e200442887530296563e8ef88a4ab1b41546a7558b8d4e1a842a15283850e4a0aac3d58b080244c4ab29587080e5612ac5c40108261034035958aaafb55f4200806b2b06561c209958bab1641547f2558ba26201acab29589a0aa3f6aac3c06b20aa3f9aac1c407081a560cac2d0551fc1560e206957d080244c4ab290551fed55f6abe9581881a55fe82a8eb6aafb01acabdd0551d5955e676b8edd881a3b72abbd0b5081a431aabad5750826101c85b5575a14e10348575509818e007400981892a120d3c0975569882a42daaa0cf5502f2389a44ad567082255a4200913100d6225482a95412aca3f6a44ac8952ace1054ab4806b00ce55d40a48f3eaaeb55a4ab3841500d63bcaab9c06b00ce3c5c0a48eacaae31744a7d86d6912b559c20884152ad212cc200913100d6229444a86d7109e2034aa3957111394ef627993bcaae3444c87a83dd0ab955be35b86eaaadb17342f1556b88a618daab4c40b2acf4154aa455658a261572ab1c6b7268d55863599558aabf0e742215217832e485aa9dc6c92a755576172832aaab71abcaacc8610dad555e6828cf199e205e46925555818e02e40e29536aaa73c7c78b85ff1e1d553606380b9038a5532aa8c06b00ca36642048da0aa9b5534aa4554f864e4fba8e2d1c50a19348e035806700ca348c2048d1caa9b01ac20a954b88163f9aaa4c06b00ca353c2048d46aa8f173c2f155458e361ee41fb5543881610246ec554180d6102c7f2553fa45a1c6c1068806aa7b01ac0328434a2631b1489886daaa53032c063806b00ce54a42d6553b80d6019c2798542aa5313ec2a15131aa52153482a91312a7354d4a9bc0672a4e01946a05535803a004c82b55279d4e05247895131aa52154c82a806b00ce549c89881491e2e3c7c206832911fd44c62a69055226201ac03495339d5a3a842ff8eb6aa4f4154a935131803a004c172812ca22f0524798505782520d5c0964d4d80ca353282ac0c701720712824d11720aa41242fc9056a22f44c488a85fb222d44c62ff8605226154c69fb87fca4e749cc3775529aa525342939d27310e954be1b491c92a5b0e34a95c7b310ed54a61948886aa4f) (ReplayFast.packedGroup 6 0xf9cab3846301b60204204848b0192031c05c806900ca016c00f95491ae216f4aa1819f037a05dc1ac83530132093c39394c71b0936ae8e985b89b130cfc1354d2ba4be1e0439d4d1b85da500244cc51f0d591c5e2778716876b071cabf8d1b0c0e0ed40a481c7080e00d407d811500d2016c6c488792b0a34ac80585970b1a225c45388990d6613bc28387dd0fd2159c2b4839d032e04e43a387030d7a073c7d14d899f32346a695c1c7081a44aa68dcd1b076a181c0a491311149346e68d8607076a052444d4d1b838e0ed4206840b19b31b5c4d7c9af10ad1e46033806b0a8a032c0638790935f20142dc4791a79654ec2d6477d872a16e4222c8050f610ed60e380650c0e352c1da8dcf018e02e40de8177091601a40328d6d01f60324063805b003e063c0c3835906a6340469b824f0102036c0cb8d810502427490192e91b550ed67cc9054826f181c0328137076a11140a48d9e888b0ed40338f32876b181c08a81372a6e01940e38067076a346c2058f3f222d0ed603281370c0e052408a95371e7e111209bc065076a04dc222d5511b3904de03283b5038e26bc303806500ce0ed468d80fb00d235840e3879119f600ec66c846308ea366c248839d1a8211143a381370efa36540cb95351a551116040806900ca3584064805b003e1cdc39487031a2611140e48d770c463564128825904d2026c06c8d888efb0ed4032860700ce1df468d4cd98c0e045420080cb0172008400984e320160f9a3c8c0b9002611eca2e43b5838e100406580b900d6102c20683b501ae55d4abb90c31cd63f3423d85c109c50ed6303803500de071c206840b0c0e00d420080cb019202e4035806900ce016c00f871b0e3a1ed439495752aee40d479a90c3076a170407d84e308c611d423d90bd1cd612441ce84450136344c311825904a2419a1dac791076a3f223c8c1c708163f1a3bec0fb02710ed603381c708161df444d8f13076a160489891a12b1d1df603385bb1e260ed6303871b0e8a03ec7e5819f0271071e03587910efa55d466c87910c0e019c035877d1e5a05241da80350802032c05c90b7082a42cc2e084e308c611ec73180d700de1c74394809902ee071a66cc79100d655dc3bec3b50f22181c0358dc10efa422c3be9019076a181c3c88e7700d602e40098cd928ba442273bcf3d022a100403591091cee412c0a480dd0196031c05c806b00d2016c823910504f6491438d871d0e524bf480d9110a0970084009847522ca4f2c1f3501b833e516279ec06b00ce3cf23bec6070f220ed479f8dc100d601a480d814901f621e482a85bd209610548229089221649140cf877ca0970524035806900b6412c886908d222a09ec06f9245033e4c4280dc06b00ce4ae280cc3b50f2201ac8798f3f1c4d3ed615383949f3316fc7424f3f8b824152713d5690822104c8864dc180d6045420080210026389c6e090f307ce0fa428b86a71ceb088c2f74e27818e02e46e081bd06b201ac88480c901720afc26990549b831cfc03580c9018e02e4033801f20aa06f42e0835306b2093c1118e27082a3cec80c8e751b8241d2713c06b00ce3cfc80d90771cf237060a4825f11093366884847b21e51cfe06380b925450ed63c8860700d63f0c66c8fb5076a09c403580b9002602a4ac18fe6876b01ac0338f1701f601a47d081152ae600d4200805b0042004c713808101ae49f46e0872b0132118c1118f99245a072438e87030e7e0ed408c8fdb0a0a0f9a6e0c06b1c4e035c08a95731b8149f60358e2701ae019c78b80691f420454ab9803502ee550493e8fcf033a4a0a93ec01d018e05b4196806b28a63eb493e825f04463e6293ec06900d63e840e6828101ae49f492f4cd98c0e01ac0338f1701f601a47d081150f2255cc063801d248a09ec38d87790e8a04dc7e7958102ee3364713954128a605b47d6832d28113366303879100d656040bb80671e2e03ec08a957300d23e84922871b0e8a04dc391870d04f6037405c8013014a0964155838f0f663362ac1c41508263f8c23d8fda99b301ac66c86e2ab0301ac0338f1701f60454ab980691f42491438e873f0e52037401a840102321414ac08fe32b063f6c2098fe6ab0701ac010801307ce118c23d80991c4d560603584151fcd4ae679d84151e7d370601a92b88f2301ac03286071b321e446a34d13810a07343814791a0aa01ac0328dc10b82019c68e85bd1b86067c6898dbf091a56041ab832b05da1e42ac0c0c7017206f2a9ac0c7003a061c1a0816c8f2301a403580651ace032406380b900b6007c0de818f06a60d6467e824f0102036c3c88d7a9a2701940358dbf0b7a370c24680691ace100406480c70172016c0108013003e155cac483e708c606f40bb818f06a60d6467e824f010200ec06d80991af6531c39348958d4e146a303c06b00ca561c3038d132b065604ac68d0d2a6a153444a558d80ca563482a8d44ab1b0194202958cab33564c2ae55819a26181c03580652b01565e6a28d490806351aac4c06b00ca5644ac48db0ab2355f46dd84031ba5560e68986072b0e01ac03295831b62351c2e095899b7e103c6e2558380ca560c6a285c12afa36eaac1c065080a560c2e08d4eab07101420180651ba556064d78d98aafb1024ac8557b880636ea97fd4310ced344e97f84131a26561cabd957d0b82)))) (q (q (ReplayFast.packedGroup 6 0x50dc58e545da78a5172b10cb612c3f193c905561d875e177ab0dc45b2c331274944c4a90d0120ae944882aac2f56a422d538ba71616e2b0ac14d26ed55d624e9574ac27140c0b58578ac23127422d560f89621a22b06c3772c171b2c37e56099d563ab42028eb6ac0f12cc6d556058c3a522aad7d5af1735580e1d384a508b558065c992e9173157fe254866aabfb4abc43b55fb8c82482aafcd57d170157de2e8923eabeb0a7c34355f3812205f2af8cb4729162d12af7c475093a145427b84f508c157b636486acabd7023c89e85150a2e0e84af4c11d005d1d963b28180abcf118424e8484a117023c0178127211557960678388a7070f7c9c155e38d5e1ac45c9418383061712aebc3d12bae040c28d55e1897216e2aefc35f285d577600f899e92cb007c4b255db86d250ba4ccc01f1331575e1e895d6abb31d9428d811502f5575e093851aabab033c0a355d3805200ac12b80d108c156ee06680cf2b75574614b95cf835a0e1aae6c44507294e7e3f0939eab9700ac00d812cab870084ae155c989fa00baae3c2a10729499693291b8ab8b134c2e155c381961182ae0c3af08c156fe1598686a0ef1b1429e462da0ee1a34347862d0fde15b283bc85f276a1fa483b55bd88c256a61d795a8a8270a34a0955bb84ae00b4230524596d649145b84f3d8d723cf4a7055b98c2654d6ac8953510e556de30986d6ab6b0ecca2b55b38c3e1b42ad8c1ab021205baad7c369162d56b69b791b8ab5703cc27455a9874217b2922d24516ed556630c9558ab4f12a4ad2d51308c1568e35d946cab4313fcacfc1010a8d56769ab8180ab37173c306949ca2bb457443555918d7a1924375524596e649145b6558f842a08c2ac6c6c50d59562659a8369161521ae277886aab0f00bc16a958589fe1ab2ac1c6c3262d348e2ae853c9a3f347c691558189fe050c9dd557f99661614655557d8b0a531293dc0e124f555e692b86d0aaef134c999557589521a1aab9c0cd038913ae27586d6aad30d9460755678c9231f2aa8c4b10d0d5536064802eaa934abc3f3553787aa1212a90c4d12a4154d642887eaaa430f4c21855158d5e1acc5ba55038c925142a7dc1a301a5535e1f08484a98f1904341548ba37a517642787eaa8b34d5c0bd48ff803e23faa2bc1fd0be951560fe85eea8a7213c368544f85321a12a21c76702f5262e00f898aa82b12e46d5541385321a0aa04c5b927d34fa40bd53ff83b60a5412b53d18d861bf2990d3d10df94c4615c8688a5fb126c42252f9a4b61bb2974c6b1257317449da409784fa025a3e5c0370f954ac63579356a5470364958509d833242723bdc1990ef5395630781c69c6f395471b528380c2515a93ec1b528250dc614183709e7f1aa479f4d858962361201ec03d2af1344e0308d12a1e71034abe4ef19de243ca922c64527fd48b60cd9514a4071904a6b51d38522513a038c03300e11c0e0d787028f23402c3c851a98d92540a8d2c0dd28a9465e30693f4a2f70a7410a515786d247228a7c1b525814516074945ca22f06a497c483181ae20c211ec1af0479362614b8d88a22318c48d45109852a455a133d14f04cd44160278208a11b117422d84f521170e8428d50778d3215b283ac54b2631412e2e993b4a08f12dc2d8501ba6ae05f280cc16311353f2e8a782649f3316347a1c54f0b853cfe1a6835123511d76072875c9e7b4d248dc4f2d8d560c72767c4a9053218cc3324ebf895e06d437b85ac9cef16849bb4e6380a604ba716c3bf28793706a458f7c949738b47ad4a4794aa291c1df8a4a9b0b102c7134d718c92190c6404d1f9a3e465a691cdd71a3f566c8844d09a88631e211ec1110479340e0e48287041d229e023917a913713d42bc4897835e04c2443c0db091e211243cc1db234921b6088857502e91f161c3932107011c0e25385730b59198e084924e8cc3176c22886368c0f00d4a0a458782020c040a3456183620e22261c1d304290fd633080d10cc50fce7678d09044a3afa1dac27d01c219d426141cf80a2029208dc0410235071e35c85cf29f61b4200fc067038e007c0e783b5081a3d121dac06700ca34820e7c1cf20aa019c032801f038e3454033840b081a3d0c20680671e7e3c7a0e7c01f038e073c1da840d0b82019c78f43b5839e17040338065003e34520e7c067003e01940e78d231a3d073e0e3801f00ce102ca90401f838e073c203840b081a007c87e83b51e7e073c0e3840d080e007c7f041cf803e0ed40e380652b2212c40e7413789de141a00fc01f076a071c30381370292073e0348065039e17fc6b58f3f1a79073e0328dd31e7e353a09bc3b5026e154489841398ffe16e209bc879003e10041d983b50c0e03ec0e3802100262294357888707ce157444b86b92372213c42a884d0fbe1f146b888a7026e0fcc1fa8617082e00d409c819f033a21b209cc5af00d2016c09c87470e9e1fec381889b1e7e11d42dd8fa51ff63fb40e785610b0d226e035806900ce413c7f981cf0b7a13b42a341378042004c200888707d61a8409b85ee910f007c681889b135e563a09bc13705c6221a6b8c06b00ce1b242cb854709da141a681cd710c0d1cfe37591452371007e00f81c71b0a071c204840b00ca1cfc6814d858816552200fd54d0c0e071c1da801f1ae30454805401f8076100420580210026) (q (ReplayFast.packedGroup 6 0x10e41ee851b022a29f42e9817b0ed220a4b10862717421904b1f562d8bb207cc2f755f1a76257c404983dd09ea146c08a90190af2575c357814d10ca2124428876b02f6477c53656018d7246e2af8d61b276150f62ec81f50bdd4ec6049901906a213d42bc93b1029a10e4a1e8ad2a9e3134ca7885c6a87b29f45c995e310ca2124b00880f0ed605ec0be811504be146c1d9943ca9e3596c0de53b18126406421c93b114ee1abc42f88232c42554453f960d14cd4ec61a88093203213d42bc8439276253c4aeb8b35167e1874357920b0c8258fcaf855d787a2575c268851b2c53013424254f18d5e13d42bc8169203210e4432885129e258a490586412c7e58b4269868726d2171ab16d391171958a65c284d326e153c635788490ed62194407885109ea15e40a6843902f6045428d83b307a258a490594f10c82597430e963f16b158a68ef8b50a7631abc0a68865109221443b5817d2c4e4ec2b0fd61f08b600b4010801b2115587e05f849d037a171a9d8cb61012a2b3a8aec38f2a56472219ec4f500ae014c28d4093867a024c5b84abd85420da410340938126599419e8abd2cce024cb0c8b6f0d621b3c21c93b12c5245729d8c6b10872587c5bb52078c9e58849039450a6930b341a646d38d721b4a55ec0932aee0cf45ba809308722af49a4966516dd4d262e9962d2c4d2af6049833d16d62db45bb8585087221aeb1092072cd50cf6049966510d6024c55e86c327a2560c23083ad075e0cf43564abd90d6583455e8b8f1732554458b4abd957a024cb324abd90d62af436186f90c821b3c35984392761457623083a12b86023c37f837906f6034c26b868701ce121255ec86b0d6610e4b15960d08722e4c58a85d30d921be43209349227d2ac6412862695571acc8de4aa9a31a53c2435c0932aee024c554886b08722af41a986b3156245745554abd86a62af2b37c3bf077a313aabbc3512aed591e1df9472955f0ef42834aa990d6024c1a896652aee10e41a98aa92c8e29aa554c6b3155e2ae48ae8aa8ab8f1274ae3566d80ae0faab35c64f2cd31af4375563589de51ca435c0932cca21aaabbd6192aee571e269845c90d7571c049835110d555deb0c957708b921ae359843916fa2e6cb1a885f0fd221ac5c384d32aef171cb0c84612cd255dab33c0932ccd598e3748206ac93045c51555ffa4ce57faae3c0930d6610e443291b72cca598c90595c72c9159a600d875caccf586422e5665ab525864230566382ee2dec27794fd0a1158aeb15920aac47588c409566182d20dec2bc86a30df94d269a48626812759840494817902e2132b30c6c92cbf39dcb2cc3410df9454e2e786b922a558fe37f86f90d460d042bc56298c824ec2a90c2bd0d114ec6905963ea73744fcb1447d58c222e4a049c0932cb24de453840938faa596404783510126584ca90898b089e46ec9cd84750bda1a9c35486a104061dba9cdc98b237605dc344923d276212128ddc5f50bde0f849cd47d5acb2024c8dd84d308722ce45b887d516dd46eeb2c84392375594e2589652a3772dc45b78b6d0d62482c32091baacbb190442488050dc61ecc2dc94c509621ba48ed8684a4cf499c344565986a6596453f835314f21acc21c963aaa430d4ca9056598126596426985c702ee596c9bb81690379596e0788688acb3024c359844b0872596cb2c963b170d5966359844b2cb1596e3598b8d2cb336ac25892698d0249a4344552187a6134424285ed246a1aa4a90806b2cb14ec61f093b0acb30f4c24285ed0bea1a9c350804f0edd595e06681bc8fab17443ea54738d6651cab2ac2bd01a5594e1ca82a10d111f5634086890c820a843ea565189a6171ab27c7e70eae052ab26c2a1040d592e355834cab8f1accae35293857a4a4ab24c64f168d591e359920b2b8f1b8c32087b32b8e1a0ab22c4d10d01590e2698680a413193c5c651bba37636aa415c6c30df107b63209208812707b4b0d80932c1a10e45b88b6f161e1ac4aa8882b16e9554636086b10da7183c369409381261acc1a9843914de29e4aa88a76812707b41a88092ac8319043405639812a0602049c439012658d2afdd29f16a5024eb06832d0872024c35995fb2c7258fe5c985d3108e1b0c41486f90c82189aafdcb6716c220ae36195fb0df1024e35991bd109e20ac049913f162920aeb138b608fab20ac31341ed86a607b453881ed16e2586c0f683510fa958f63208686a6a3013c05647d588722b2c5ad8b6f012a1ac490588490c821f549a841ed86a607b4359843914fe58ec53c41ed86a207b421c961b2c6958ee42388292c4158e6359955083db07b4b0dd5a92c3558862e9864f0c4d55461df884924161f54320955088e302542385551a37611b295cc21d0d05024e3598093257107b61a881ec88df136434041ed887211bc19695512c42024e1df86b31092219490587d5101e0a142388e2d012a024c0e581ed2809588621c86b32c422da2aa8c6b316c22b3c04a86e30eda58540be446f8d664ae431586e310922d8456786410f121f5404a826508de0a84aa856378542583aa09d41304a1099e04a8266ac6b1acc5688b8f16c60efc9e4c095279158ce5688b632037025480d56318c820a84341562f86d24702b16c84f104a189cb15c641259958a658a96278c1e1b5ab12d5631735588e3f2850ca86f) (ReplayFast.packedGroup 6 0x4d1abb0c2cf2ec15cc603480c92e614ade02892b686030c04356576b8a5e148c3565769817a02fc33557678b32171abb2c4a309c55d8e36683e7073e348abb0c2d1005d5d7e25084e2a28f1adc8a3575da10643ac1988f90aeb712bc94d80cd0cd51cfe35b873ea42b018490a57598d2a141ababcbf506de2ed2baac4b30b715d4618c975106395d4e0b0857c86730d94377925b06715d460d88386ae9f193c609574d8d9a13fc16886acae9744f4017811d0a2d30e661c8c3aae93302460383b918055cd664383b9194d30b66138c2d077230d261cd7412e691c5e6228c27186a30e438b91de94770d7c51d574780aa0f9c09682c525592fb65f6836f175d5d161b4836517555d0e0a293baae8330dc2c28c3aae7f041408386acae7b02fc06781c4ae7705d40c940719bae01c47445739838a064ab9bc5d528a95cd66158c3718665ab4612477b839a1deab99c3652a055cc603380c7070e0c5ab97c5030af15cb62cc81450a8d5cae584836f163d2d965b284b316a95ca6009802100ca01ac1f68432ae4f12c4a385725854e5c8e35895d688931204999844923155c862a193090a792f9e35b86bb17cd236600f88d8ae3f02f405d8388ae3b1744313571b84665114116571985220e229a1d34310c95c5e1b4838cae2b1ac4aac5705877e5c12b89c54f297d5c462a793b6ae1f54ac37655fd86d257f46ed570d86d25c2e8ea9502ae130da4a1a5707a3aa376ab82c3bd18a55c0e1df970286f30de432d86faae070ef4624514da6ea1be226ac60d0c8657da262c4d5098a034a3f7c7ef22995756b5995d4ae031ac4a6256ff8c4e1fbc2b5477787a21ddab7ec3cb0a355bee30793f4ad2b1604b4a56f98b025312b7bc54b275d5bd61ae91c0ade707c40ff802eade3134424247858f0a1eaab6bc5852dad1ed63da8726a687203c9a186930bc95bbe2d486f8abef1ac48de885f2bee20dc411867904b65b4a695c2791a555bb6070867304fe47faa5ec2bd09ba1a1295ec3bf077a312a405d2bd101520d6a5e8834add74a7c5a756e98d6250d2b73c58124855b964078800adc715349d753f3a7e61bba970c05325c15b86362854d0db55b7e25b8daaadbb0d74a1a56dba37a1eac7da5531aa6216cab6cd6d510e15b5e3589242adab1ac48de56d38ba218a241fc83f0cf91d5e3ab8808abb30a9ca1a91bd06ba20dcaec91b4a933211c2e89498ada31acca6256cf8fde189a962c06b25895aa6b5491caad9b18449fa56cb8652547ab64c689044a10c2b63c6b12bed5b16359918d1c595b0e2a08543095616b28a3d14723711ebe38a87aead83033c27156bfa53e2cd2b5ec6410b0220aab5cc2a72d715aee06784e6ad7351c4103864106ba46d2b5bc4fd2bd9452621c9148876313f41fc83b0ad6b20149be539fa73e159ab59c4a708b95ac627e86acad5f10e499f548b8d5e522a922cb5b16d62dc421f924490770a9c41d5471854e51c28e2d1c50b615ab61dc84b32d57471c09b56a98fda46dc09b56a78b025a961ae93d0ad4710fc8a6856b0d321604313864110555a861dc9472ad3f0974314569d8c8a376a36fc6c70aa61b7ab4dc2a70cf15a66ad49697894e116ab4ac6410df159960ea9664ad27160437e569189de10fc1dc84b30a0e11b43e987e2a72f1aec9cb8136a34346848dc568f803200b41f3568d809608ba316c43f0c595a2e10185f4ad1316849bc54d78146535ab43c01b01460f84af352a7a54e45b2a33cca728ce328aa40c089011e02dc0629480ad0b007c4495683896e12e45a4568188ba59fe25384a9105559f62e986430c5159ee5cb861f16a559e62a694f6acef13ccaf6567585a60b5401755d5a3361174aea8546ace712e489d55e7abce120ab38c48301d213a2b33c2a7071959961468250acb3217c3f4914cac670e8422d562b85a617643565625a3aa1baab0fd1d52add586ea9686eca9e313cca7855ef8c92184c33b55d98c8219e2aebd1bf072953c62a68514a5ff1b4432492fea1170e8422f507789e641da3b4c04d0149024e04987692115406630e946c8ed3024c3b484f50af205a4b09901929e2587a3b4c09306a213d4aeb8579029a40643b4961b14f22e3c3589632abaf575c04984f50af20d049e8844b0a9a57bc93455d7abae024c27a8579029a40643b48b9914f2586c5c796271caa213c1d995d8ac331abcb125605893a585aaebc09309ea15e4aeb86c92cb157e61ee85ecabaf57e43b4809309ea40642bc95d7089658645cd8b8f1732578cb028b52ac3313d41ee83510a36121402680a5017a039c3358684abf3024c27a85790ed2406423a851b022a12c40a68b87281229e2ae1d2b102f548262ec85ec8ed31da4049908bab860d4cb0c8461005a00ac00d83ad21151da604984f50ed24824b019076aaef1ac4554520981261da427a91f127c241de2a690768ed31da4abb92090ed210e4afc96652bc658ac5c955f9a4122e2c3b48ba12cca578cafc565d809a039c052539b904e2144b1352098d5e1da4904960d2cca46f4427939aac8301f411a55e581a25792abec02b0036049a904c4390ed255dcb32957d0d5e482c42488052c8212c42dc9208aafb1abc5bd8b952afa2e12b2dc4b30b6158fe92a91b890df12cc43753b180aa0fa23b4d3b10ed2586aaf8c09502f91da6af893b1012613d42bc814d2032))) (q (ReplayFast.packedGroup 6 0x1dbc344979709be133434183532c5a1754bb786570e2e5e92725c263181a1dbc1a9962d2f6e1a0c34497650baa5dbc8a297a701e617b48b295eb200a144c0b08192981b0f8cb45476f86a61dbcbdf8c0d1c9640362ec81f304220b3c0f24e4b86a60ad4606900d04c6392c1f183cf286e047428985112a2e06342e28581240600bc03386cd0a85480e49089270d6e1cfc9c8884d22861bbc47e8365240550de1a982b5181a4034725900b04c540362fa85ed042e088cbe74e4b981a0d4c3b797bf056a0af4131900d07c60f3c15a80c50196033cbb083871c96032c1e783e3018a5d848c886cd02864ee48dfc21d0641392e2ec81f304220792606c263181a392c2f686a70a921452725ce4b04c60f3c1118c0d0406085c0f991bf2015303672581f304061dbc15a82bd04c630342f686a70bae146c08e9191201930367258223042e08940f9820306a61dbc15a82bd0542098c1e78c0d237f047428995172fa130360548c0d2e7a403633597d69c970ad415e82630bea17bc1f185d9042a1e26195807d04611dbe15a82bd04c60d4c2ea85ed0bde0f3c1f1946903e64034bc584550e2f23fca51974b200a034c289972f02c206a40c9426386a64eccbd8871724125a2c2fa85ed0d521a842eb82630f12392c3418689099a19acbca80c30192084c19081430edd392e1a997b104c65eda3c4c7890d061a24bb484cd0cd60a7461cc32b2e35098e38b85ed0d421aa42fa8353056a085c11197510e2e17b41a993b32f624824b4585f503ce175c1508789057a02a41118217044a0ad43508263025a04040c68c390b964c74be84c3998721a042e385950cd530e698e85bb0a8d098e606818729a6098a606c19303565c5a3c4c8ff2f0650dcbd186b90f111c5e8ce97cb0e2e392c61c868922d64ecc60685c10b7e5392606c71706a65ec461c8689099a1a0c33592b7019a467460681929c9730e438b8689099a1a0c1a997b122ce0cac119829d0cd5142e277850a981b05d42c68e4a8043004c01083e68e2f0d4c61c82bd28d25cec15a919d2f624eccbe591bf2e621c5c60681870afa5a642bc4c0d8326022c606471786a61c5a8dfd19d2f960d4c61c82bd28d20ad49d982230bde1aa4350931f002a004c38b8c0d26d6061c2c78578981b5cd40c947178542545460691bf0e2d3036a8a9563181a2d14bb1c365040d098e131979d0f561c5e1ca871684c75454ab18262ae7730e41a997b12fa6079c2f593d505420ecc3a094372e76098e1318ad2ae774e4442788590fbe1ecc1ca97c4ae2f064c903814d145228ac9c8884f10b25f0c3d9838d2e2e28b61b28a2cae6b057406984cd0b1e171aa1bd515286e5cd261cc3532f625edc61c8353057a5ee4a3482b5057a4eccb9d82032f5a5d8abecc1b5070d5f4686390b50bfe40cab9dc2b5057a46749d985ef0d521a8498f80552fa219aca8297ad0aee5ceabe8d7d72fa25ceabebc4e30d0130e6beb83532fb217ac9ea8c392f6d5f662f785d52f6d5f5e8ce93b306a60af4bdc82b52fa6080c2f581f307ce4f5416b8027255a1ad447f97a32fab15dc2be932f035e034abd1d7a329721e22be9c2b50bde1aa435085d9263e0854025832b04615f46bd686810aee127427157a3a9725e8abbdd1b9109e1f7cbbd57cf8d521a84ba857cd817a55cab9dc0cf2e7a5ceabe5c05502595e0ea3f9783005d5eb6baf8681095e19aabc8d79118895eae0d38192af4f02e406584e2ad631b34b585527a7c21c0c2a254d38b1a4dda809d0131cd6097c8335207aa4e350282ec43f240d416e12d838ca0b30f3c27b851aa01b5e2cbd397a503aa5eaa61cd78b26a91e26a8a8c39181a2e045c583652f41098ea8a86e30f125ddc1315001a0b2534c8005003aed21a1271bce3720b639141309002a00b023cbd64e4ba76615dcaba96169c7338e482e8e5904be403271cce3904b609847254e399c72097480257c986ca0cdabe3d76129e55f1659c813716755f0e3cc8b1f22c62c22be0c35f16395cbe0b0972eaf7f0a3412954f389f653cabdec55d29c95eee14682930c715ee61a997b1af624d52bdac28d049d5cd6b9a97b4ad8302ecb6057b7aeca5d26bb48682981b3024ba4963518195ed66539635195d5ece0ea8254835706ac0848146af6317549ea978aaf5f06b40ba4893af52224abd6c3a1005d5e8e65397a3196d5eae068824eaf53352c75957a78baa18e431e86552f4b56a422c5735ae6a325a6a5cf1b0292352abd1ccc3190e325cb488caeaf431614a14579faeee2b4abcec7df2ef62ddc5ac83b916d15e6e1d68458af331af4377579789a64f62bcac29f0cd51e9607e92f50f4a0dc2bc9c4ab07fd5dd6bba8b04af23305c1af8be89a471a843538d22af1f06d42d680d1070d5e361b2838eaf1717549d2863d03aa5dba616c2c529e51c5e6168716a45f033406883ff245d5e2698e875f0d095e1e27f8112af0b431437490c8af07140c0b097832d2e15f2bc1c5770af2116c0b09190af0305742bc57658d125d943415757ae8a5d5a5d1c36517455dfe86490c70bf242d2bbec8230c515dee5bb813717055de605e80bb070d5dde598823917315dd66618239182d445688a9543224d5dce20484151b315dc628f852703b156163669584aedf18f432b824eaeb75d6c25781af02c216b2bb6c2c9059600ba9a3c6af0d72) (q (ReplayFast.packedGroup 6 0x9cc95b57ef8052049abf6c02707d1486e2ea921aafd703fc0ab521baf76486abf4d463049d5f9e6e185631b793b962af816e9dbf518c8d34d0b9a163b7c2068ee489cb02ec06784e4ac671274b1957e5812a283abeec0172fb95f8e1618336afc306bc0b649fda40e27f2befc0850106382a05ac27f01695f7601583e8afb700b401582d725595f5e023812cafa703ac0e246098c1e1822989c4530af92bce24484be95e3015c1044ac995921b5636a8af515df0ca4a684ad78652080446fd3130bdd1b5636a943915ad236e08b850c8dab1b5457a832527dd1b56162832311b6237c35c860f0c2e2bcc572820126aa0bac2f785f52c5a0454a6f83d702062bbcbe886d515e14d0e30c86b126855f4635385790afa0ebcb4b47e78fce1f7c3d987ff2f9f0e54b1b85b8ac9f593c28657c58d921be42d097c3894e1162bdcc6ab0d4a1502bdbc6490c260e1241cc8390bc55ec62f6976f08ea5ec2bd6d13d0a2955d6aba86550c6d5e9e32a8638af4713fc2a15241aa0649048cb579d858605f41af876324960cdabcbc05720094f8e23b93e2af1f168499656a5a37a53143d585812d4a0e3aa4cc6b129315e1630285fb216d489e0d1808b01e6489a021c1a302d900461cd8043002149e602e9278af07023414a80d2aeff12441ce83f6aef7094c12781e30c6d5d9e0cf813caeb710ac07785bb2ebd5d46074849d08ee029c00d8458ae77175431c57398ca61a0ab7dc6530c715a4eb4985b2aa3b0d74b4954ff81ba01ca78ec5810b6535360338d4d1d6a052478e48f191e21b1448e49cf8d8a25f2478c01d00261b3c4e7858111e2223c4b286cd1d0a152c195812d2aa949560f3822e91e31b3c36688f10d92248a4ebc579058653fa478c8f10192031c05c86e506d20e240e2832b1f7d273e35a963f101925be20390fc926f49548ef490d8d9201ac03384fb13ad203640689370d9a5474486480d939e01a4032896f101a08ba4ebc5a10a8d20360f382ed2262275c89f832b101a213a4b7d13113ae1ae4150926512dd273e89889d70d7201a4032823103ce46e4427890d101b203410096fb139d50c6a1886d0aa3b0c8ca8e57358292353aa06d40d00e559062a98e8485f30b0c1af82f8ab8f194c9d25333ab8e4cca385c1c90e16340a1b8c19906e100f606c803caa7f0184a9f443d810e10f21f7c6b307dd57ae08b9392ab6f01548ce8128a86f1b0c37c829f27a14dce023807ca51317b4b1694de9fdf11947f7522f8b3a171a85dc0f324a542b69b786d09ee71abc430c8612b6d3cce32c93728ecf13bc08b85090ece4772778c2932895348e2c885c691273b6c6cf81491e651ede2c291c88787014402a819280830d5c1ac826300820d4c26986890d020a8432083c312ca577400f89a312921adc1b2961a8787098c02084d30d120af4933868129620f0c2ca87618952171c0c7848087874dacbb380d28083098caa6962d00820f743b785ed0d4e146c08e815b11fe00ba0adc089011e120a020c2632a9a1574020801d00ca019c05c80c7025a071400f88928083098c1a9954d08c658b40bb85e102b617b42eb85d504aa1e2402087608733022c047857c80831574a3f958b005e04040a1810901f20cac1c190ad218e419485a8f731db642841cc840525ea01041e1476184c6056c2f685d70baa5534af3809f1a450f0e1e187b70ec136de7788db69a4758b42f685d70baa579c044802f0f121a8435385f50aba48bc69190c52b16462c2618c390282486c23e4789a7c24c7423e415b8aba098caa6962d079a5cd40ad85eb0f1242ecb979793218b050cac550bb8d421a9cb9a855d21751e261958789017a0ad4b2050bba45e1e24819c1430a865e4c2a04789865608543c482bd0459056eb1682632a9a0d4c1e6973502b6140c0b0857d08a60954131962d2a9a0f34b9a850302c215f423a93d72e5e05dc07c80232f265f1c2ae832b070642fc7b990651cd242d4850848b0106066497a828301b6018c90e470786360864190415b86a658b4383825502b6098caa683cd2e6a03e42ae846302ee13fc819814302164a24195838321763dcc83290a10d5a4bd429c853b0ec2431485a87cd0926158caaf50338bde03e401195272c5a095419583831ee6419479990a125ea1d6c912951105e640cc10b82152f120a74bbf470782b617bcb16826306a6188cbc58475089a50dc1278706aa4f5d84ac2470784c611d4b16954d079a5cd42ae802309fe1c1c0a0952101a51c1e9f085430a7e1b34bc7832b042a3dcc83290a11e661c1c819415b86a658b4b9c82632a9a0f34b9a83b3022204240ad855d2d861ad4366832b0706549c85095eb2e765e4cbad977eae7715143af9784ae7358b4131954d06a60f34b9a81090bde1574a93978aae6b00bcbe597318116022405b80c12e715c6e045808f01824a6ca6457178452347a944c47525121182b4cc6a30d4a044aaf5d77b174155361f0968aa86f0ad432b8684a407027c2404e4b8eb64894425426386b2098a071c0e301511dbe2eb83cf0bd9025e06c80968e2f17d42f785d707cd098e1318c0d0ede58b472586830d12133438b85ed0d4e175c2ea851b0cd60474061954c8e2f392c3b78689099a1a0c1318c0d2c5a0f3c90187170cd6030c064974aa407392c2a48262882f105c0a48f1e8e2f098c1e78c0d1c96) (ReplayFast.packedGroup 6 0x30c01282150cca1a2425885bb198e22fc8e18ccb0bfe332245fc8bf06a6254a663c5bb096205dc88b8d79198e36aa6bcc953069e243a6b7c15519de110e0618155309203143358025042a110cc29489982aa33bc44c8443135302340458d7b135234c244cd1b527a253dc361832d3092031406180b70046009456b82d71ade199434485bb113217ac0ad929f09c535be06180251a3308541174cef99de34626b2c0b7002a35926b6c2270bdd3596113807d27a610a42fa4d198186009410a893d12fe02340458d651a320d7c4af834d0d5217ba6b2c2011241209e044808d296517de81685ff211d05560618015004a05542fb8cef127a08544138d6d12fe34641af8d6512bd3466044808d205e089c68c4d6d818603041c08015004a35961a78d6506a208226b2c34f3021209e67780c3004a0854060893d045225fc6b2902f104e0e026b2c35f1a67209c4af4d2d818603041c04d29818603041c44d1984ea38dc4764cef802a02dc94f807c8bef553c2fb48438c1a27ca2fbc1550bee2794047808d108618ec320892112fe0d3c4af89f906ca2676b6c9450908705542fb89f9018a030c046808b13de25fc421934912be0d94490835511da252e11c866b0c9e41aa421c0c301820e1c413c34f12411eeeb62843f30ae26ea3a9c21b200117deaa7856513ca257c30689f3292227bc2fb88270bfb279430689f30c2226842fe89ad09a2608434045fd8e6e61642fe4737811e023483985ff205117f623189e5004e005404689bb07da0efc83685ff204d17de044808d0442087c10d827511da08e48004565811a022c2fb4155811a022c0aa87370aca17de1bb93488acb1cdc0aa899d011a17f42ff85f90bee553c4f2895f0c2218344d089f3292227bc3dd8565104e1d4c6ae4827847223b43fac35512411d4e37282ed011e02346be8d791b0e124418886f71a32360c07f81970ac6162c3a997668f77023c044808d011634a46778d330472616c4768d2f307611a44d645658d62023c0468331065e35f4b698827105a1594a4a89ca8e6f1cdc0aa899d0bfa17e42fb87bb2a9e27e44af86b1018a030c060808f004e0054046808b070e25fc1b28d791b4e34b46d79451066619ac4388d7510861a9c2b289cb29464c4c4dd83ed135a0efc6d14737869e1cda3ddd54f13c91cde0aa954f124105564ce8155088717fc0618025042a0314060808d0116357469384430cd635d435483891ac60d34198894712560da44b144438186009410a844282ab030c012821502aa17fc221c5f91ae505562ff80c3004a0854060802302aa051c68b41558186009410a86e5088635bc37b808d1aba022c6938d630662065c07f808f1ad2030405b873708025dfc3dd875902aa05dc0de8d3c8e6f02346ae808b1a4e358c1988027002a1cdc308840513ca35b46b287f38a9a0faa39bc94b069e2402221c08b1a4e065c0478d69073a124401380150ac6162c3fa87f324621cdc1fb84430802101423183e91ac935d6047808d0c7935566ae86251ae534fe27985490a8533fe06280c1285616b24f6c08d1aed0386060808913da33e48d280e1249233fa4f6c0d901b6363c9248d3e91d323a44f6823912b533de67b8d5504c235d24d4c3311b49267606080b7004e0054bf389a9133a351c0e294b1301a0fa24ced85d133a4a7c4cb499d8c1a4a7c4ce585d8c2218544f049a9811e022467e8dbd1b6211a40ad89a90c224a7c4c357e7811233f40478dbd13ca184430689a113e66034bf3949113de616c6d8843108d213444d6585b811e0224c2d84d10901616e0138015135a0fb4c2cc43f30af528c4e5580d804e005426c94b1086a603421857e7818a0304047808b2536022c698808f2fcd615627d857eafcf15ecbf389cab0a7371c2fd8d66b0a313441e984850bea48f4961584fa7c24c74240584d805a00ac16b489587ba22549d5584b80561404bf0c57d2fc215da2c7c44b0b1e15dac24c08d011e4baa0fac5d903ea4eaac23c5a125995c3e1b2970f2f1961162a79172b087183c3098b90b083069c9dc583f8ac62e0209dc0fb027560f68c69196b0770ae4961563dac7a1baa907d20f0bc54ce623d9338b073085411558378b9e5272c1acf33250160ce35d90acb06316a498b55078b2a541ac17c65b0d0532763078c9cb05b3bc4340582b89ba1a2205ac0e101695bfe21f96feb053151c2a0854b0ebd609e32998258d02038c3415823a06a3cd417990a2b0431904a4c581f86be081a1d6c3ad0ade1182c0ed73f005d606e358918c912f15f444b8576b033518c1285453a78a514a972c01925c9605e02680acb02b0f7428a5527aa4e00ba778c4af1de1604e36485ab0df96046195822ca8bb0ee430e945cb01f13ecbcd580d87da15541f4580b80ba017c0318d1c81c720ac97991b4808b01140715809809e4f62c03c4f3275e145402a9198901713bc2e883bf0bc610fc4055805a0161524c01c0550a2960061b782c306695fde3598a1c9c435fdc71057ff8206041c2bc509b89a611f2817d09b0bfe40ba52fd24114bd5ff612f846915915fee06b8072aff30fd433284af0df954ae14c8256a39f44e41af91cea20f0eec2f1504daa565372821c5c301e617127a9cf53208617e48264f538bfe17ec8834e259ea605e471257f782f23d3abfac1791ebd5fce1b7948cafe3))))) (q (q (q (ReplayFast.packedGroup 6 0xd8612f825d1d790386a1580e084cb0ae434141558d62482a070c0c5018603840aa89f30c1a2794c2489ef0cca190c94089f9127a030c060897f07120da46ed8ceb23a90556070893d00da009c00a80250046545c047808d02aa6124a48863b13ca27e432086b12e0e25fa0aad4b1135a136449e808b29a6272c06280c30182023c4f7843f12fe61144fc83890cd60da432790e081c3248403680c5004e005401280232a2e030c05b808d069e257c4bf835511da03844f982bf054e18344f2984913de199411c864320c10386162835511da0d3c4af808b29a6272c047808d2962136407089e50d620554a48863b13f2190435e836523e905564d6808f0112009c00a808d004a27bc2ef843f0472392483d94f508d60fb483740e189b20314c24984524d101b60aa954f12fe1d4c0aa832306aa0d3c070806d01860304047808d2a9e257c476836106ba0e1c13289e50d62183430889f313424c0c4f782390bfa10ec0f38217258626b43dd904a8877593411a426581c21d4c0aa954f08760d3c4af832306aa23b403680c1016e02342f09849040227bc11a835704720a843bf81c304ca19b43c1840d1f5910ee3a9834f01c20554aa7895f06460d54476806d0e6e612410089ef046a0d5c11c82a10efe232413294b1012a26b21b0c75302aa0d54aa788ed069e257c06280c3011a0d8421d89f906ca1cdcc24894b13dd1cde070806d13ca183430889f3301a268221dd30b06c3030405b81c50ea60d3c07081552a9e257c046808b0e6e0d8c1b2836113f252544e588bf10b610ec2068fad06623d5221dc03301ae01fc04597fb24f21c74394843b092202640a78f5490b7023c046808b10b63eba45fc089011a022c70383311c391cde04780891fa23f3c711840d2efe00cc94597fa82ab1d4c1a780c30182009410a838102aa257c4a383292a3e258c44c902e82ab1d4c0aa8aef12fd05560618025042a1d4c1a794a101c2030405b808b07022bbc49e82c306be1b0444888bf11a6055439b85ff13f23f3c98581c491a71d4c070806d018202dc044808b04020b9c4f2860d0c2227cc4d0980d038a064ca4488c8917f24f436080c301821d4c1a78381004a0854a5080e100da023c04582311e5e08044f286b10b9e4a5c4e5915b09da15f2410c821130a24c2410c89906be25023a9c0e10ea624823c1c0330c425fec410872484cb174c044808d04ca391c3c185f92ef922a60a48ed491330d941b4892a91233ddc2ff8f608ea70224011801501161d4c4488193025a528cb3c8cff20ed224606080b72859209e2068e268ea7030405b81bd002a008c09380c10ea652a44138147111715348eb48278a9a01b46a594f701860304044808b110622a48eb888b071222443fac36929191d4e00a8023024e022404588b10882030c0128ea7064e17fc10a8ea08e6f17ecb87415580ba023c044807f011a022c8128f611c7a40e479290371ffe072c06b803301fe10341ce940c81c30384aa781548bef52041e9815a8887254411c89c082ab055439b8827309202344f788ed12fe1d4c2fb895f0472331c3fa86890886089c8b385f48bef0554c2489ef0e6e0384062808d01164d242b2979513f2193c44c85f7054e27ca3a9c97f02aa1cdc41388ed309227bc06280c3011202343a9866513e6190c15390611cbe364c12f821b20211d4e0aa8737104e23b4c2489ef01c222644af82390ea626a410c89ec8ea7022404682210ea52266062808d01164d242b297950d051fd60aa984913de0314061808d0cca27cc32190790bfe40aa39bc73702aa0384aa7877f057223b4c2489ef018a023c046808b042e0894663823912be4d242b2979513f23d4c3278d550bfe371a39bc15501c2553c3bf82b911da61244f785ef0bea1a9c1cc89cb0fea26b421f8737047234ca3fac3b307ba58d44dd4737811e02346be821f0e6d1dfeaa780c3016e1fd415f4443a04617fc83140e181c205540618089011a009410a877f08862b5c69688990446332c6638cc904be234c46a88bf11ad33266ad85ff1aa5331e6bd85ff1ab92b5e0aa80b70186110c0708353069e1dfc01282150182008c00a88990446049c0de8089011a022c6658cc70bfe35ec6ad8ad71a19331e044808d011635746a98d0715af097c67888aa91330554070877f0186009410a8d610bfe3662221c15501c21dfcc2480c501860304a2a82b90d4219941a883810df6110a3bfc0c3004a085411282290efe2b5c1a7893d12be34b444c897e8eff17bc35486a10efe1b7406180c10702009410a893d12fe257c44cc35f205d1dfe06180c1011a022c1a68cc7071103860aa889901c234b41a780c301820e244908d652a3d1106aa08eac81c32264696834f1242055441388991a5a332419680c3004a0854c2480c1004653dc0a380e101121dfc2208ccb99fa17fc67a477f9b1a17fc6af4441b0160314061808f00fe023404584410bf217fc6ae8d691a4e345c6b9825d04f212440cb86650cda47fa220d80b011e02340458dbd1af634c46b38d1d0502073412e819701fe239c92f8d2b0efe11049118158999334a444c4cc7aa3e24824d4c089011a254e67b895319e6096c67c495384ba097c6ab489982aa33bc44c897f127a030c01282151a6622fe4d4835f0bfe358a44cc15519de22646b793d10b0253dc8da9849018a) (ReplayFast.packedGroup 6 0x1a0432085811086153403688c30d12210c4688c73054222e461348d18d02190446888d318ca1af427786eb10e21f8446a856691a71a0432088d291ab10e423e48d191a63162461c8c318b2234c63148c3918623444698c55077e31ea469c6bd2a61234695e8c6e9187230c46888d50dd501b62a687f3260a227c34086410b02210c36791a311a601b44d2898f132e261c35e83bf0dd64f1443848d38b461a244698680917357342d947f38d021954933868903a21fcc45c81af2ca922e6a1586810766227c3208581108622e42a688d511a21bac43a88c3100a16cc62c48d58d7a23466398c6318da04dc3ef945e918721d440288710fbe04dc2d98c6491834fc409b48b991721a0244fc6891186227c45ec0ed1157012c03e489fa4ce1a2445e88ab1182230c468840d0812153444f85ff1ad5234e32a926703a25952468c1d10d0219549338689117a22ac46088c30fe6512c468840b1a9d23460e886810caa499c34488bd1182230c3f9944b1fe5230e45e88ab118643cc46290fd080e374a462c40b2af5230e34488bd115608a446190c3080642ba461c405081242aa460d7170dc122f629285350db522ae45581d10d0219549338689117a347c6e28e270fe62304b2a47f3802a009cc2487f2918322ac0d48fe6917b22ac3448229216d22ae34488ab01da01f4114804b214e103c85948ab83a21a0432a92670d1206fca2588ab1a8d22e692c84532a0a153445ad3d507c922ae20a81d10d0219549338689037e512c7f1489f842e4d54aa782151133006401683ea911b3744206910a908753dca488653304e20ac34085bb22611e0e35782068eef1ecc92e471185860d7ca3246d5896e16e2221cd750d4e0e620dfc06d0886235c3c1844300da1b540df8613138d1b563bb83550daa0cb4c2484430e22210c03646d58f0622341a7895106ae22d436a8946911b1e0c388806d121623dca518353295222c444688fc8f0722643c1844300da0d3c309895a8f071e0c44cc44312551e0e3888783065a1ddcc24844300da0d54421c6131131208611c87bb854e473a3c1c4430f061eec48c835711891eee309806c8f0704540a795c300d91dde221882111a61e0c1a787bb00da1ddc30c889f118a053c38886af108646f43d59483071e0c8c1af8938913f0d5c3c147778886208446987830e2201b435780890116227c4608193022a048ca3a8776913f01b422189e10d5e46f43d5889f115604544218395126219d46d548ab80da1abc2218783069e1eec410873711a5227e03686af0886208446988490fca227c3bb88a389de045c284482188861e0c1a787bb0e2201b4044808b294606fc0c98777114618644608821113d228e044808b037e064c451882111892266044808b032623144748ea28eef01b44db86191365110e22183570e2202240458443032606fc03686af004600544858359025a23441a988f71132245411c884710521ddc488885b120610fc825477791322454036808f0c3a52944808777120522660369849135122360df94a3120e222436786af011a022c753832b104223dcb7a9348904306fc751832d037e030c06080890116045c74c8331291a52541c346d58e220d3c0df86d52946253c446811706463a9a36ac1bf018603041c0948f11321b54a4a89628dab06fc06180c10702523ca4a8820888751fc388897b1326274c4a0834f00da1abc047808b06aa22ac22186d511ce235447144438886023404589a7129a26ac4e044438112022c04a8443117227ac4ab44438112023422148b9812a023c0448a4a915722f445a88c11172230c45585d1087e08e49da4955847226fa4a0c34f00da1abc047808d260618ec4a086410d6e47d4036860f12aa0d944ba49d393261e0a4d4c60f1221264e4bd871100460054c248993024e252a4c9d84912f61c44047808d069e0d544d48993069e1c44047808b13a61b5447388d591aa10fc0a78f5693a70d3c388808f0112274c4d5809513da255c525c43f1c5127b63888089011627ae0a78e069357253411c89aa93a70d3c046808b137e25344e0c14f1e9526fe0478089011a022c04a8e491c1610fc0a7895693530d3c044808d117a269c47180950887110c70e4993916a22e446188ab087e08e47d7494b921622c44818915087e252a4bdc08f0112120403694b109a225ec25886af1b5526165258eb292f701b430b89929297023c044808b253a3d5a4a0c06d0c1e27aa498d00b13a5216e1ee815a8e231c4442d892b80da235e309891891a701b44e38619137d1c4606080b7038a1c4442d87838f06244245fc5550a2d1c4645f885b0e221eac47e94b7071d1c46388806c917f030405b81bd309252c442d806d0d9e031413184d924d1216e06080b72881210e03689750c3225ea3ddc06d12aa18644ad47838c1e01b239bd35723b90386826915680db01b407094a6837f528c011801520ad038603680e111920d5c036892081c3157c03680e113b2031406080b70112008c00a808b02ee06fc3dd89ef0e6e27e42d685851c5e3d740bc814f0f063ad23ddc06d01c2030405b8177037e023404587bb1e9624841a7895f04720d5447647bb829e34ca3c1c95f069e049a3bfc3d720e91d4e21f96cf0acd1cde03698492922210c4f245fd818a5c6a036c06d004e008c00a8025253e545a21dc3bf07dd)) (q (ReplayFast.packedGroup 6 0x38e457b94af15fd10ee71c87cb1592183c21d8af88f9743fc88f8f9122563a246eb87cb204101c640b8e39141e183c03848179c72282a304d627102e18224abd17b01360cac0ef81dd034e25d47e4412f895a0a748bd81df013606b40da866b0c7a04bc268937722e104be04d81ad22f607740ef84ad053a19ac31e8029003206d40d881a701761a2410e82b9043e0e0c1a7835312ae04bc4ba932926ee10dc1d9892b240e27f44ff8a03272e28024d2d5691879263e4c789931caa5e424c9cbe1187e0d7c608498faeae39544bdc97b17660dbc5f9497b86d20d945d449758a56148435645358a6214d48f6495b870a28ec52148f7a28e280a378c4c30469026e47b93e101364bc42a584f312ae45c49e585a30af20b940d18fc8870b1bc4519409b853a026c1c28019042a0c8c0a282c527710e1614e88f7074e12b4c09866b0c5e026c1a780c100d25db44ad917b098600a41c2896386ae04a4175471daeae5e42304c5cf0c110e1614e8069095a23dcc09866b0c5e0e9c9f0871d01360d3c4ad84c301825db48bd8029253e1904110821d25221a249618355083e45c4c0793d90b461ab4bc0853b0252070471c97a9140e28445078a0b1412183c1c2495b874e0304bb68145185a5f1cac285210a62603c1ab95c5038205cc0db471d818201a42f785ed07b6130c10c871c92af4f84978854b09e645c49f293cb0b460f64bff9781024d25464a8825f04b6380a4a8cdff04ba3c8a04dc8f727c20e9c0608069013606cc29285a30a6214d48b884d12586087410f843707aa12fc4a84947882e293a49cc53b0d59026e47b83a7053a4f8406080690cda24e48b884d130764b0c10b821d043e026c20d852b0a4214b44a38951a3da45ea4a3d3b9059a5d8424280a306b5026e2318401018201a421b847907aa026c10a871d828a12febb093b8813700a4be58e6920ca3b6c01d8d9f01ae5fec38e87250e521f6c04d825f203a407c24684be927323dc256829d302619ac9f080bb09f64e8cbc0893905721a2420f894f22f6130c00c80a704e924e647b84fb2f0212b414e98130cd64e8c31193e1017619b405589390d12107c210894f22f6130c00c8029025e251a4a7c145129b1b342a049479c7225047668d111d863b4c6fb80d703dd25065028a61022e2b2a49cc8f709f612b414e98130cd64e8c1d393e100d219fc10b821d043e24e48bd801911ce10dc29591ec927313ecbc080c1028a4ee436685412ec2106c0958058926319fc15c847d015124ae7108ea68fb300e47e287d91f8d24666bb97fd19f52446a1d8ee89203240477a84691be9240623584651be51f6606f87d911a523de14e84ad0cda604c33586230c7a1a9c35486a10756077c1ff821505da05149dc8707043a0884344841f22d615040d481af1fd624644808f971f5623dc7d949019f363ec40e58901122223dc7a649199b0234ec6a281cb1a4a3454488c08700be03fc425874b0021239e01681df0bde0fb2471c59b262d234e2328af28feb06b408947c387420faa142c28528311bc65168a2e882f592453f4343adc201b4258858110861b1436d85bb11c6239caa785290a4a0d0c20b86f111a61fd43e18c3091a730bc0708bcc8feb1f0c3fa861118351fd65d786bf0b6e3f9c7d287fd0c0a4fda3e1c5b70ffa20248a187b3072a0a8435e93bf0d051bc66318bd3186a328464d86110b6e3c7c7d2880905e64aba20bc3430d8a1b6c03685bb0dba14a419488e311a612c42c088430de2105a1a1c6c50db601b4b7086dd0a3e0744c2493550baa4c14101962d03fa088c35686832f62561c1a183a10c79105e5ca87f5171a16c440087c314562d641de8611082d1fd63fa87ff0b6231cc3088eb68feb1f7c28683bd16b11bc636286db00da16ecb7086dd0652553c47188d3096216040e888430de2459c077975b04525464982815b0d0653ac24191830c8210e4381819312321fd4a7e89112bfa2f5a488c4ef272a159a3fac7f509de159c9cf87ed0fe246dc43a81371bb60ef45df47f5832629cc3fa8b108de31acc36286db00da16ec36e83292a9e12c42c086f1054224448e18b3c922354bc45c8b128de31b1436d806d0b761b7429283292a9e239c47188d309621604341822f0c82453cbb886f106a624644888a7514422d3c589811706d2342a378c4b10de20534498835904e624ac4888bb117e25fcc548492bacd221d4402892b291a16c453a492b8b6224aa498c35b03265fc498291048de32464488892b0de221c43cc8b2922c62c4a495c36506d22e9a48ccb3d122316c43fe91432cd1240e35e970e92033c4478688f781ba07ba474c5ad0bfa034a473c6c50dba4ae436d86570a3e47b4aa7821491c716ec07981a90389235e087816c91a7553c03686c50dba235417296e102560d4c46980552f965f6cb9f85d507d52356077937291a74c1436286db0dba5b84172812b03120d4c03685bb0a3e128442188d50032005c02982d711a61ab246ad3050d8a1b6c36e96e105ca04ac0c4835306b201b42dd851f0942210c09680292e7e0824469c8d30b5a4a6c989862f23c2138a469c4b10b02033410a822f0542234c59e8b8d2a5e2f345d386b32ec5234e46995cd0b6d234e2d887ff2daa2cfa468c3691745230e5e98c0b06be30d244fd7bb0fe7195c341406da31250ac3f99305113e) (q (ReplayFast.packedGroup 6 0x462c6f3855f17610bbe0158cf70a7633ec0848ddf033226fc6f2810b021a008c00e828b01a6331c67e87a3244603e40148ccd0a724b5c3358de70dca1bcc19883710d5a056417a82ef28d514e603086230a721ab4318877a8a7733dc67d81091bbe020c1448199137e3794030802b02160434011801d0516034c663873d0f9a33f491180f9005237e468a8df30ac648b41988de725ae18c431186ad088e0e7429d8df09a2b377c6838d0d8af21182683c0610c4618cc3bdc77b1bcd331e6838df9092e124c6f88df31273331c49c4d078a6e37c42458df51a0e12446f94d079a0e135ca8285390d5933f667b8cfb0212377c0cc89bf1bca0184041828900561ce467e8df91a1a122c29b8df09a1b33dc0848ddf0332020c14489bf1bca018467d87390046007414584871a1726a40694d078cca19a43178cff8de61ab267ec48d092e37c4548875e99f70074011828b01aa2fcc06984a31be933e631192d71bcd33de6fe89bf1bca33d640b88e6937f271c0148214851309dc0148289042a0a246188de904fa26fa679c02922f618bcba64cf1a45a37ca3dfc13d0f7e5dfa677c2bd0cc90cfe1a8887906990a266f28287050237b46f3833f1bca0a2c13b82871bda0a046f382891bfa00a412b86312e9a0e02665c6f50c621ab2664c6f90d4218da663c4a90c5e516a47bc1a111ee0c146f64ca1891e126424a8df51be237cc047883298cb0a4c9294bd79bce021412d91fe851731946768bd708020a2c6fa80bb00fa012c6f7840f1bf531965eb828b1bea315620a8dfa97af0a2c6fa8bd7091a331a525ca4b1be12f5e1458df517ae2fce06f8c6497af2f5c6f88bf319da3154639c4231bed31565eb8df1019e02ec1ff801b00f92fce5eb8df1032a033c62a8ca107fe4f841cf8df31bde021c5f94c5598e631546f24ca19bee2f5c6f88c731bca065406780cd083637ec6f785fb007237f493c8085010e020c6f38df31bbe18cc0d698130cd52fce01c927897af2fcc6f0828b1bea122c6398de517ae068c0d38ced1bbe37b406f883c85170a2c6324c0b98163782617c2f31a050a2e6fd8c731bca30bc6f085ff1be203746f480cf01760a2c6fb8dfd083e170464dc67f09d130be6398de5185e17fc6f84c55850e3322617cc731bca31546fc8ca1032a326c6f980871bee30bc6f692830ee6332c2968ddc99970a1c179820f001e1d22650cc551bf2125c6508df0999330bc6f64ca19942331e62a8df89943124c6f98c9b949e4f82639c1951bc2302c0d181a9034e33b46fb8ddf1bf237b40418deb043a08646fd8de91bc6037413e803718c637d46399279092e124c6f88c7b9be6107c9f04c73882610346f7916b1be1318e20a8c6298db0374632cde1181633b2157c27f055d26fe4df8dec98c7123493c4c5583523782145cdfb05162efa5f9cddd034a3782145cc2f051527065f98cec85172fcc14580831382377a145cced1bda0a2c0ca8deb1bc2087410c81a91bd237ec6f18df901ba00dc24d9279081a104c20a8df11bde45ac6fa4c35810a379a618c21d1bd50abe33882ae985f069c6f04bb380d606fc069829b17663792608c0df24f1302e5eb8bf3844237aa5ebcbd71bee2fc46f884232326006c3af4bf193fa37925ebcdfd179b37ec5dfc5fb1bc92ece0df85ff0bf637c49638dfc97630cc40ac4ba98ce649ea5d3ca4b1bf10c466ee83111bd92e8e0788de095ef051c6ee4af384f2096c95d925e95df067c0cd8ddd1bbe4cc46f04ad780520a6c4df8214959326fc89b4a919bea293e20f8df6949714946fb4a3b8bf637ea517c06501da034a516c5bb1bed282604282832465281e9569406940337ac1838ddc93ff10246fd49fd8bfe37ea4f6c017232527ae06f807293c3102c2018ced1bee45f46f749d384b60ab24e3c3071bd50eb625383ac9383068c6f049bf860637aa4dbc4752c6526ce0df8dfa935736246f349a985f637824cecddd0a6e37e24b1c2191bd5255e2fc8dfa926314a46fb49198dee0e2247bc1951bc24a840848ddf033606646fc8ded25ba02f4b8f83810b2e0d4c0e048e78c0a37c240bc52d1bed1f6619f8359234d1f2e94785468ecb212c936941e825f034c799931709421a1a04dc2bd0d1203bc11a407181364a7c038409b81360a7425693e107fe00b41d582150c7a0dfc33540718136030414e84ad00d20fe4038837f0cd604bc353852109f613fc31e91710eca0844017476589a210ee1ea8079086d04be04d81b500e2253c20f812f042e1a22097c09b036a01c44a78423060608d404d807106fe06d44a784ad053a19ac20d9305083e108c18981b107f202a4181830b0802069c1ae864105421f2c15c89750c5e04bc1ab951523ee54545ca91bd040e213cb138c44825f19b421d93ad009a04ba21dc12b00b2481c04887d9145623dc3b2843a8fb3251c4ce94fc8f97026c18583130d5a026c1bf84ad053a19ac18181a7017619b431782b9126204ba21dc87128a104be23f812f1b3635646d089191b2d04be3ec8fc080e30fe404d81b5036204bc3648071015313ccc14407187f212b404d81ad036a04bc329945b053a45ec0ef81dd00520064261895712ea01c410e896280e30a741aa917b03be0064261809b035a06d40d881a701764b0c2f788e701521a2414e84c30802108421d81152f522614038443b8876) (ReplayFast.packedGroup 6 0xc462928df0860337f42548df3095e37e44ff839d010e018c5f9848703b6379c13c921f055e2bba144cde90cea31b425684a51bfa37cc14481d303b6378ca128de6851312946f984ab1bf212b46fe8c6d000a085415789c1082a0a22157c19f03420c42144c05d010e09fc2438ba924f250ec018839f23210a162ea85f28337021c6f94061828e148c2978300801b0a2c03497831bce1c8c386871b0f8e01740df80d3250e0a7414d8de91bfa37b46368671092a4cf4157836d0509001601580051be2066c6ef810f022200342438499092e12442458dfd1bf237cc6fa857308c218bc35686f3145a1c0a006c0051be22fc4006829d088e37f2006c00d1bf201846ee828901f200a418984471bfa0dc410a82ed0e92067456b8dec888f00141c5c9571be10c4e00e8023051603545f980d3094237d2006c00d06260bb4014838b1bca0fde14d821486270e2c6f2800d053601846ee819f0336377c088810f051203e401483f70e9202140438de71be60d249ff82150c6a0c4c35643f7800a37c467d8832801b00146f8801d00460a2c4348ded001a03e40308ddd088e5d9c912838b1bca067c0cd8ddf021e017c0148a091bce0a549dc8214801b111c0028df101f201846ee97670e9e1f041c58de5033e0a2410e858b1bd20fdc636800d0e91111e1c58de500c237740cf80051be20bb46188de91bd631b411082190b1633b46f18037088d162e1108dfb081a33b21b8c19b1bbe00ac0148085010e379c1b88df2871700144fe8df086e312a4319825702d611820cdc19b11ce37f400e802305160a4c67d87a311ce37f40308ddd032e020c0028df100be0a2424384a909461cf46f98df50f820dc20cdc8e71bfa01846ee8197010600146f8805f051237a463687cd0e7a1f040cd84a9094637cc6fa8371873a27fc1fb419b9bd231b40308ddd032e0a24041805f0f9a1cf43fd873524761fdc6f2837105e637b4176819b11ce37f414592c11bf20e2c6f383890fee37940e680611bba065c144802b05161b942c5855f0ac637cc230862325b50e2e0308ddd0516239c6fe8de903360dc417687f71bca0bcc6f692c11bf2008c00e80d318da065c144808300be1f3439e87fb0e6a1d6407c802b07161b942c5855f0ac637cc319846087170a2cbb4838b0c660cb467847cd80c237743fb8de506e20bcc6f682ed1bd2066c4738dfd000a37c41458497123237e21b8cde9033600146f8801d00460a2c1b88de918da1f320cdcc6d11ce37f43fb8de500c20534b4c8ddd032e00146f8828901f200ac14580d1053e0a646f68de705e60cc40cd87cd02b2125c248848b0abe37e46f98df508c2197c92884ff2499239e3fb8de5000a239a3fbc0051be20074011828b0fee21a606a8bf318da37d46f48c6510651fde0028df10fee20ce4ab8dfc8fef020c0308ddd032e0a240a687f701f200a414e927504291fde0028df100c200a424c8dfd053a085416897868f9b01846ee8083032e03e4144874886e3121c2458d0a800b00ac1b883ff15222e9c5f9802b06e20ffc0308ddd033e12340028c7319d90016015837107fe100427f800505da01846ee8289051637dc20d8deb1bc237bc01c84471bca0bcc51d8ded1bfa49e493f829f010a0e0408987398692379a223c289226e379c042927886e3001417680611bba00a406880bf042a37941798ded1bd64b746f0400580c2377414480f9000a121c25584a5093e37e46f98df5033e021c5f98748815f37d41458446800b00ac1ff87f70e961c846398ced000a37940578de91bee106c1b88dee815f008c14587cd051e4a1c4198ca10e7237d2002cc7319da1fdc3a587210e9a4834200828910d200146f480af0f9900162008289000a01ca434d4ff000b001410747f780c237743fb8817833e2e9a3fbc0611bba03e409e47cd80c2377402f828901f200ac3e68291051a37b46f3819d010a21a49198bf31bea293c1ff47cd803a008c14587a39746034a3bdcc311bc91ce62448dfd1be633cc677453b895612946fc85631be50bbe14e82ee86e34cdc6fd42ef842a0bb4425419b8eb61dcc0e6810d85e6083a030c28901f200ac084810b021a377c04182ef03360dc46fe8293053e0a6414e8de91bda379c6f28c6d0662018429d8df10a6e37e449c8df3245a124c90e453b85de0dc46fe829d17e10dc617783711bd20a3c5e6437186e214e640b8df086e333d46f28c0b19da01740848ddf05de0a6c6f682951bce31b405e80f90516126484e8177037a37820cdc1091bbe066c1b842ef99ee0a2c1778ded0a72050c1c4453980460074145853901a603541778ded137e379403081091bbe020c086810b051200ac37286f50dee1ab46fc819b0a7637cc24985630e721fdc2c5453b8c5e343229cc9bf1bca14e46f884ad147637f229cc53b1bea26fc6f28539090e01840848ddf01060a243028dfd095e12a46fc8df3033627fc946453b817e0bbc6f689bf1bca008c24f92ab1be218146fe453985162fcc6fa84479bc249246fb4371926237e217ac41b1bed0bbe4df8de500c204246ef8083051203e4014819919ee33ec67e922305de121c25684af09521cf46f88df91be61f342b1922d073a0cc467c844685df008c00e828b01a633f49118cf719f604246ef8199137e3794086810b01f200ac0148cc70a760bbc6f98d0725ae)))) (q (q (ReplayFast.packedGroup 6 0x4ac90340b188f2422a03ac38512b60da41b78a34801f0bcc385400d801a417c12f900e801b098412e9006801706b4bd5400985264c02002cd090c1e1834641400387ea19a4254863c8003378400180f11bd2000413e8ded04f2379c13d8ac91bc900060018001000a37c46f082fb091a2e9a002c003091626a2000c001000a37940048003181633b46f080f11bd237ac18182191bc60bec06a805d1bf644dc33a8bd6801302d46ee8deb0606067c6fc914f00ea0e2c6fe4005981633b4145800d1bc6072400180d5017a0004007871b0ee2083c176800b0ef200146f48af31bce02d46ee8009280254fc0cb8dde801700346f181c9001e1c6c3b8820f0002000c06a8c0b19da017411f800b100d003e0068de3181633b401b800301aa01cc6f08c5505f500360018c0b19da378417d800d0e360c046f787d701e237a46fb80d513fa37ec6f885fb0cea0db420d875f1bf900360008c0b19da003400180d500ba1dc40058807047e1f244d5400b810a020c0058de71bbe346c107400d800202d46ee8003017a0a2c004800d032e067c6ef8df9001e1c6c3b880751be218146fe914f0dee0bb41c387c90e7101d605a88171bb9003e00180b51bba378417d819f1bf203546058ced00ea2784525400d800a37a405a8ddd181648546764009816a377400180d5181633b404280830162379c6ef8d1b242100165d180028003000c06a8c0b19da017405a8ddd1bda067400292330ee648940008de505e604340079510800300046058ced001200dc6f181d3000602f410a4009816a37746f6819d181633b402e800301aa0014403871b1bc2066c17d40059bda02d46ee80030172001404280870016379c6f980091bc60754bcb8def001a1c6c3b8810d12c63792006c003181633b418089a88013002405a8ddd1bda00346f282f31a0602be3ba874b2a2100360008085226e379a000cded000600346f280af1352002400082ed016a37740cd871b0e8a54420cdcc0b19da000c06a8c5500e502be05a8ddd033a000c06a8c0b19da0174403871b015e066c1808dee833702d46ee819d181633b400180d5017202dc0028deb05fe0c240cd8de3006e315493c419b83a6281a006cc0b19da000c05a8ddd1bc237dc1058ded033a035405e80b9016e001414586cd107a0c846ef86ab059a05d400685250aee53bc1d3840108365d84018805903f649e4bf48c34801b302c676800305f602d406a8df12776102c0068573033502d629c8bf1000a0a2c4e38146800707bc6f88003016a12ac1448df8816b02d46f681ef1be20a2c14d40b5800607bc0d08df080070aac6fa829503de37c403584470006379413d8c0b19da31b4002828b016a379c1208def0072104418092790e36021c00587711be6083c25282ed282e0c4c6f64241816a379c046829503de37c403584470006379413d8c0b19da31b402e828b073e090491980871be612940698299055d09060f78df105ea0ffc3b98c0b19da01742238c6d052a000c6f2827b03de37c42528df3010e1cd43ac80d1016a379c14582411bda0c443728389271e0bb41968349041e377c007853b02b10c4622380031bca09ec6368c0b19da017414a81ef1be212946f980870e7a1e9c1558df5095a37f433991ff04b2034405a8de70ca237dc31185210a566062120c4470006379413d8c6d181633b402e829503de37c42528df3010e1cf43fd84ab1bf212b46fe86e90b1237842d7973c816b0aac6fa829503de37c422380031bca09ec6058ced18da01741458085039a1cec91987810ff21c7c1808def073e0bd49f0875f07fe37cc6fe80d10c4a19cc05a82410ca20d9496f8dec85eb302c67682ab1bea1c7c1808def03de0bd46f84301807210444f542ab852a07bc6f8806b088e000c6f2827b181633b4636805d0516127c1578dfb037e034c14c8de7010a0aac919871f266e45ac6f742ab855e07bc6f8806b093e0a2c6fd81bf01a60a7c15542af9bf637f40018bbe855737b40d0c19d0342267214dcbb31bf50a566fb81ef1be20a546fc848d092631ec6fa429583de0c4211fc2ed000a0a2c09a8af683df000c5f8400d80ba001a001c003053a37f41c582ab00060a746fe844703de37d414d8ded052a379c13b8c6d181633b46fd8415047e378c9f0800c8557000c14e8dfd088e07bc6fa8673091e0a546f38085053637b413b80c300d231b46058ced080208fc6f181d312ae37c46fd8ba7181633b402e80050342318c40380310fae0dc211fc08500ba00dc12d81cb00e61c6c39187790e1a08fc92f86f305560d8c323880683df000c14a8de7053a37f42238c6d181633b46fd867112c6378c0f786f30c4618943c78df30e3e26dc99b8dee801b074c2238c0b19da000c14e8dfd04ee03440618069000a37cc00693371bde015c017839f0bf237c2001c003055e37c2001c0031bea01a4145849f1366034a157c0031bea01a46fd828b037e034c25185f91bf90a262c58dea800701a422382a1181633b41458dfb037e105406982891be217e46fe8301095e12a410a8df91be60bb41578a010f7e5dfc00187c10e4a1262379c27913a5162e47b819f1bb9111e2238de88933102c4f54447888e37ea243c06b01a6009c1ff44478ef606fc14585fb0bfe37f46f8829325890dc6017836d873e0e9c6f78df3081e234a189c2f315ed) (q (ReplayFast.packedGroup 6 0x1cd23fcc3dd0ede17b435385d90a364e0caf4450983ea14241ac8ad08a3b1fe4404450996a6098c5c38b41097216e440187150c2a44ea0fac263170e2d0446d8b9717ae4a7c5a984b90b7220243d98ba314f2244c48a850915920f74c0a81f50a3a1a9ca86913c9593098c0e08a2514f22dc409581171d6514261318b8716a612e42dc87ff0fbe28942a68b71022e228c284940916fa1a540a693771cee16045644bd791b62e5c5c786b104c62e1c5eb8daa91b7236c5c78b4104c62e1c3f386c50dba1b6c13181c1144a29e494f854d16a62dc409581171d6e143420983b31a0a089c2fa48db9682098c5c38a79144a1b1494f8b530db61f9c2a68b71077a236a2d8d1bd09721ffca4f96950b612f5e25c95fa979b045c9c54bbf87660ef4a788b709767169498b4b178b0a49ca57bc68f23792b265648263170e2e6c5a08af7162e2e6257bcaf717652c5e5cd954f162e56bc8ae4bb3a7221cfc42b8641100a4df43424a3b83fa17d4a1e82b9253e099451d9769137e11ecbaf4ac995922e645cb8b9b055e54d2564cb971736564443a88052312098c5c3855323d62d4a131c263159128b635994748ff7053ca4242638ff6098c5164a91a8661b42131c263055e522a3fdc7fb15de15445484bb18d6657aa548cb410ff62e6c1318b9715220abc5cc86db0d8e2c5c5d4c6492bf92a4654887fb17362ec45d48b989763098c5cb86bd25fd2ea61318b971736192435e883523ae56ba5d3d3e5136e4dea5d1cfb515a12a465488b7109624dc2548c4b10b86098c5cb87fb173615442a78b9916a61adcad988510d6621923fdc7fb15221fec131854f261659ec1ae950b16811fee5a085c30962098c3fd85c30b8a410c489891515ae2e8c4158b989747245448990430b8a170c56b86f90d6a098c9ae82af2af12b5e251819a8ff72e5c9e886fd0dfe2e6435a8641055e1fea255d30b03364a02131c4ab04c62b5c48989152086171498581a7306912ae56b84ab23522dc257bc2a124c912ae2558a918aa22e62255c4ab16c62a445a983b9144a098c56b8913122a1ae436491b9109e1f7c09b850d16fa045ca698a7902ba45324abc9570a292bce35886110b9e46348834aefac322e62255caf3173258645798b9904c62a445a98b4123be21643d98617071e0d7437e86cb15de2c5c2558b2c95e7098c2a895c495df594426983510126426c240805101ca4ca256bd619159350ac5cc4a918a9e136413185c2949f07cc2c44a4b853a08ca131c59904c616345be4263922a292c2668913149e0acc2698b6309b22d4c1318b71077250ac5cc8581026e1f748a185971736531cab74a4f9496134c5b1826316e21364258942b15a2165c5a983b917321abc5cd945d29d22e3c0208a7884c7292c26c8b5309a616eca158b990b1a165c2cc900b09e62e6c28a86b70766293c1319019171d293ea158b991496134c5b18b7d0b7e16ec25886af14f21c9ca748ad106a22cb40a78f5a94971a04320942b17321abc2c085972c3e2e6a51dc681146b12bc9344a2d8b2e2e6a036c06d24d12826b878b2e940319243278cc093ff33143218cc293fb128c64d49eb81a20ffa4f0d7d508aa034c4e9c5a32f01271e35886b318b5270608582d693670ae4b1681fd0d0611e49aa85f513663ccc07489bf84ea0d44a9549b3a5ae09d41ac926e935717549f580409353114c44b85030252015402694ea933b18f431b82990cd120d641a867692c760b434449518b822a223d3c7a712a238024adc0bf017a19a24abc5c3254e171249cc0f1038924c6c2683a89233150c080972091ef0154289919d0259239e0a7835f23ba4d6cbf14627887e189a3f7c2170d05189e3f7862691a71acc9c9458789e64ebc28a805507d200ac1d2839f0a7a150c0d981470b0e53d2434c6b1238120fe3209846907b12dc9ed483386ba1c0240bc5a1100f13ec9d147fba86219da144c2890d4e4c4a3fcc7b32f191fde8de87ab2f191f5e952863c8f9b0f4c2fa47c7929a53940a1943e8f831e643f091e68f7f05b40b981af0aed1e9e04889511e420984793425d8122097480047a3803200a4094479d817a595a3c7c029005a5a3c8dd83ea8f172d445a483bf16951e0602a92e28ef70b9ca08477980a24b8a3bad75923711dce96786fc8e9f0d7c1b78c268e7b127422c44938926508224cc4990916551239dc0b70182070a39cc1072b910cd6314879d06691cd62f693050bae579a393c10302dd07de281850103ed1c960e08fc88e475db4356471f8ca61e32386c5852a611c2e2c294610ad1001600286170c2a184465d46f3896a20fa330c5932f011946016824f04aa0a64330458b8bba0a221a4c349047916269c085f08a774d5402b93048a73194c37d44ab86be60ca23cc2b5305d111e944962d2702537cb45438b8cae4bba1c2c3df0a350dc634a939286db121424083a108c10c4e08b8a7486232dcc08b8a7a86132dac08b8a7286032c0c57e84b715e900360068e5d1c76096c72742ff899e121217dcf311db205246ce42f5999e5672157c613172d0ab6393871b0f1620c4bfd84b505590aae279981485371a849ce4295a2c60dbc0a693a923c90a2e11c9800848b091431e428988a618f2120c2a71f6e3ef43128fa6847f11f4241820f81d202920f7c6b3290d068635486a10631066e14f944c816b) (ReplayFast.packedGroup 6 0xcacbab8a291daa4cac7958fbf0292010c4f68d94814f0d4402c835929a64cac2c687410dde0ac427d83550a7e15044a685c32086171474291810a8a580c35a84b122da489c02193e104865eec00b84d90c72029c2f6864104ea079c0fd8ba12e8a5c3c50488350c1a303a0fdc1fb1412184ca4541fba2a62e520c1c5490306402a05ac36906ca2c1a02cc0590d9a0d441ac835505621ad4a5c80b482f75f0459940b58dde2e84bab86ef070602d48e08b44816b0cac6734059816a13ec02c857905620d441ac835503f605ea138c61d2ae107ee37786af0b0228ea0bdc6ef174102d602c82b106aa4f1c5a284fb0af21604158835106aa02d4598416da98a2e2a02cc16d278e05b4357835106b21bbc8de87ff00b216041aa85b3171905b61ac835105621bbc1aa8ba106a201642c082b106aa2cc45a280b5971614742d9405986b20d4499582b109f60d542a08b230a9601643778b3102f62dd202cc4fb06b20d44995854700d615dc1d3816d0a822c8c20d842306aa152c09581c1083e0fc40a682b10dde0e649e380b526220164bb097c704e207ec0f381fd132507ee2fa81fa84e31a4c8df41fb8aee0d64117820b23da177c31a8275256202443044059829a0d441ac86ef194207ec02c809104e208bc10592b10c1305f455c86b90c1102d609580b5128e3a9a618ccd72381264e4c99343173d05b627d835906a24cac2a3854105621bbc1aa816d034653bc1c1854b084604ac1959207186130d6973916296470d641a8932b29dd12961af97e282db13ec2bb835906a24cac2a385410262235c0b686ad094a4e8c59194ee9327264c5954a4783823efa252c35106b21bbc1c184a500d60ac427d839906aa5414b0185d527c2152c20d842306560704663920700ea426476a90a3148e1834a7e4b23883e33348d547a986ca0d7c54346ef8b4239dc36487a885630d641a886c50dde0ac42d08e770f531bf46058c348ddf1b1427d94d30b1a154463942b186a20d5415896e10dde2c8c5928b2918c64a7c59046efadc233bc94f86ef15561eacbc68b6916b2318c5c646ef96ee0d94bc691c10f561ea434586910f32450c3778c6d2f9133be59b8b3d16725afc631caab0ffe5d520bdc6b315561eac3ff8c630dc61db40bd8b8d2f1a2cf20bdc17b14565e3450b417b822e16cc636817a98c729fcbc68a6a85630d541ac96e106a24a7c36286db19de2f5ca1594ef0b020ac492c843918c633b6435826298c72ddc3598a3ba98a2e32158c6c50dba0c9c1a8835909f61b141aa929f0db633bc5eb94ef0b4633c42b9942b0b0244c40e096e10256543ca2b82b1147607f463183f5045e4ffc13a847b19e633d46768cf719f33adcb9a8f1e99ef33dc7dc86711fe933de33a866f1f7933d667a86b3167133d642488050b662cf2679d7f700ea33cca148a4299e75fdc8e04cf191ae46b40b64cef8aa21534a8786c509f60e641ac835127464c4c22985a311ae05b489886ad002e175497194eb234609b4050863b071613a2676cb1901c22e7a666c3d30f9a09cc2424875ad6a21d2663c2b30d0532de35e864f2e1d32ce659966b196d328627d857706b20d449bb932b277612941d3894d07fe106ca2b499393262e4a605c6cd09f61684c238e770dfa302c1be837f0aee12a499583af2a0a18bc0b693bb0052509c2ef98510cc9326e1af8ea88eab1d54402814b082a16e229fcba30e8216342e184cf0a7d31ee27d85a11cee1b24639d32b0a8131b62c0961498cb264c5954c63aa32459c2404c558dfa30d60d68772986301d47df42b78d8a601c2a142b185620adc474453f89f64ddc995853e984f54142bb4c0b89f6168473b86c90dfa57b40d688d697e753bc5ebc52926564dda4c9cbd7172925ee4bd899295935ffc5644183a9a616340c14bf18ca6611a5ebc64b167d2efe2d48e7e95af0dbc8e4428781e62b5a086c2870219231620488c49747113cc254b9b83524c3204bc199012d1246248955e93fb03d44fe400981ea00225ccc49d27c52e5e21588d4971f1b24c184b8781025f7a5bec4f330092dc6074933896c74674ba3486f8d6621ba420c6b310812d4e24b9216891f123cb7647a583321e925a0c27925452cb6366972c95df169cb3046f18de208ca568c05323a12b26093812b00aa4f924f5c24f0ca227aa48ac5732315244e3518f2c8dab133c1e9847c8d270d049314679877e514a275c4eb0b650abe357886528da203c34994ec84c707d45cc8263170e1abcb7c8263170e19e43648b4103ea2e641578b970dfa0d7435c91b910ae216440287b30b7258dc1c9467983ea2bba325d78d24ae4e42157c1f517321b545b882af2ac10a8e151864b0cf10abe33681f5055e2e6236ac66d03ea2e6415781f51732098c5c386d710ae201436a8b6325e257845a948db8706428a0fac263170e07d45b188db096657ea46dd6e116e21acc1318dab170d07d60fa8b8f0d62211c408929f16a6173c3088bbf0bc514268f886a323d107d694f81f506a62cb41318b871682244c48a8509172e1f9c36286dd11b62e6c1b2838f0f6220142d985b90b0216142588b7d29ae13ec2bb972f2b5200bc0ec91ba91b7245448987f916e2609453c8b7d2d0e04dc1d985ed0d4e1aa446d87352702027c0c5811302823cca53cc6c50b4239dc9e8866329dd236e0c881891cee))) (q (ReplayFast.packedGroup 6 0x1b342448b2f097b12e430f8cd8891319b41aa83511642122449b950b0b0216141ae86fd166512561a8835506b20654534448f829e30d2244c35906aa183c30b8b5516a207f415c85f50d0650f49aa8689082f2dc44df43b58d5e1cda1b1c6c90b2e1bf4a3781a70ee50bbe2cc894e856f0e1c14895f485630a7c1c342ada91e232209dc13b0bd909f620b8b7684e7053c072426d8d521a9c102c14302250566bc9958a82774e0410285f48167053c27794f92fc5029e035843512c90166061976100b1018e54080118f52004454a40598d9a488425f401186de2a0a007c04306b20d541a88259014e0d8c372800f16fa402c093872f2afa00a4011810102060044785805900c63d6a02cc05f26322df42e185cb1f0e16642ca879d29c64cec1c3944b01aa03ac70a8f7d1ed234dc13e819d006601647c2872d08c64bc4422848b07fe3e0a008c35904b20d5402180a7001e402c39780110f3a0d8c3728b7d024e040403185c30b2a166499d8351070e09b4014957d0046538c075944b01064c642d796e112c602cc33481590e5a118c97882ab07fe0014c0590eb224642547448dd7225e09f40198886816703543728669087209b404180b31d0238146808e891cb239c473d805f082a0ed2059c13b0166362c139846710621cc43ed84bd09821054326912e84e7438c13e909282b342446e5912122320174247413b84da0564244813a84db06640cb8f3882773d046e79125032e125409d4159810604ec6e78d211b22375c233805f0cea1c3a09dc08300ba00cc9198059244a3d04871909310960da49004063a2d21542008d3190b9645ac8058b7d024e040427982b71a7e1b341958fc8801f0d8c37282b1014e010c1ac8355025600442cc8595001e019c29b81591dde3acc031835106b205c474e806704b21e742df81bd230e4cec1c38ef901aa03c46888dc10002122c7698033033209f402c884502763bda0acc35106b205c41aa812b0dca05643ce933b04da0e1c6e0415986a20d541ac819501ca053c0b88f5a81cb0c2450f400f86a2010c1ac80110b3205c41aa812b06c61b9415880a7001e5de41c3938f037a0a7c2e589852ea218ec75981951eb6053c1848a511f623fe43128fea801f0d440218359002216640b8859506aa04ac1b186e50562029c12c800f0b9606f406a80eb01ca03c46e0826d1d3a3a547698ef91a2200040ac827d00663b1c179884b0e8a0ab2136c19506ca072e59d8a170ece2ce20cac7631429056674e8e951da63be468880010332017c13e803300b23bdc09d8887108a20c4782848b0e563bbc912853505dd04ee231846b0e5a3baa02cc4670ad5003e1a8804306b205c41aa812b22d22614044975104da09cc5b880e900b2034c007829d0c763acc7ad8fd51fd63ec47fc83310c4a1d8c51b400f9d663d6c04180fd1e363f547f58f9b1fbe3e8c02f839b007e003a02cc12b120a3aca008c35506b204ac1b182b1014e010c1a880590b861714304879d019e06940d381590dce020c09d8f391b82017c07f92c92ea209b41398b710e96437c834901721a6072c008413b86a2029c1b180590b860d642e2879d0c12033c0d281a706aa010c15881590dce4604bdc854502561b9403a82ed2d62065409d912d1e0205e4743975104da447431b90810c4a289209dc04306b21ba47828f4702f203ec09d8e8b0e8e5d44136875922424214198922c8dcf4604bdc85450dca3e3c7be86e900ea3e4cb58819587fe136433441598b8a18240d3812b02b23e3c7be8e9d0dce1ba408b87632e1e2ce20acc5c50c1206942a281a7032a170c0958159029e0c247718365167505663b18ee31d2a1d2407f8bef02b20da47254763822e2c923a4cf010ac63bdc8b8919b08a25d44267984e8ad712244224073880201ca1b1c2b1014e010c1ac835506a220d42c085990b2e16540b88b471706249c5158b33124a248c3b3814f16ee3d6c5be900b0f3a16fc0de8127022a4664a2583871f0e035407c88e723ba3c2c7b48f7d0ec609f41b187e90e9212242b548358562029c021835906aa0d4402c85c50c1206940d398132f7246045a38b8314562ccc3b3814f16ee3df4a7a817a8563029c1ac835506a222c44568835056229fa41aca6914d6192ca158a7c8c13410c0de85c48aa313cc8b6851485631b242cb86f904eb1bf48b9828728dd029e1ac83550aa20ac405393c714f9029e15882750aa20d542a4804306a2029c121ca290dca090a053c609106a2cc40538b26906b1d9c3258b808c132dd43258b24874f1f7ca5542b184ea15242a7855100860d541a883a70c122ddc5a582b116e918263048b33142a2c9c36485970dfa228c1ae95488c1314fc36485970dfa0d7428e8b810ece28a229fcb830ece28aa28ec6b92b590e9e13a854f0aa20d641aa8a7f14fa29b4158c6c90b2e1bf48ef835d26dd09d6021835906aa29ac2a48b3b1672285c2778bb0814f045c9f6404386b20d541a882b100861bbc5a393c7168901661ac90430b8a068c0de404380b20d440c183590dde0d5402180a704ea090c08b93c716ed029e021805905620d541a881832a2a0d6437780a684eb29fc3258a6884874f1c51540a783064f1c9c48b7680870d64158835100b2060c05383550a9e534c995858d0dde2e8402186cd29dd07ee5148a7d022e2dd2021c12b0706) (q (ReplayFast.packedGroup 6 0x5660ac91808fcf0194023981c8fc3059c2d193768fb7012c1f647c189f615023ded0cd2f0a40d2188c311144d0d861b080008f5b0d4c1c147a9a24a19c48494797998a183465f47558df63bc437e4279810a09e4919474b81ea13a23a4ca0113fd124624887bd2efd1d1626987318d12120407381ce827704eca1e94de8e570efcb1194ba8c4f1ac437141cf8902073c23e45b5aafa423229fc14f0c4d0e4630885cf220d0c2636585910df909962c09160839717740f241958ca61be20bfc48904d9039615c81fd26aa1eb434140a1812205fa021c3bd1081003e021835906aa0d4405096e103960d441aa835901425b84072800f008609940ca8b2f16fe2dcc3b38a2684e7053c39741958d8a1b6c0e08553032a09cc1c88a1e84e707040ca853f0256185475b827306121d2439841958256065459086151d6d14fe3a58b4c84cb0d541ac80e514f6003c53a80a12dc24a7c5388a6d0d665052088c6b1077a60da072c35506b2003c1328a7501424a7c53696e114e2010c53984ef06a2039408887e7155e141cada8a7684cb0d541ac80a12dc20d4402180e50222003c1328b29164e2c9450a87e7114509961aa80a12dc2010c072814f16d6010c1aa80a1253e03940a78b4d001e2de450f835903820d4408886c50a0a045c095954f04ca2c4429f8ebf193514fe50f81170c8216d4481853e8b6b1bf41ae872a82232cec535814f163d0396050800f00860d641aa835101ca16043a28111039729ac0e58b1e822316043a281110b691d1636284f30a9a1d522dac9fb143e0e4450a4111a3121b1494f8581022215342da8a690e5e553c53345b5838204ac74c8309032a0e46aa78730822305cc0b895b1022200ac06783ff0a8d03961aa835901420d44021800f01ca2ca453a8b792dc21d12072c39114e65b8407293e90b650e463ed945e84e3153415540a180860d541ac827106a229f45c08b31029e1ea43ed827106aa010c0078359168a0d445988a7d17162e040a787a90fc22e743e082630ba6248448e87ff10e216d4b3584b117421b245c7839106ba1becc0986411e665bfc5b380a106d90e46138835506a20d64021800f0f521f845ce8b45166229f45c58b81029e1f0413188712cd62e845c786c90ffe16d425887ab0ba6248448e839105421a1c320865b2dfe2d9c3cb836d01220284bce812f06fe2c6a3cbc1c10f2d1f065c08b8b10021f043d587ff10e20e442da82a109621a1c320865328a22e82400c35d06ca1c7c5d047e1966229f45c0814f17161f843ff85b5097212dc5ab8b6725e207bc5ba47e1966229f45c0814f0fb71f8457b85688f530d54007858104e2010c5c08b8b0b0a2e8436486fd06ba2d143d4940a8f5b0d640fe94570d1250f420b47a986aa0d44598835914fa053c3cc83370d2246f23cbcf511fae06bc0b84763a3624e623aad8070a811d2e5a5876714311d2624481c11ebd1d16510876716d91cc60a7872f14261d9c587472f86be1e5c252472b9d6e0e3c3aa87b08ad71b241cf8bbf07fd00f601e922b246d15461e99304897f1abc36943b591a23012138c355001e010c1a8827116522c7c59383b50f5a20041c785b3279a0d742c0936116650ed6428960084e31544007804306aa09c435783b50e6e2de21dac55100860d5413886af076a2cec3258b830d9212fc6d595d709620a8433a868916fd15461ac835506a229a453585512bbe299a2a8c04306b20d54539800f14ea29ac366855114da185c8ef8857100a4f3425f8a7e8aa31b341aa835106b229a40078a7514d609c43258a7f097e52bc538877f0c1e29da29ad46123950abe0d3981284e309c41aa82af037e5584483448982e604440158550855f09c41ac8355120a09c4021835906aa0abc29a80e4855f0d541ac800f04e215ac15786cd09122ce43258b77097e0d5459c86b90c1e184c9328b6f0e562dca29ac35506b2003c138856b055e1b3402184890e5e285c4fd85350a7e12fc1aa8a170d72183c309926514461cac513472f86aa0d6400782710ad60abc3668489022e29ac29a8a7f097e1ae4307861324ca29dc188872b854226cc344456b96da0c4c51042afa8720d541ac8a6704e22c3c08b8a1284e3003c021835506b21224a1c81150d9e0d44b7b856b04e22c4c5858b11162a2c2429a861d163a1b2425f427186a20d541ac8043001e1b3c08a9439091215acb7b88ff09e6146c1d986af055e0f2c2a8872b04e2098c5a8860f155109c6279851b0d9a5bdc47f83b30e56098c1388b3f18ca2e1430b84be8e5713cc1c2851b07965bdc39597610e1e09b4a7a472b811a023ca40890b2606243c47e8535124d1c3ebb0802f0bba53d2157c6cd06a20d541ac8043001e1b3c08a9439091215ac279851b07665bdc387872b055e2d745b08b5f0c3a14d425f8b68855f1abc157960717091cae1aa8e5516a11c3e59a8b37167e0abe30e82ae8dcf5fd4718464d802a5fb22b5c1c12dee23fc279851b20b24ef41f1864d0ad661244a5464d83825bdc5898b0b16222c341958a670966053c7a78fc72d8205c22b5c4f32ec253d49c0826d0aa305c406781af07fe5d0a260d1bd0ffe1eac260838e8a6b1614a3e44c1aa3a16ca25fc6d72a16215c1ae88052d25125606c9402891350e408a835506a22c7c24a93af0a960d441aa8043001e2ca45838b271642) (ReplayFast.packedGroup 6 0x2e4065942b09cd13aea1589f0899f125c14a88f8892f00848c495dc819343bc82085ff21b9008600f86b9097e008445b86130da221643d980c9132a133c0fe849711b1133e309806900ca4d5411784eb1331125e7da80a681931ae405384bf004222dc30986d110aa1c5442787df019602e40358065086610d4258913b0d6e032424b83d109ce19dcaf786412502279a24bc06b00ca10cc1d9843513625ca426788f0819312fc35c8021116e01ac03280a70d72184c36888550e2a10d4258913b019202e40348497057e08bc10088cc892f01ac03384968d6f184c0348065113a2214b9b81fd114208bc275c2a109d5008635c938d097e007c3ef802110fa26548b788fe804312fc35c806b00ca0084b428435052a12c4541880c80431ae406380b900d600843c882950d6d1e46367801f132a262c47c818d003a004c3c891a905ca010409348f9818e02e403586b780d207147d18fe50bfe3fda010c3b3014e007c28291b9026e23c414a80211322134cae285810b221adc4d148f1818e02e40338065038a352c28648b7803e032c05c806b00ca266c4ef8433086a0ecc1eb83d3136a139c8dc884f0fbe04dc4e1858d1d09223e1af905b227121f6035806508651ef68a281928d6f213442c91430f660e54150963c89d71ae4275451d8c86098a275c643152111161a9895c872711141c94497ab1651521d3c3b326090a5626c953c831b063414a9347114906361d3806700ca007400984eb031a141424b418d89d60e9c0338065003a004c0c68497825a224c2a79554831b06341d3854b2a7506361d38295018e02e40338065031a26e42a58fc92636224a0c6c3a7014e147424b80c7017206f40338065074e07142aa818d112514760348067137a1adc8dc95db10b224d43d9935d062d0b1e06386ad058e1dca275c4eb2a72031c05c81c5074e01ac032854f1d0a2e6c21a44eb874e031c05c806700ca13ac0e281bd0aaa048c44944eb874e125e2a58fc8874f0a54053806900ce007caee83a71f3e3c4c24b893305e650ba1d3c2952bba029c06380b9038a007c24b83a71265125e0348067062e0d7428e43a7803e50bcaed835d2616268a14ad3ef29960324063951f0712029ca8f806b00d2007c49989a306d240bc1d340a792ca029c14a94cb12f90a5614a8977014e032405c806900ca125c11981e7057e07f49a18972892f029c034806504610a5624b80a700d20194118829500d601a43de429589d60a5224bc295014e01a40338065092e0d7418b892d046213ac1ae83a6892f1904053806b00d2019c24b892d062e244c43e888f0dee4eea447c29523f2260243ec29500d20194053887c89d7183c2754497852a029c0348065092e21f6307823109d725cc10088f8892f0bb44b28401014e21f406480c700d601a4033806500b613ac1c486f7046619fc447820d2196430c85b8f351b42067c24b80df000d223e034903489d7029c1d3c06900ce608a14ac97d014e273c36e40a7814e0e9c14a8965018e02e4035806700ca4a7c191843312fa223c0e2892d0766352c89f884f1caa1f7c4b9850d07ae25a2053c3a7101a0a5403288f10db625f435c80a709622a0a1d3c29512ca0e9c4bb806509b2029a14ac965253e152c4be888f12d20a543f288572c010a5614a8981121a22dc4b543a7852a26044b28943074e4a7c4be86130b2e13ac4064a7b8c8619da1d3ce851286259453d897d0c260e9a53dc55b22610e9e14a8981121a25ac4b28e850a9e41542a5888f0dae35344b4884f022a0e9a4a1c9650b02250cb20897c92871ae430986d1109e1f7c2c08295130225944868e850a9625ac4b4888f116f228c45b835711f10a564b280cb019201ac033801d00261b9414a866d14f6203453f90550aa6152c4be888f12d22a042c0858512d613ec9dd892d0cd25edc324894326f222dc09481171d712a0614a8a7b14fe25942a995b912f929fe3728e850b0254a4adc89ce94f70a544b2854f12ca3a142c095b9253e25f214ac97714f629fc4b2806b00ce203494f897d0d6e46e44278799150216042c2896b09f64de49dd8943052a24b2540c965253e25f440686b72c7d29fe4bb8965116e4a7c4be86b714f6203453f84b115022a0e742858123412a064b2854b111e2f344b44a7f92ca4a7c4be86b700d6019453f854b2372223c4b4884f022e1f7c28683b3086129fe03280a694f7259403284d90a9e029a4b7c6b12b350d2e356834b2fd123164628dd312de443253bc74921dd0a6631b863d05325fa2462cd85118a3712539d73f0a222b42538c6c90ad6150a534c37f3025294671581791d6119d63378675212d28ee04594fa946f29b453d861b14ed289612d8e34941302040438e108adf15bc253979a940303041a7838693ff1b342a1958b0d5626ca4f6c6b10d66327a4dfd13d0a3526ceb5895269327020c5a9494f82e2044a4a6c6ad0a03140c280802e92972f94621835f1829251e1af8a8a926f00ec0bc9422924f3ff47f386051f49249625b867b0c8220ac2c090469247172c0d485c2921709142549358920b137c3434903842208aa46bc5130255067646b8197033a3d4246bcf0903323c52458d1370c7122a64548d94910f3b741a64845a212481418c4835835a0d1c46b40638176033c274401180c6004454648318c1e55c2400c09326f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20aa0f6c43f03d902e698180b92df5054e0a98c53097e31321d7d73904761a02199c6c11059054e4e3815318ce315c635970310ca21448db877482a7271c0a98603065f1b4c63042a9887e4f7213cc0070ca61a04b9c9491199218dc97986a10a71054e0a98151138e316c63c8c1f09de09e463a843f2cb21ae42e99277209509e632989972e721a04150823b303e2f0211dc0070d9615c497986f882a72ff45fd860317f1054619981512a3e0ca45a4415186660544a8f83291699054624b832f06660ebc4e3867d0d6e317c60d86b71312263421f885f108e21240aa92e90fd2208c38a88050c82191c11d96a3105605440a985810ace13c49408c59105e24941e082a90e0a09e235bc43f077e13bc09b87e30fba20a43f4971d2d7a159a33ec497065e3174b379634892f0cbc4e38c7518ce10fc63b885f104653821d7c9c717fe2ff45fc8bfb180210fc1df83af077e10fc40596bd27b90cce1998c5318a2311c62686192ac10cce197833318ae317462d8c61087e125a31fc833066d18060a881532431125e62f939b29c10cce1978332875f211c0aa87d30cde11b2199c333077e13ac63e883119050cce6338c7518f231dc21f8f3c865f271c1978333075e31446238c4d18321834624814d108e07bc38a858110561904b4d867c875f0ebc60d83af18b60cbc1998c5f0c1a315c300814d138e217c007924b15ce1294384883b17761a74320863f0ae10ebe24b83bf075e180c24bc497066518fe1ae83368c0318fc5fb432f865e1e2c3538601138e30646268c510c1a18dc320883b0cfb1adc57246018c020cbc27689c70cfa315c62f8c5b001e2b9c60d87098c1a25bcb5c84650cf119f633e84eb0cfa180c634467d892e180231fcbfd0c7e2fe2300c0050e12001433e86008f171a8cbcd856f260d19f619784ed2c8e1bd231fc3bf12de30021d7c96f18d10cbe4e3832f08720ccc1d78c4918a2311c62684ef0c1a18fc5728c190cf320ecb5e915e8c7f313462883550f1625ba1d7d67f08b20ebc31f867918be316c306800f15ce271c31c86411076306a33cc9c70cf2319c63497032b3519e630184968c7f59fc22c802d0c6646d400791a686670ccc6298c512e2a3132199c67d000a180430186f4865f0cbc199800f0cf231445728c19189a18344e3863e8cf3003c33e89c7092e180c62f8ae71836183431fd1bd106e51e4b4d4603877e58d224bd6cb16a10cce19780050e120f9433e89c7000a1bd430084ef077e41c42678f81092e0cc419990d50dee18fc88185cd0bb6483cbc9860321e9125e60186b90cf10cbe24b832f0d8646d4a31865f001e093a197c005065e1c26aad8c52865f125c33e83e5138e001437a860109de0efc86a8f8112de3004641832f0d72173c90746f5800a556c63c46b786aa2d2233ecc6718ae31a4b81896e8c03556c63044eb877e25ba267d10121f2158c7c04497852e003c127977b03c2332a246c0070baa114c31e824d091a14041f09304891b114c2ea863d068a4c4a245c09d0901111605694db009a146a1b3c0ad29b6013c14242f1af76039c15f42c7a76615da106cc612e0a31e20e8c007254906360038591293609d409ac5910df1037e00381f12de6176c4a640c79f6a1ebcb4d40b98bb65f0a053c6c900d74ddc0d594ee80d316849e840678b221712032c6c32f021dca02dd1cd0b7100860038a4e803f606c9fa401d880e3f8a003d347000d004e2af8458800f125c010854b03a2229406380b900d601a403280070026071426781491a8e34f42ff9734802700842a78496800f125c01080070a9e2032003c2c7092e008405385531372001c2dc87ff10121f7c3d994ab139224344fb978d0889001e35980c7017216bc0e280a7092e00840c6801f00d601a4033806500b600740098553114a21fc1068fa11e1e3a8469e848b025a037c191893b026a001c1b391c0841b125c01085530d66031c05c85af038a029c0c6806b00ce0074009820d1e2e3ab4096832312760bcc8e0420d892e00842a9887f018e02e42d781c5031a007c032801d0026122c2ff8eb70ef604b4191893b041a0bc47ce8d4f006e3042178c4970042154c49d88a5018e02e40e28067026a3c7a163c4970042031c05c806b00d2007400981bd0aa6152c09482c7268e22944dc81172a650b1e45684970042154c463854b117606342a7880d0d722204b1f91b910ae20142dc848d0b0242c442686b310f600740098129018e02e40de801f00d601a402d8323116613ac09a82c70292037c7508ead041a001a163c8b32286031c05c81bd014e01ac03480651a8e34f4302860105e60bc46ed8d511a861c2446586f509da0b1a275c0c7017206f4267c06b00d2019caa94497831a007c05388ff06460ca4499899f285e0d7c1a78948852b1aac28d41f98b1a53ba065c20126a900868c480cb0042278c14a806500d6007c4cf8435096210cc1d985cf00d2125c11781f91239125e15082b913e2183441c867c852b278c2e78065014e01a414a822f05425c8a14ac9e311d60194035801f133e10d425884330766029c0f385e71026205440287b31f6a27c414a85b91019032e01080a7019602e4035806700ca125c219843507ae0f4c25884cf09ce13ac35b89b90d663a14ac5859728aa27dc475864928e11ade24b84cf00ca01ac21a843307a6) (ReplayFast.packedGroup 6 0x2840a8432581ce02aa032c065064a2cd2032c32502a201944e396a5169d001e0038a7290c3001c4df4855800e28ea428c00713fd2136003894c8a03001c2804275800e09d241cc00713651c3e003870e9067001c5684755800e1d5209dc0070275016600380588957001c2554831800e2782143c007050d20be00389628ff3001c3fc482d800e4a4a3ebc0070fad1626003858883ef001c0fb478f800e1e3a39cc0070e71205600395008f8f001c3e34723800e1c8a1c5c0070715204e0039228901b001c503480b800e5e5a0cdc007033504be003812e8ff7001c9c047af800e23a23cdc0072b0d038e00380e28f23001cc12478b800e486a3c3c0072f591e0600390ba8eeb001c7994447800e111a3aec00720091cce00397c68e2b001cba54709800e5db2262c00709891c1600397608deb001cb7946d3800e59d235bc00723751a7e00394de8d37001c3994697800e505a33ec00723a519e6003933a8cc3001c9b54647800e4dd231fc0072681186600391828c07001c97945e5800e4612069c00701a50f06003914a805f001c0174333800e44f20a8c32516ae0c944e386d316a1019603280a18d865072032c0a100ca054460f8c2506a62a3c1998007069e134c3648b8f0b2e4c2c94083792ca20dec329933b01261202199ca3d18320efc08b850d0fc62044307954682a301941928b570b2e4c2cb06835d285e2c2a050c0a1183601944e38c5f237a1eac7da835115cd0286050832502a229b450c89c7109220143f2811728b205345a794ab0b662ec45a6858109da15e2192c34f00c90546a1581508567045c50c41f58bb65ada0a8c9c703ea0544611955918490546032815119062aac3d58fb506a22bb20a8c065064a0d3c5aa40a186a601961598151014213ec2d0954f00c9054605084f10142054419984fb0d921684bc7978127c20f022b3c2970a7114d6b01857e89e316843648bf318f50f06bde8772866f001c36586fd06fe4532199c0072936164427d86c90cc24532159c6ef014105460a882b32a3e0ca459a42b3938e02840a891c106ba01a20aac239066905460a880a1138e05546418c250b4246f43d58333178a1b2c37e835d05650cce42f924b094a053473b42b396ae0d54b338aec82ab02842d08151064a028415981f5138e55445e186cb06661a5c27d88171cee15dc63e814d0872055442f8641249618fa199c00528d90c96b8a81f485670acc9a38c82856707d44e39559041a25ba0fac9c718f2218463b4151864a5b2c59040a182a20acc0a8954f014207d45908b4d166a13bc4e38b5114da053c58585cf05861b0434f84a483eb5b2c0a840a182a202844e3835716422d34277954f1616210c16194d503e90cbe35286a9059214e48d396fa82a3271c0a8832f18b505460508151064a0ccc00783c1138e0cdc63386d318d50cde4e384f10da60cdc5ab44f195d631bc54d814f0a6a160436486f90c82194ca4b8c748783271c1e08357092f1b4c5ab43c186ae2d4212bc2572a560a5c37d433789de0d5c3698a9f18e2053c6d5963510be1b8c25883b30fd21db42b684392be611fa199c325014205444e38333066e0d6c5a6800709de52c42699473076611f48f1843922be16042e381b930690cde1ab83c1066e12fc635433786ae0cdc25f8a9e8783319c54d8337829e13bc42f94730fd20ecc2b6843921350cce1aa833316ae2aac427962686670d545a84325938e2ff43698c0283db053c45193a72fc5028605081ed05675b2c5a541ed814207b4a8f83252d962d544e396cb169a547c1598359166a2b1ca1a832706be2c2a159c4ef2a3e28dc159832716150c961948b2083db02840a889c703da0c941998b55166a57645634333938e0c945a689c7064a0cca159c14f10be1fec92582b28667271c19984ef0ff616049e8835d23822cd2199c35914d90c961aa832518d23074aec8ae8864b13bc1e0833718460c945e182c306ae2a740a784a50f36173c1994325864a13bc42388d3102204549d681e727e90cde277884710be20443f4924b092e053c3fd933f0b0210e441593d10c820d74a4f833709621a6c9af85e2892f13bc1ab963514c62a3c1d996b9229219e21e0cc77183e576457542b3ad4e5f8a0f6cc0117d62c841aa95d915b9054e028875c814305440a98c5718be306c5fc8c5b18c218644e388470e2a028462e8aa90766003c57382392276452497440a198b6318430c95a317761b2c4e388490ed6211c38a81ed15ce20ec89d864109620acc0f38b4b058a0c8c1ab93ad152e04543c0814f01421212159c787102244d42f282370b9a18e20f6c3551695054e4e386f502a631a4aac8c6a82a700144e386f502a607b427786d3190630941598b570d961be41ab85810ff62a7a159c64110762bb41aa8b5683db13bc2e781ed05864aa20f6d55b1789054e6009559180505460a98151138e07b46248bf7188e0acc62784ef0782553c5dc43c185865352159c0071832261c36186530a7220ac1ae81b501720a5c13283c118962e3c15986870962016a1e0c00711c64d04adf4265852e5dec3c58ede83db054c0a889c703da315c4218c5d17f2306c21f884710be412c8e088290fd20cc4b5141ed82a605444e381ed10860994301954f183a2ef41af91c1183909965fd86b717fd07b663384ef108631d42e981ed04ca)) (q (ReplayFast.packedGroup 6 0x45c611c60d0e57173c3954c1f905a1a2260ec4d9276e248c9b449e387ae278a60dc7fb18331c14a7a4c118d9604d2602c06516b10dc61b8946c95d35a245744c01853a1bea574c6c915d12ffe4168686889311242f24bfd8aba5c825fdc3cf0e112fe68c58092912b22549d58bf7824204743fd47e1ac5a134ca58954d0e8a4a14b21899524ce0af4254802f01a61f842304bf3a35657b25f7c98b025129ee25c8a7a97d70fd486445c995ba153c26c9711124606f2255c597171e153c26c904309561722554c6a515520fe438448ad8b5622b2159c2b314d92f4e10087cc851f0a3c10a4bbf92861a2254bd2d7069927261ee85f4926f4eac42d89c91129231e5df942684eb1b2413a437586ea231a478c32311e1036e06d89368f1f00943c749c393862a5a4e7c511139d2f362698484977f1b245df4b9b81e62e6a4cac5d7132928260418a0893db1abc4f6468b89ee5bf21b8c68b06e121be1dc886e906313ec41844998816126212ec2a104b91e3e00c878e978f13ec44b47f990b61fe23c5d8490f152f0e02695e69763436c6d6840721a9258e4a4845b019e04c44b14a87a55a28ce02a83ec89f31aac27c84f70dea0baa325c8c317da0da43258ba494030f141ea8722909f030c50047eb8d565bf416488ff070a1c223d4c2a724b91a5635791bd109e1faca3686950d7628cc5e98bb1150d19d633a87a8908313bc4204bc18c1e32f2137c26f27f509d62a78274977b0f5c8b74a558c1e29525ddc6130c1e2ad25dcd3632615132e26584dd164713cc5914bad87ae17d25bec6a70d521a840898b5f836606c437e4b5d8b564b325a9c1690af92c8e2a58aeb0d92034c98785ab0a812c362a0841b0a8d2bdea6685ec82cb0b541bd816506992baec0987750f192ba64ae85a10ee52b9e1bd981295cb13bca564addaed252f2568c3d9078e1c222c9c59310592ae62c0932c955f00ac27e972095531aac1659720953b08e47d4415585860552547c095151d29ce3508a72953711e410a4a978b322342413c82721e636c42078dbe952b5dcc6ce840d21652a460df8a62951f045c0004a8dae5e274a541c12b00012a06bed83e694ff08e4a3986990e31105e10d8227063908ee0fe823b06b20ae420b8688936717ac4d94a738d4e1644613813494c726240694a4fae7e04a211dc1bf0d0208ec3414a4b931a1a2251fc533064128f63098a3e947708d4181822e946f29a45c789e7140f034c4ffc2bd305527de2d094ee93e313fc4da49e786fa196c2b849e3a96a17d427b84f913a5278634f85f093bf1b340df85d526aa4c144df94552c5a274c405880d07460b3414c49d3ac5a080c01749cf820e5f2a4e4c5d70bb223fa273c0bd01a2139a4e3c4af133f22cc2e34833933e1dbc0df85ed0d4e1a8441949c389e615241774417a87a17d49aa8416937f1754ba6428d84a20a34a2749bd8caa1cb24dcd19b0a4a5cba4dac6cd206526ce28786ac856306b415849b1ad2e024a4d1d6c123b1267e0df85f50bde266e1f187fa933306fc4cbc02f0ff626561e685ec932306fc35bc5f5079a1ada0acc5d702b1263626b84c701a5262e8d5973e91431b2c1bf88a0931320b44994987ac86134caff8744875f194c1d7498194d22e3c4bec82d01a6135c3444977a3565d324b9c5ad24a21284340496b878e1c524b4c0712e852596279854692c7226c253894892bb13ec4e949578bba18e24a6d77b0c75252627a8896836f05140db494389961374069493b86fa034a1b9c37306ea034a47fc12511fd1de623e87790901112694280e7089124b65be892c926b600c28b48cd837e134cae2882f119924ce26f8688925b0fa498c48339066146a492c0572d192476150928491f313d447c4173820605ca486c43f2c7509d62cb827491ff047c01748f9867a4b62478c21103e208c2475c2a72ec51dde3bb8c7900ca321c6128bc511d31ac4b1748d98a924c62468c4f3201615244ab4777a8721dda466c4d30b951dde03293c7178d1d3e1538776876b0ed45d683b50e9e2faa1dac3b506be23445e345b58b6a5a5a465d46304a9231e16681b3035e0cfc19042f5812a0bd243fc6b1293902e632980b90a7112961af815484cb1b0c23c84a50d11019603296e104c9129626b812e84cb09949a3834f16ad09964638b5704ca21fc4638c2518f21ac40bb81c10dde1b8c3b6885f2496300c0bb8c6b029e1cdc252817d022a2f140488a69064605c449548c7918e12fc5a848c7897e09940bb887f0382231c5e0832314d21bbc5fe817718ce05c40a78f4e892f1b249a9426590fe099424b44c18d921302463cc1f18f2577c5fe4497892e578c8de884f227e2d5a24bd5e3092e231a301c6f90c061a02463cc1f178231bc36584c084cb0d5c54f84bf153502e613280b8917b5fe437d48bb8666145a13ac2750df121f6358887d2e0113962e384e50ee522de37f81a70f8922ce05f80cf037922b62d480d28923158c248446b9fbe3fbc7f54465915a11ac23384651cc111ae854846b1cc922b673390b908d242aa452c019049d22862ce86fc913b5ebcc0981748e034564902870080171dcc00586fc910b06c42a340ed846203b41164881846222f411640ed81da01f243fd1a900c921ee1498a4a82a308b4517823080cb019460d887b18b2054436189c7098121f6b5391c090f7) (q (ReplayFast.packedGroup 6 0x18c230ed347160a4d1c6618c17188a54245f44589af760afa0aacd5f298618741a78589076a0d543bb82010cce4d1c63f88c515da2f1460185d302a918766af94c30c3921ee17586a9059233ca30ec58922de1dda2c4cd5f069e1624100861d298622c230ec87b0b120b740ff82011abe0d3c1aa83fd12ae530c0f383830c3a00144884957a5c633d41f249119a5235d45d848b187ea4d1c1c18d6690f7357c6b985899abe530c1a783830b12199c692485787c62fea333d3550cce0d541a783e50fc60bac3288c128007000c0c189108ccf357c1aa87e305d604946ab80ed051e21ec89b89568b130d3c1c183550b12199c9a383f50e921c7467590d710ae17cc90486a90bae0954175906b189a5dd41dc88b121ba1e246158c952e1a2f2a458c407080636bc8748b9721d9199e2c48355069e342c00287e305d60ff433347e386aa0d3c35482c9195e02f4bdd8d5b116208b2333c383022a1f8c6948bb1172e43aa2c4c34f07060d5414a8125023e317c9a3866707ea1c742c4885698bf0a5408f812506aa03b489b8c5f12b601f443d4d7581de51126b9c2e9201535c60d585291135199e9a380c3018a199a6abc513248e355a14ac29505d5295627c851a8c3b25ec38e861d14a935be6b182348de7324465d8aff187a0a9c3794d6b981e08e457f4cf587d61a8422845e9a3de17a2673c3e92fba1d742ed8ce699e733d465786392f7633ca6aec3831ab935a691a88d50909359e38e88569acb157430d81c1022231426b1d65d057e03d42424d618bbe25d2318c1d10c62023462f4d5fa9a234ce1a783571a650ff69f0894d07560ff44ce400381a202fc00182bf03b608aa6aec55d214135566aa8c069a37350468d8fc09ab71b5c8bd822c99eb256c36b8cf5053a08aa6abc8d50b95199e3338d569ab313f4ac64d57811a0e0c4f788ed12be27e44f9871d27f135566158bcb15ea54246494d53a1de43742068dae9aa35d3c60b4c4d994631346044d4d83ce3422695c5fb0bf240da694cd2b1a52433c20790d89a57436c69590e69a17080414246518bb61146328845099cf26740688cae8c630fd40e886310186339a665c5db1a0d17a630785e88daf0a4c15f45e992f61c742f491510dad21ee43d8d0b0cd1223644684152a86370a64ec36923e9326664c8ca5096e322253bcdad21ce102c86d4a3d800a1d241fa910290af001453b47e392f61c74461861d077a14343f187e51022215c9c386d09423284451e8c9e98cb303c65d8c3d2e6632fa5eecbdd2b462f825eed5a32a062f725f6c6b110ca203c00f860d191e2fb41df85e78b9e179a5f6cc9d19492e96164828e9187230c5f6836506d22e925f3c865101e5b32147c235051e08c252fc9ed18fa21944079197199529760df8d0913c929569a18be728d928f61dc83bd192128461dd83bd19112836476823912bd14d62928534941744cc63242ad8e760ab23cbc7971416296c52f8a5694171ae4505946d286a28f2505ca5d14aa522a3cbca0d1416490450846138c261e5a6a5c97b22a61c72521c075040e290a69fc79d22ea08d266bc1c119ad1bb68e08c448c974d1c3cb96d50f5621c4bcc85810a8e1ad4376866f182a5e34621401180221c74307864b022e0dc2523c383148d34f606680bb19e934ee3538d750665183e4bd860f0e3934de1c190a3003e25ea699c38303824d1c698c71d1f7d34ae20190d49a53102420290d09a4f033467e86f09a4b0fd4690d3470e3a1d24852446588ca347668b8aa49a37101c7e14883a9420224045920700ea52344414d17980e2f2c64588e718553456a68855c9a2318444bd4d0b817e0afc3784d098d6248fa4a6c3ff0ebe4f84068894c9a0f5dbc31b4d038056340622b97e099fb033405d82be99f70334ac74cf5857e60e2679d109045533c6364865d2ddd2f0638495ec8c27184c5e04caf849e000a653ccaf17d2329c56081ed182d33be6ba883899cf176c62f91910cd11146228863c9943152c1e38ca099b30b0c11c864f066933266648b0488ab11549974ccd93da5c2a665ccad198a5e8465a472b992a32ec3958ca499932b0417a8c96998f0efc6524cbdab2232fa63ecc7d197d32ae55f8ca5195a30543b38a5a99430fe42194c9b8752150a454c8a91e5524b62a488d9255a24b2642c54911b20e7c4964c818d621cda63ecab71952303c2478bde8167330c5f1957f016531de6318cb4893300cc24c4a9fabaa00ac22f4625a23e18948414a45953e314c6308a45151e2bb263ac5631b9931ceaa58ff2898f1a2434184d7098e0a7c95587f501a531c694084a3177131b62209557080e38946364c6fa7c21d7c9d249118e5a2672480c90112223b9a636ceab080e3ab2634c47d27c2209a633c02b07d531966418c53096e31c261ad7a708b123164628c348007000c31c4c5f8c7218ec04781d098bb01545274c1380aa0faa059cabb1946304c0598caa8c4b18948974c5b8056006c094426984d25992627c03500660002462cd71189d209e41388c498af37546e486251afd2a5654a8c5698b30f7427046758cea44bc84a86732245315e6d090c3081642da628cc9919b65052627c64f1909313611c8af8989712cc64a40438ba2010a624c2930cc92fae3a48bea8eaf1d5c0a54c478d6236aa34cc6b3108e51cc40886990bc530d6ab38c80984f) (ReplayFast.packedGroup 6 0x184ca36464d9856192e1df959a85174d1c6208bb515c60a2c5fa4617a68e2c1460b8cc5188a2fa4bba87ba8bd302547e5458981ea16222aad6e91889136e1e388fe87a3144c2aa43c5a7c24b5431b42df95fe0b7c61e8bdf06d232fa1b8c7a70292254a16fccbb286a30f20e3ca57193e32a46078767156d05561c58bfe81675efc3414075a7c225340168cca802313dc5d8400380060d541ab807505be0bfc05981c709a24b0c1ea83c50d020af40e7808f09521c2441682eb0dea089494f84d10d0212a4934862f011e1904150834f06ae05541e8801107a207044f6814109fe481c50086b523ea290a0e3d4d106e2000c03a82ff01660b7c1aa835709b6134c0e39235055b012c3e18480838f000c03a82ff0166136c26994b1069e0d541b882df06ae071c3ce88b302a612041d083eb003207fc10a822b19f620b20e3c777038e0ab226dc34f06e201d417f8777038e35721b8c07520160d3c001807505fe0b7c1d9838306ae070400f861d03ce17a47df42ff840217bc35482ea8167136c94f800309b60d5c17f861713da0b7c94c800306aa0d3c05991670fb61a0401683a1199619041b840b386ae070416f807500060d3c1c18355110618740f882dd0dea202c40683a319961efc059461d974a0baa30bc4db00ea5bda26dc2df0006007c26d83e52d1e080414744db80060b7c00f84db0c9a4b94bee828f05ba20343628075201634ca26dc201181a172a264d3470e39108e40682ea85bf0b7c94f84c922de0d5c1a7842306ae0d3c8b782df0992153c26d42dfa2de534416f460fa88a089449944f789ee368c20690ce89ef104c2028da485bf0d3c1ab835500060b7c27b87770c1e134c242923518d1183e3bb81c70706183c84c86171421183e3bb81c7070643543bb86951421071e68888c312f60ef40e344f78706345430e42df80ea0d3c1c1835714aa4d1c0458089016e030438e88c9037a523203ac35705d201d402a84f705be2eb42f7962d025210b41478101083a562a16fc35700ea0ba427b82df069e0e0c30787a3085a187600890a08c1f01d427b82df07660d3c1c18513131e428227bc07500aa0ba400183570b96155428986e106ae01d400182e900aa172c2aa84f71aae000c174807500aa172c27b834f0a26183c46692e5051d183e28983b3038e24422e5d62d013601f414744f780ea0d5c27b855598b6304a27bc07500aa0ba4001855500ea1444289834f0eee0154174800307060d541ab809b051e08d444080a5005a4b94150913723da077cc2786b51a3e27f423a863912924d1c38e8cd70dc61e8430e9243040e5d020e3c71d038e25ea03ac00306ae01d417f82e9000613dc0238555813601f227bc2e906ae1324325407586ae1324174834f09ee01d2059c6b5268e00444f686ed06e2490c2c0864f26ee02ca27bc5f5253e136e0088a4680eb34543708074899323649a3835703820d3c8f783831a610bfe94881558a9e307203ad3470e3a357200fc04b22ce548403e400382aa0d3c1c1807522f234940aa807522f20d3c06580030a9e079c6a5891080070554065800306ae007c03a82ff06aa1f8c02a8c5b0f460fb42168d3f297d000e0aa807522f20d3c1c18d25003e05541ec807500060ba40f88d3b117d000e00f815507b20f441ab807505fe0d541a787e3023e199c001860e85ff01ec2149167115101d60aa94cb00e90b7e370855906ae0ba43d1842c80eb0d3c1c1835500ea4d1c1fa87490e3a33ac1b8407585fe0d3c1c1835701960044850807502aa032c17f801f08521e5a03ac155003e0ba417f83570f4610b41a780cb18b601541f689a90252041c08082df06aa132403d8074899334f467986a12d8510b6214828e80eb1074ac5807485ff0d3c1ab801f076605541eb898f03820d3c156c3831f7d007e0aa94cb003d01d603a82eb0f46356a00fc01f07ea0d3c1c18d20803f0ab40aa916f069e0d541ab84c903ce0ba44588d4b085a48d403d82ff0a9e22a421089ed237a21c426d85450b021634bcc8613003d136e4f683830356461ca4694d317da007c5dd8c7c885b0d3c1ab835502aa0ab426482e90a9e0b741c184f7085a136c6938433037a18241fc88830a6e14c42c6894f0de913de17f885d2e25007e4f691bd10e2007c5ee8c7c885b10b42e185cb11520fe42c697c30f3a256ca23863a89931f8c1568155069e0d541ab887b246a01ec17f84c90f46229c2a788a90842356cac580748993155428a93e50d4e13dc45484c90e7a2672454c923037a172a43dc2ad06ae2364325c7a3051d0ab61a78383055a34921b8d3470e3a46f437188710f42514430e42ada2de0d3c1ab837111620ab4211c01112210ab60aa916f06e222c44f6834f07060d5c008879700f2108c2159347237a0ab44388c650fc6079c0f88a5f17ae140469b864b213d1f8e3f182ea8f2f0d3c1ab835500220e0c43d81e70f2e22a45eb934719563334653479793da1e5a43dc355069e21ea458c2950a3607c40ff8d3a86e30d3c8b78115118a0dc4458891187064282462d07502a922c6174815522de0d3c1aa83570a9622c2307c63119e50dc6461860f06e21c72458c7a3116204a403c828e916300443d189ed0202041c147807b0846356c8de8871268e01d435085470b025e6437640758b1218e4884822c8023004403a46678bba)))) (q (q (ReplayFast.packedGroup 6 0xe446aa44d589aa310a180c3011b562bf226ac4d5187914ce364853316060b2c5f94b03a6122c0a5f2c4f30d9257b428d92e5255a177a5f0d159240a1bea139cca9156e303c1398bde953b2a748e04bdd870222f251cc7731463069c37e48219472296c5078a311482208452c4241818603144bf88ed13de27cc332824097972ee49858597019e4b425dbc55d18f51d9e5498a4117ea30dc3b38c3297532edc5714aff95ea2be46118afe8c9b30f43268c32957f2afc60a8ba918852f1637191c10f663ed456f835f15b52eee464895f127a25fc47389ca976f2a4c17a8c2a97632b8c56f8adb14ca239c57d4ba997ca239c6564ba590762a4c5208c2b184e30ca582c6390c76176c22c453389fe14cc581d24f0df92bb60b881ad158306bc37e4a9d94720d7c5184739805e1ce4080854094bf011c1474a558b4e5e02523d2f70df10136af3804d041e029423e80bf2b81230e1e6820106464eb402a82c5020e1b2c49b8bd306ae3174094802302020c6c1bf87cb171e230a3e5c6a70d9604044da855d118e31c43e582ba94870f3c47f4a0190ae59da140c283050240f2481c3611d750f2e478802e856f1b34162802f04220c6415b831c813b0d5c36682c513ce2e3c534877712ee5694069882d131a120423e9235013a0f2c01786f51205276e9d689770de9275e36682c513ce2e3c53486ef2b4a275c3bc898d002a23324ebc4d125860af40e74511824a047c28849a991421dd24cec2bd0aa90ade0a282b6931f17349c245c98d9a172449649878426085c8f987ee92f70fe46b0491389b26112427d4f32c3a2f1a349c84f0a021f5a18bc2e912d2085c9428357042607fc16281f119de1a9c18b868900ea3454bde88cd131a06ccac5431789a207fc0f882c506ae1a2434088cd057a085c228838b027e244c18b8693022525a60ff81f1058a1b34677831d0632176c0a1884f0de9255e16286f51286050c08981ad2771253e1c586388ebb0fa4bee875d1995253636682c506ae0d3c9d687a3049208ac4ab894d0f461b344a7808f0c5e20e462e962892af084c31c863b0d02135c26884d3102601d468a81452b15253e240847d2cba013496192e2929b1344491c8d51189244648293b9028a050c094801501360e2a482c2b72fb225a2430c63b0e7a1a02429cc2d1a0e18e432a980e84930b141ab831d24d621820f2d3ad023e04940e882c506ae0d3c27a8d0311fe08440f282490fae214a468c431043e1a22466c027011e02dc0ad81cf09a20faa228c1d108a200ba462c009046908ae88491a72f6a08ac18b47d7ab9e5f642bc4457805e115c3eb48c38136034a45fc6950515223e2ef94f48ccf047c09282c50cce53d20d0c4f30a2e047c09282c5069e53d428a8667074a177c10881a1045921861628319275a0d3c9308860910718242e281453081068667e97bf24c206840f241078d960df4109831880b3008c00b8107028626d43e393b900b25f6243dc1f10a02340437a4861863a08ae453822a9063074401795130c6e18f432f824e8fc71ab428d83a50bbd05fe0bf974c8fb735a46b745118f4e177c01786ad0a22056a3e1c4f910c21ab48d584228f7f4eb409286cb06ae0b143d388ff04224bc407647a78796544c11f417fadee05fa3ccc1d129e91e5e324969a8f07194cb9c86812f6a00b439e477798f6152c27840b98ca61b245f880b88e9f194c05cc0b90df11a563299491171e2d744169738891f194c94040a784ea029a145c35500060ca41a7828b091e08049aa93470e3a17bc2e6962d0bea0e0c12a83570d2a261ca6d87770e9e2c145609775192e0254722474f8f061d3c65b8be28f072eac6a895fc8eef4d1c38e8ae318822ed46228cd917e91a560018329091e58b41a7820126aa09549a3871d0706070461881c115c6310454e8bf4891f000c1a7848f06521c7425f897a891f0d543bb848f00060ca434a8869197d1a561ab848f00060ca43bb869510d22f7a34ac48f00060d3c3bb86948e9f0e3c07087ab0b021e64555980111a2313234ac3290e9e1e0c5328695156d1e0e1c7872f01c21eac0a6814f0b025b549bb8ca88eef123c3bb942f17c24dbcb1347778516123c35c86af0f0658c48fa448f86ae1ddc0018329152630f41a78bf5188a2ed4358848f186e0b0c35f86b10dc6490ca6787a10b0213b44eb4777a78e30fcaa88bb68e9f21a460746958b9e1ac435f91bd0dc647d43c987ab0f420be444786948ddb114c90188308d2b17ec68446459a86052478a46179972324465f905d19511556bb4890485bf52ac28683bf191500760e08c792b2e276c208801c8517000c1948695268e0a2c6218be5198a1afc1a78c150e925c3a145c69505be000c194834f0aaa2ef41aa8617268e1d2438e828b0c8a0a9ca9695028c8b2b6c57c86bf0d6647d22aac00306521a541a78355268e1c7430b828b2a0621dc3d986ed0c2a1552145d34718822ed414586450d7e4be2376d4dd17891a5606582de8aab19242aa461395561eaa2aacba9018e2b6a26acc4109aa2b8a16fc00306520d3c30983550aaa32ec66286b105bd155638e8695197e1554582469585be1ac46328c0f15fe30f43a788768c27000c19493c70d72184a16fc71d05be46f443286e30d7a1e4c3d58871101e1e848fa95031606310c5f28c1505f2223c2fd93f48c27) (q (ReplayFast.packedGroup 6 0x547c135827504824d1c232822d0c5a13540f38301275a0454377853486034d1c23283bf045b0c04232934704ea090410081c1045a4eb408a981722de0ecc1f782f599122a9c17a8af8845b080436484290f460a3c03d8d5b0df61e0c991822c88530804175861d0bea1aac1658429083a5c82180c46504ea4d1c18086f300c90c06232826b04ea1b24120934708d60b1408386ef117a0d743e381c11956157466d9435060111ae2328275176e1cac9a3827504d6119427081150382157462d95b708be11ac68e47c7985630ec6198c6318491cae12082fe88cb4d1c13586c9048213cc3bb884108ca2ef42a5814f09aa1ac48de87ab2dee0454092872b058a041c42b802d0f8e22b403d8ca090af0b14b7b811f11fe1bd4108831906ba476c116472b829e1ac45e28abe88cb4d1c1358777108209d41208465058a53d42e684e5029e019400286b1231a46f48838837192a323453d8c9289cb08042eb85d911fe4eb2232c27509c21ddc9a3826b0482263c9a3884109e60804272811f024a1fec5009817022a1b2454f846489cb0bac42b851a84d7139406596cb04ea4d1c4a4826b302e04545d48c0b0a6b27b46558535237a212430688370fca1caa135c2c503ea090408386c9268e4eb40f881ff04d61bbc6788aed08b2255431e826d005d25264a496cb09ca032c16281f5268e53d43bb96f70bba26ea4a4c24109ca09d4065951f00ca0b140fa8241268e1bcca7a87770bba25244ddc1150c9a23fa4a4d3ad03fe2522395c2df15fe326489d44e589ca032cb659347077f1bbc4f6874f077d1bce1f284e1000a284487e9133193231dc64a44e584ea1b24120934709e61ddc272872b0de6152cb7b8115023e049448c864d03a20fe45e046f38de60192395c54d22ed1bce0028bed0de62bcc64a9415191913962ea8d0b3092280213ac59704ea2ee4638899e84eb46a49a382412986032c272895504e913969a382412986139406591a913da0b140fa8cf1250219042cb800507fe56044aa86f50dde0bac08a872b038e2e9457f44e5a61634b413a85970d9228e427245398ca6291c29c4985998e3252411cc8f0c1a331a316c9ed10be211c41188110c5a465c6608c951c5a3292316ccb91976258cb3e414f992232e46078ab71952258c0a7862c92c735ac65c4955937626b44f284eb13e5252e25c84b51541252635385db07d2146a4a3c63d0c6e197ca23493d92c6544c4a4484193de23244af88ed135a25544e548218d62179a326c8c912be279464089ca89f30bac0ff81f106aa13e4089883084830d541204535995228b464f4533abae1ac41394241869e09021dfcc3d176a30ac6198bf5186e0efc2e786c105862102194c4ff17e50b6e8e08bc512950afe4f6864d188509061ab832305160ca49a38afd04820b6c15f80b90a6614d417289ed104224f454e45358d92168427d8c7b0ee61bf42a381ad0a6924f641089ed0dc6217c8e087a11046295c6aa8a5b149a251a410ca8f14811b5e032855d130a010a15fc32904820b6c4f693470dae0c8c57e864b17be070415f894b23811d3e5e28caa85b709041918afd06524d1c14586c909e61ddc4108b8f0e9e232c299893d022a0b9c16d811f024a2ec45dd95ed15a2152cac58541193616ac017882d03be08bc03d84210eea1a12568c4f32bda1ddc13980650eee2eec5c786c9118e25942d5882d140f1844006493d86460a2c41082410eee1d3c29986c90dae07041949347140e0b243c18be30a96146449e8ad097c71ddc4c7c98f04e5281eb7b8be490430ca49a3832305161ddc12086d715fa09cc3588821022a2afc5e28ba890430ca4191828b04824d1c3bb82730d6221944078820931f0e44032482189e60b64b7b851b2bda00144c7424185ca1b5c0e0824110420c8c14586c92c5a1e0c10085ef08f217d419493470dde2bb45038bd1a94224f2503c6a7171e1b245038b03088e2df62ae8a70940f2df4503919c904308042f786a70bea0c8c14586c9175a15ac5e88513123109069a3832904024d5436b81c106462bf4410824117be0afc4a58ca50d6647025efca931866045c5d442bf978a1acc6678af919120254553424184024d5436b81c106460a2c3648329268e13cc3bb8a9f119609045e882db023e04943fd95ec848302dc06182bf04812f4610085f507c60c8c145877709e61b24194934705b258b42f78aed275e1e0c5d58b030ff624f669688c912be3d2449e4bab96fa044c545c5290ee51b5e1ab832305164c2c6968bab268e0ca48d49295035a534c364859714722bf436b874f095601941f28a1100860b94473ce251d55010e5428a8b154e2ab455d8ab70d820b0c27780428daf0c8c57e934706520a2c9858d2d175646a44f69295035a534c05d9281053e0d7436b864b17a2045417387a317622afc473824f0c1a00325e8d1c1151d2eae145930b252a06c42cb86c904024d545e585ef09561a9c463854694b72eac5ef8adb17b252945f14a5797a2328c57c95091811179e8c685e68f0708541fb8c008e9f09e43a787830d425bea526c11700022ec404a8d168c9727b452d8a49149a192c52b4a8f95c62a4c6158a8f18652ea60e08ba891cf2adc61e8bdf1952239c607427384e630f25f6c1c119b92bf69a88325246a02ac056822f017a006410a43918d621b8c42387a11022) (ReplayFast.packedGroup 6 0x11e435385d90ad6007c2ae97210a86346401181411059032e0988c7b06c607043b38cab0e9e032c3598c60826315749aa8bca81971d3c3598c5080f32a4c5208117186501d656d8adf14ca2be45718a0f15f60d7c0f64043a86e199200ec0b700f9000e1ab834f0482010c001801d00ea037c16284fb0d9a2f1ca89807901960514519822b04261f5c9dc932b17ae229c9bb8537086501e644b845b2d2e033c098857880eb0074120804300060b1403a86c700f2037c115821309f6475c3eb8bd72771051600184f52946340c08f86f503c901d600e82410086000c03c80df00ea05140e8c2c50f46213a0a2c003058a53cc27d86cd0402092410997d10fae4cac9dc40758482010c0018355003a037c9a3807909f61b34065822d07ca083413a807529a62cb409840df80060b14a7984fb275a07c410080b912ee5874bf040b9800651fc9d681ff03e21b34162896901be084c0a18693277101e6120804300061b3400e82c5294601e408f8125017224f203cc241000601e41c840b9a946000c43d81e4803b0904021800303a21b7c120804300061b3400e80b90456084c3d1821b028a316c2ef8a33268e0d544209817022a07441628c2d0fce13b410f81c111a60bd210fc54f1106166429883c1085d086e05c82e90482010c00183550d9a007405c822b2212316c3d182c5028a2a1c08a81d1268e086c42988610d4e087c46288a7172e1084ac5421f84261b344688689120a087c18d852d086d086e884821312aa026c15f86a70a6a153c16e82ef0781051605c81d1003a090402180030d9a0b141aa93470402032c12488410bde58b48b78213088e175c0a180592772106cbec9580817300749a381d10482010c00186cd06aa0b149d681e703e208040ff821b108202e44bb89db101a20e41fc85cd065234244118add130e5b2418e8319028a4aac930868284374d1c120804300064eb410081ff03e2079c0e8801d058a25a467782130436085c35385cd0bb609ac3448a5d12ad09ae318864b028609b413592068457000c174824883a3090402180032a9e4d1c02182b7003a0f94106822b147a02e4120800306aa210436682c513da074408a87a318b6177c19481e70492084c6168275133a0b2c26680d3109205143f293b905be0d74a3342cb933a1a04454866b0a3e267a115c1d105d2010c120800306aa1b3400e82b703a208b462d87a3058a0924115886112461e8c62d822b05961a9c1098910845b4d1c120800306aa27b41068301000a46f442381e710e220441248c652ada026a0e8c2410086000caa782410086000c1aa93ad26a207fc0f881e70912007415b83e5058a4d1c106822d075225a403a8cef148a086c13681d1104e36dc0df89090ab90ade120804300061b3400e8201058a0bac5b1916e83431acc6268ce4803b09040218003268e13cc00e854b23ae145c08a8bbd0c9a41d42a58bbd000613cc28b8125023e0d5426d83c703e2068415b842711e1007612091ef003a090402180030d9a0d54162934710820e4408a9817076202e435883e90b92070466485cf085231fc629890d18d50f2e00182b711aa0f2a1f4c3f50e92001449681c11ff90ec627984e518590e4616293ad03e208040ff87c2803b090402180030d9a0b149a380cb00f224b4a7a8115023e04942e685db0bba07441f49517232202dc06081bf0b5a138c03e9077003a0e444d043a983ce0ca4106ca1104190ca641080b98172185a180c9ed237a211c438881118ca179c8cb898485bb0b7431d84592f86267a16ec9c70cd10b2e61a8d0684d7068c0b8422d93da00148de884710e220449fa8c64829f1ac495f40b9934a32fa04dc211042632ba03cc24100060d5406593ad03e207fc458875d19cd010e1aa86ef045a02e45c796cb04824d1c420814f058a041c534882d177e08b49a380b92d9621040a78241058a1b2403c809b04d62a1c0218065142209d60e08d151fbd053e03c809b045a4d1c05c96cb108209ac364824101ef2fbc3d181ff14bd01e69a3822d01725b2c04d884104d6053c5c7824100f20b140838a69275a20b40f38bbf13da2f9c0324079845a4d1c05c96cb108209ac5c7845d048209d403286c900f207fc07b8aa906521bd41d48aae81ef0b740f886c90652108c4bd86f52d9213f423c84dd128622b44428aea80f30bac30e86a905920b2c03c802f155210b41d84043845a5b2c9a3809b017221041358b8f04824a0402180f70d922fbc3d181ff008e1e0c1184043845a4d1c05c96cb10824a045c7804301ef22844c489a8808708b49a380b92d962104135809b0956019450883e50b2e4c2c3648aed252a28e402180bb0156239a04dc22d268e02e4b65884104d62e3c12091a90602605c0e0809b058a041c534882d01a6119403284cb00f603da232c09b058a53d42e68301268e08b4b6580b9022a2104135814f085318441c8c6b11092211c3b58811220e2a9460391dd1915026e9a38301045a5b2c05c811f108209ac0a784f30d9209041c880650a965c841fc86f5171e026c23c8b22860313cc116934701725b2c420826b0d92090418082c507df4eb41dfc1f10fc50c06116934701725b2c420826b2dee263a13ac391029d09ae5c786c90482080417f916f0bde01541d2809b08f258b435488ad15d6034c521931f0e720dfc216422d8482))) (q (ReplayFast.packedGroup 6 0x334067866a85bb25ac3c341bb81e221520aac1b90376063c240808f089a055216dc0a32a6d0b6672086051cf10b2e86d8605207d0b269728af0858b003c1ad42bf86fe20b215bc095087e39f2025c7e700964f0a14dd84909190a5601589f080430064010428b853647a213ac6b314fd09ce041860084df129c2da426d80066042135c00325b1095e36489f680430094010424995924f2a120c8250c5108b6122890b08b108aec269512843f13647cc420193ce29a406941a1b0920a142ea83e3034107fe2ea863d137a5cea0acc1590bdd07c600a882c83db1a9c5fb851a83cb13cc1e789b503a30f8c1e78c1a838f13cc9d789352afa26d409341a1879e30620bfc6532e7505ce0d780d282e3322404a8af882b702ecb5d4145904e10c4032413f8ff62132098c025004e177a092c6cb019a0dfc45e411f86fe24ea083c5bb098a0df437e40f794a610fc52440df83b24c92065c65f0cba034a05cc04f04dd0276a3182568137174c29f4079812a322a03ac0f509c5016688b882e809b186c0884003809a0a2caa78002809b5b2c001c34f0005011e2628480800b190c38c400386ae000c03a828b06aa0b140028047009a016403c81f103fe25dc46680ca80f30a2c36682c50646000c9d682490422213c5f78c5b0139016614582c506460d54001820117a617bcaa687e105fe175c2ec81291a2a0162026c07505161b34023800506460d540018131062e2532023c00500ea011c0268125023e000c14586cd00f20d5497882c5064614443d38025079501360238125023e000c03a828b00f200141628323268e1e640a294b113f2257c4bf89e51396276435e83652dad011e001807505161b3497882c506464d1c9d680df2016564c0f8817f09120704211808912562322002c0750516011c36680050136013410081ff17dd013604d800500ea0a2c36680470006316c0268bef03a2027602a8bc2809b01d404d828b06460014366824904264d1c1aa8047058a21143a483f50342000c02684fb28fe1f5c9dc81010d6d01363898c5b009a0154135404d98b604543668129149e040402693b907660d742869466813701d49a380470e920a2c162832306aa000c9d681f1040207fc4bb80cb037e23b44f289f32bee27ba002c04700ea0a2c1aa8323058a1b3442293470e920fd400192f109e601e4002908729ea258c2e6809b1a9a04940018079058a0c8c1aa817301d9026e0018079058a0c8c1f74079840224da023c07505160b14191835500061b3403c86670456084c04d86a7008e07fc04e404780ea0a2c1aa8003064601e436686670456026c3538213058a027402a80471add02763d18c5b0d9a04a402c810106365de41c381b5014a5d0c1fe841b083e121203cc28b0d9a0b1419193ad017207c40ff8cef0d4e18c41368171027e1fd4383407586aa000c03c807501ee0b14083815b14d22e3c0f2809d13ae01d403c80f7058a000c0838a69171e07940e3409d80060b140838a69171e079436594f5024a0ba43d389370bbe009404e41e58ca652444c68bfe838f000c461916e82e70844288415b80ea03dc1628107000601e49d682ff03e207fc534815b12ee032c013888f1199056e3299491131a1a0207bc07500f21bbc0e388bf02e61b240ad80f6838f01e403a82ff02e6000c10f8b8f268e071c961964509a20af43298241087602941b641c7a68e000c03c821f00ea0bfc0b981c10d922bb40e386d7246a11e430e923d0de1071e03c81b78d9211e429c41738d92000c03a92f109e605cc17481ec82e701e4364877715da000c10f81c100ea056c2799347275e06dc0b983bf05d505ce16481730fd506de364865329220cbc27c85290df105ce3c18bd082b7000c1008bd32a9a172a03cc35500f1032e41c802f08a258741d2823e80f301d40018079045a07940658817174651fc0e889da81970794116934702b6079c065415ba68e079411689ed00ea01e416281070d96000c9d6817318b609cc65581c72b360ecc0ad8d6304ea06dc5e18bee836f07040838cf1036e01ec11a41b781a622b41bf81b684eb35940324273820e165c441854f07a21f6a0f2d347045a01e4162800325e246a40f294f500ca00140f385cd17da342465d9415196108b603c86cb00ea000c1008bd3126e04c49d686ef18b608b4135c04d0be508b662d86cb07c231743e5812883cb4d1c03c8075275a045400187bf29461932065c9ed195660f40e340798dde07949a380cb00f107969a380cb00064bc48d48065000a2fb40f241ed83da0494076821ba3da1e0a0f6c29505d6220416487828197000c9a3820117a624dc0654131840224dc68585d530920f341f08a4f05d61aa438483e10be501d61aa82e300e901e64f6807880eb1bbc9a38003064604c40f6821b043e01d412086c904d607041168f9b04b63ec2135cbe10ace14e2120c55d25860a84116c5330ecd087e940930b0b2e196c1c081a72ca1086e09881ed13da0c8c001934700f2205c16d84d480f31d3c5498bf5186e01e439b41ed82620c8c001934725e21b248d4877709e6019413986b103ca2e3c57682d905ca1ab43459593275e0e144638bab1606151c2d581ed0bbe00948f6882d003f007c11741eda922177441841e585b630eca0a8c428263000c49b8bd306464d1c36480cb26aa17bc8b78b8f0fc2) (q (ReplayFast.packedGroup 6 0x2b4569887912a6025420a840d19a2539a038d6e1064e008410e8221043201c400184730476159c308868300062e5458a8b3f06d21afc51191370416190414e8ddb042a21cc00c8029005a1e3c3ca812d2f120be417b84f7165604ccb8f835126520dc456745678006301459a8b5116161a0c32096d91bb511ce30a860d16a108ee5c881df8c220762038c2190bea0c9c10c878f042a0a7410e86830432008419394c10f1e085414e80d107ee000c9aa8263043a08842f786a10bae1b6c1ff81df001e1aa43c783f7042a0a7405e935504c644dc105823b067e0d4c0d588d700e108ee30a8b59158e2c841da93f883bf2e7c58c8b4303b2193c1b48d5280e31aa41d981bf00e201443fd80a50316044a038c07103bb1acca3991bd0d3a1e4c0ee83711456284c8cf8a1683bb2b0c56a919f158901c65b98615169500860df821900e2077c11d832729ee1b0c3c191ed003200a40ee80210a1e1adc98f423b83be000c10c807126aa098c0df9347043a2d145ab85d30c2a2e742f785f50d121a0c35386a10bb20ecc25886410f060c0c183960b031a16045c585b70ffe1f444128b7d07ba08ec5b38ad311725a7c23941df80e206fc10c929f175a08649a3962d000608740ef8b9d0bde17d434486a10d3e109420c90c50f05077e0019347168a077c0078ad283bf0a9ca8a95d680e31b949a3800300e205b42b38b910c2a077a2b3c61103bf4a7c602416d86362e4a038d347000601c4aa783032c164c2caf1858102d901c60df9347043a0884001913703be4b0c03284790d121a0c10a898d003200b403887d529ee1b0c23591ed08ba12ae28783ea83bf06fc9a3800303be50ac5c9861109562d5a0efc56707ee077c0ee822109aa53dc2a68b8f253e25d4b478065104e2a2422e4567a6c2000c19594f70d861e0c28f91ec8a732cfc58a8f6d17210dc61b883238646240a281c0192fdd07de0fb8503081a10246a445039fc610546a34467a17a119c735445fa60a13920ecc00316a9059e1b78334803b005400e4109811e001cad4810908be116405f80cf065d0426003868903b2059c08485390e0656a40478a8d0572140c2a2c00306b5140e0ec8167021214e438195a9011e584c4e941f798e6353a0ecc0070bde5414340416783ee17bcad4808f02ce07620fbd5a90d4e1754b4b857883b315e428189d282cf168c0b341bb8da60d320b3c4a7011e20b2084c007011e1a243409267095254142f685ef0e5a015c08485730376171a084c5930af207cc2804007811e1274b0285d5260a4d54003872d0742042426c84df116a227c44d881302ce274a084d605260a4d5402b83a1093a1cb42ea808f0e66023c24e96050baa4d54982872d0742015c08481f703b24c149aa80570baa15120fbc1f70e4515162b386d30a89159e0f9884c8a8b075c4e041d983b2581498284250212001c24e87c10e5914fea24868282130764b02930526aa001c0f984190d46109424e872d101615e4084854483b358142ea930526aa127439680570742023c39996050baa4c149aa849d0e5a22d427a80071136076436284e301ea03bc219852780060ba619586f083b31ab40ec810f1015001e982935500ae023c1d085d50a72159c1a180410ade001c29397710f361c8ca2a835a800f1754047853f000e227c31f4007893a4c1439685d50ace22d49e585ad0742023c9aa80070d6a14e41a1853f0f160ecc2c0868305d216d43208b690e7e2d9a2dac4b108721a0c174864108da1f3c3e9914310061bacb2d8b8c8b5b4c142b393550a720d0c02083b308720ba40078b5714da2d2456386af2791159e29f85d5011e227c4a1453f893a4c142d1872c8a7314e48188653094e4c1434086830e5a169c3c54539ab52116cb4b84a90dfd14de29b85ed0bae1754b0884308a6f4c14b0144898d8614a424493d084a70d4c12943d583aa134429b84e507aa013c242453789a24fac2ea828c8a6b195434045338ebe4c743404511a766534411186d90d12151cb60806089f3075412794490fe65eca22ec45d080a104c6a344e583aa000c10444dd83ce053a26dc00316351356001832a8997000c5c5448d817a02ec1c0448983622a2a235c1a703524f42232d73d12b655cc3344129802a008c094445d9fb610346a2444d882a10246d240e38cfe038a21dc01718cd10deb9e95aa886702f497d442f852246d2216ceb11a92052478c4429894619a2211c029002e0822210ca0d13dd106e14f86828087010c41543fd94a23d621fcca9912962aca1f7c585238e52aa1f4d50701a50816168820487a31524155418d8d96228447189e714c5041e365818d020e348a03cc07915f50f2e53e81fb2c710efe2e9875287534c149aa89bf0792274a1b1d62d0baa0d8c1d443b1ac5a55344cb43a9ac5a4d544df978b10164c121d3c5d30e310e961d38262872313bcb1a91c322be0ecc8a44387911a44521c2c6b316950db63598b7283db266c0f64363859a0d862f685ef00ae20e21aac6b316dd0cbe1c58680865313bc385432380020d841308ec8861b148c186431d8a960b74167c12107b2146a0e5c2cf04220764a3181ca863718345ce43198c220442107c04f041d0c5e5058cb51896320a180c05304110bfe11c8b1e85eb193c131420589fe0812175c4fd005d041e45086cb020d0b961bf898c85bf) (ReplayFast.packedGroup 6 0x132caf191c287170a24b36847c86ab007c1a8834f03c6082404988010e620a26268966d041e120a0f1c1e32992584c1d841e386a2007c0f9941309f6265400f820307321b4c1d8816b0afa0d3422581b5105a106c4be401f86a2007c14d85ef0bea553435386a90d421764a098399027e05acb09857d069a112c4db81b5183d007e0f1801f0097114c22182890b1618ec1aa81690cae0e2c4c6848a803f0d440258353003e11e45778731131a073e00a94a31199007e025835106a61d142fe801f057a0ad40e7898d02d2496200fc35103c60d4c02587450bfa4b0c34186890af618c44c6829d045e48d400f84828c6305a4b258b528af7135c30c829f0af605a44c6449581ce400a227c85f2286470c659404b83c60d3c047844b089e024c2b985a30096006424a81ba8b47024c04786a5069a12560da882d0ab61a0a025d61d069e024c1d6844f0896023c0f183510cda118c1a986ad059a0b54369803100b20f7c93484d108ee012c2d196e112fa20b40958277092a0acca7e8a07128112560008323092a3a92025d61d00950f7e2d3847912f9012e1d685730b02113c225808f0872163473b926909a211dcc278bfd268e0f7c02581c1065633b468d8c8683c70d4431884532826091c0f181e1011a18fc1d6864b0b4e263467f86808c9718c4229844b24d20d4431884530c7e504c123808d0b46263231fc34f012518c61a29258866b51943468ce319be19c419a462d80062c6230ec6b3161d163e8ca89508ae315dc2f693d508ea163c9d192688a1307ec5414457822e2c3a226d51926e6064a172ca77089a43642068da881b303647dd412f8c3a04ba0b2c9e70d0e0b942b8412f8c02284c28492850d122884258812f188e288a097c5090d86285cb9c82630d06196c444868909ae04bc00783b12c5a2814128816508ae285230ed54f0c0114269a38a292856222407188432a3e098c2e982230452185c28489c9143231a451183b30c2221fa30bca21142e5fdcb5245e7a9e22872276ca1709da28522edc82d04c913b651097f7143a46f43ff85db143613b450c929f0c01176e30097f7144228746d5929f14320cb416285e70bb5182e94f8a188c034d1c51445e7911212c420784b92c6a289c50f92670dda0d643408263140a190413a45db9092201450c84ed143646f441b88890222288c1ac8a052ce6289c2ed83912386287c258950f12ba499c4be45db8d8a1b7442487e5111216042ed8a1f2c6a52ac2c283b3022a28ac2fa93050bda1bf4b4386a70d52088c26387fa8bb72224b9783b089db0ee4b50886f2cb658d427684390b0215dc50f4209805a006c104416db08605b20b3c5d30c9e059a2e5c00316d9130e261829d0fdd0b0e33081358b2204d414f86fc82cf08e416181668b9302340df89ef135a52544e58565001e10fc210907c8b6f003447645938e3a164a17bc6b905ed16d682791290c0a44322d6d0510bfe443a2c9d02f2145159e06081af026600ba2adc4af0dee5e522acc63322b111862af84608a73157c8b245018d020d0ca8f8a3489ef04040384493800604aa239c55f0e5911a6361882b25ee1bea22bc2c30472174c8e79631094902ce8ac80b2888f1b041b486492c3510060018b6e87ef1404ba9802e87eb11ac0e243f1858a1684b2f42b385662d2a1e5d51b0a0100162e9800486ab05ac22b42f991821eda17bc6c10d7a2fa217ad58916b1092680988ec83bb000c1314099873611a424987b5013104ce35386a9022501c628997ca8043008409982f706aa0c9c0388003049208ec8de88710a72183458c962f168501c61aa832705ee0084001813300e206fc10e82210432082c0ee82f5168e2c745bb8b330d821acc95982f885eb000c099821926aa0bd41aa832705ee1af41e58b1916860db464e43cb826608649aa807100420fd41aa8327043a0f2cb1682148797033405e87cd2856139c0e28cf683bb58b40ee86a905aa27820eec215017a0fdc00193550f9a44dc1058351069a0d4c05581ab0bea111c9e9812b076605ac2ad81dd24890d5617b8021000604cc03881bf268e08645a28ba102da2e74a8a86bd26aa1f34324826316ce174c48687192e1a47d45c0823716360d741b28b31269205ac22342f7800604cc038934704320bdc038855923110bde5d6816c84932e7c3068b94826701c494f813284771ac41aa413380e200840df9347043a0884105800317421af409995e31726173c11d854b05ee09243428435237a19041f888190c15092600184b109b22e2c8e185810b0a09245c042f789e6152c00182cf0656084416e423b80064d1c09995e300422e8435e8071043a08ec94284d117161a14320829d05ee19aca87870d17010bde00196250b0216144038b808477000c9a381332bc600845d08b4516ce46f43d5823b2f1a2cc211dc003268e0d44569800310921dac1a983ca82674d1c001802117421af433680710802086410585e126aa17bc5d6862104c617345ba881d0c9e4f7c3dc881b1052182cbbf962080e300849a3821d044208640018071168a2d5c5d086150faa1af45ce9355008217bc13186a90bb2175c32797890266545411d8991250a2e2cb878b310e1a2e040b5833f06060fda11dc5f50766000c53e8b6701ca536c569887912a61054a7441338bea0ecc0018a7d26aa30344e48b6701ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc51582710485054e09781111455013625f8a29025e013451540c3944603dc0618a18822303dc50c86110b9e12fc514887f02220ecc2f340f7a53e090a026ca1d14320ef45108a17009a289caa78a1306d20be450f80d7803e13b2026ca19009a2872061caf3143502ce51184bf14524a7c5798a18815750545104099ad4a2882025c71904722812019c03300961d0202bd167288a17d2025d5a90095013e2fa85ed0bae274a025c057009e012cb4b96110b8d01e6aa784c2806750ac0c19347000605540a980c300ae013c0259605006606fc03c8041066e17140c68fc506b203dc04c88f70bea17b402986a70d42175c3fd85332b3d026690381ab0f7a064c1e198090be901e603c804f01864db203cc04f01864d1c04c804b00ae03dc00181bb09be07ec0958eb5001e02ac284817100f2158ca2188a28133015c0259605268e000c061804f26da04ac0fd8eae8067013c02b804b2c0a3fb40aa8033009e353a019c04b00ae4d1c07b81b900060554061804f00660454b9a8cf91ff602ccad8983f1ebd00ce02b800302a6030c0278ffb1d6e06940bb8191031217147188f5f11ee3f8406b8033013106960278eb70006030c0d241bb95762ab421f8aa4831b063419540b3a68e000c0a980c300960d4c1ac804101660cacb05818d060a108479441b9809e3f3207bc0f714b106969b6812a8307030c02785c682d3000c5ab415582a6030c027860f0bea459c2e34153818613647a140c38096030c2379291095e0a4c2cb866a8187030cb168003009650ac2cc85950b2e0104072941302a61a2426f815502d20a540b78373058905a6a1581530d061a2426f85950b320554069829d000630e20aac5970096054c02c868282a7012c02b942b0b2e010407285950b325acc416832502d1030e02b804b2d6616ec3408689095e0ae406185990b2e20b4020808902d1030e2dd8681095e1a2402b804b0aae140411192690e2e16740f840a584c6193c5d04057809e134c02b8d23245e5944a58804b0891015ea15804f00ae5c4c020405789a6012c02b8495001e55340524057809e134cb28804b0902129c934404f809e17043448057009609a40728003018603c4933815302aa0d6c459885506e505560618153031a013c2e0868901e2499ca1581b902a9054e02785c10d12015c10b822301861a0493385bd28564d1c0a9835303721984323941b095a164a0a9c04f0b821a2402b8203009609a40728003018603c434092670b7a0d6c4598855033647f479f834d037617b435586a5073e151a061c04f0b821a242de80572962532411181bf011e022404590cb218642f47ba84670ac6269a027d42b00ae013c2df882f0d12022404781bf2962088c9a389ad08ce430a027d42b009657142e184d9099a5814061804f06ba054c143829f034a0d5c0c181bf0d7242b447e41a580ae2174a15804b001e05a69a381bf11da23244f789ad056e272a0a9c04f034e1a0c14887c506a61822027c05703fa013c2e184d90a8a50ac9858040809f015c2e184d9208651140a984cd10ba5714a15804b06a60d3c1a8879d037a075442a81a5069a1aac17093470a2e224c027850882a7170c26684d9208650ac02b804b05c60cacb05962d01ca0104a09835b0f3a21549a44057a856015a061cba7018503162eb85f28187581416340578bea17bc35386a100ae17042df815280af030c02b80030d02012c078832b056a05a40dc93470306031432c8154830724843304169916606f4450866a8187030c2e085bf0bde17d435386a102a745ac29e40c38d02015c078804b0bde17d42ec80c30ab6069c2e182b9037a45f4888815306a60a3c930818d037e4d1c12440c380ae0a4c078804b01860b7c02c81bd02ab0fa402040c38bde0ae488886a10d520a4c078804b0dfa19643aa81a915222154833834d268e108202cc0c3018a19aa02bc683268e015c32c865b009601641a9818f0cc20d648ac81bf0b6d01664998057037a16740d3932080af4a4402580410aaa0b7c0de404b8096134c34482b900ae03c402585d509a6612400185ed2a9a1a040aa83cd065e1cc41ad81a70346016202bc5d500964fac26998492ca2015c00182b90bda553434082bd079a4d3c1a1832f0c3226ac0d7873106b6016631981ba80af4a14025404f94925f94501404b8baa6124001804b06a6013c1508059274a091432a867f06ce4d542f681e7044a015c4168e75138616642e1812b0a9e4ff41e28397152a0acc00083f31db2126476b4059809e012cc24805929a605a422a882c80b35e942668534809f012c2ea9575009e24ccbd285d53092534c0b48345129d013e027804b000650ac2ea863d04961a242f6916705d1013e02585d530920b34b5894f3045a0d8a025c5d50bda17542f7804b091e1754027858d030613ec2b8404f8baa07fca2a84f8809717549aa92910bda087ca2481fe809314fcb9d401f86a6007c1a783510092114c025829b09ca0f54104833d071501261aa8289075a007c1a8834f03c6082448a844b0b02073c0ea80590b4623e4135823b00a6013c02b8049179a1214b7884b1268e0e6436d852507be31b48e18a7487bf470c5a7437386e64d221ccc44b039e0f7c5e684850962160422741d583aa504a144c3550b020d440f1801f069e08243a2873109620a2447c86c5268e) (q (ReplayFast.packedGroup 6 0x35c412b407b92de0692027c1270043050c366813b2f46008402780030256008c4f1942b09fe0bbc58685970832005c014822d0b020ecc9a38c1f2bc6217c8a181a512de32f2010c04f00520084001812b07ae01ea010c04f02861b3409d97a3083a13fc58681430046005c3668029045a070401081b5147620b418a8fc906063fdc7d185fb1ff10086366814305a20c849dc81c100423fda09dc04f0a96124a03dc00f15e1013e001812b0a26071a01dc07b0d962e3c534803b105a041c3419739027617b42fa804f0d52050c1098706827700ec0e78b8f14d220b434480e901de1a0c32097392c5a553c09d800f2826060c16683772c1a0d4c1b08f3f0b0216842e685eb029a1c9cad8934704860dc41238af484870924524418380762e3c534882d2e7258b40e7868901d2003ca09813b2c0a03bc341864100f6041caa786cb00065e3c121824503a2060c4b282d12e9a23dc4d985810b9a08149a3814d16ce091c1b8824994b25bfc529424796025bfc57d4245848601ec5c7803b14d220b4b9c813b0d125814bc781cf01d2003c079954f276646742a28a712aca548a121cb8f007629a4416973902761a24b02978f039e03a400780f30006050c0e885452f96548a109c55b15ed04ee01d89e7130100ee09d885b00f6553c0df855d007504eeaa7813a80f74a7c03d81bb8006049609289208277612404785c9024b06fcaad407b946e049403d9074824b01ec94f80032a2a515c0d291bd0f564d1c5a28fb515a501ee12283db079201ec09d85d90e66049209dc3db07921c14365869f028613fc1908b0d042622b2092c029024a04ec36583db07921c142ec86ad00f606ec80693ff147e1c02092c02907b60f24382807b048606ec1238125110d091e36582471179091603d824303761b2c05e88bc848727fc575407b87b60f24382837700f65d3441c900d027606ec902407b86fa0d74001929f07ae54541ed83d30d961a9c3fd85d50bd6050c9a38b0d0b021684456807b237a21243d587f114760a841c68c33186e31045728c2a845b0fecbd182eb0a85087e05e9238842f284c22b8a66840313ec8a041ff89de0efa0fcc67d0ea9077e30681de83eb000c0d241f18006031a0f3c59d146248ba0f2c293085d05e6235924881b713cc48c409788d65f4a046c003166901660c887688077431c176808b011a02240478f9121063a2401d8f45060e0c1482990eb039a025c7818179063e1e9431186250dca016204bd0c700763d140469083060e0c14140808b2eba43ac0448e891f220bb406d886702ee025c111909481b7414c8108863280900ee0448e89011a420c0458f910046431c176884b01fe1d1c91d875900763c0c06d830321d65d7497a8283280a05dc938902081b7022c7c8884b0e9a483404690830f92414a01dc2ed01163e4442587470e5203fc047911f01123a240469083218e05e401d80db0eca448cbae830320a6344c1ce839b222645ac87f41e394f21b720ead67f08b5073e5c782008223117408840b3816626c20dec3a3095506eec2483a88373065cbf541a5a68e2e720c6c023098d060e1eb81e482cf000c5a8404980924d52063c00f000f4d1c5c596eb268e2e2c003816729ed001e59e8007171218545668b8d0c92031a0b3c0071712185459e8acd02aa4d1c5c5854d0b961acc18c8b85260a0ecc8de8167106e1e5c5c641678d66001c5c48b3d159a46f4b1a883716f220fcb4d400782aa060c2ea8167268e2e2c421954f031a001c73a94d0800f4c142ea86892aea11d4271971f000d06369a38b8b2a9e2c4c59e8155030617544218b8d0c6e1904afe405781de015a0c1c167169e2e1430885cf268e2e2c43f83bd2dc2172a0b3d347253e2e2a0aacb3d02aa2e241318643268e2e2c566929f169e18540634155a68e2e2caa78b1304c6174c566890f02aa172c3598183025e08e40b38719171a19043c8418382aa4d1c5c583532dd6172c3598865236e46f43a8804d02560704189814b0a1a104c75b4155a68e05520b8c4f306390556b708b8a826b61340fa412f80062ca2083c3ff0ad64e82053c6110c2a2ad2033c0a7025e348c450949b0d9604d41e0810714e60c24033830d03f1054e16c8e90825f029c60886cb293604bc16184a90e8104be05380030d960fc2053d49b0b22029a088cfe71fc2101c6a740f789de611c5c040d78b4a12a49bd40c38a3a2e72059c01f17f102ae001804da68e28a4b7093471452012c50b942b0099012e05996e10166182c0258a2701665fdca1580aa8167012c5138f731451012e51580c3016605540888a23006603dc444804b0d8a2654a6885d50a76515473a962d0d061a243cd97b08167030c50d8601016600cc0259355260a4a7c1a191890baa14ec8ce83e7073e1442061ca2b278e5b8451440998baa57e2025ca1d04c6288430b8a2b253e012c50c80d718c6286a026d7f70131012e94f804b14460134061404b84c604bc50f929f14321b1450e97f70dba17b42fa85cd0bae089c3278533104e12c40258a1b0772054c0728a0482a753a413a89fb06a62852025c01f142a003c025412f94424a7c50c86c5143a1614b568a1b02a6288c36e89950bea14cc113966b10ea209a06bca1d025e28ac51083b301ae287c2c281370fba450cb35415582a6288c0aa97f7025e28acab18a2882ab) (ReplayFast.packedGroup 6 0x60c406987750d060a4437d4077835e0d3201dc0330d9200ec27d9495092e2ba4c2394930cb606b441a83812c5605ac09f80d3040620b403b80e680b305fc02c8b8f2c2e5e3c0bf8033268e0164b708b8f2c2e1dfc05480b7037e26844e589ef13b226b4271843f0966446a062c3cf018902a63648033007611e43b796e101520af434480ef0a4d02a65c78aeb115a034c0d880a90df1039e2f785d91476346205cc0b901ce51a42fa405987ba05fc019803b171e564c15592f1027656f423e848309ae01620bfc5d50bda571cad4865302fe1754c2480330d921c7c01d8b5d2f8a0a5c1c083e1049a1e6a08dc00316e90126024811a839f01248ff41b599262bd411c8c068337481c0554187ad062d920adc6c30db615340ad418584461b720b9c1ad035e4f420aec4e32ebe560a0adc00316d60c6409a41538a9a53dc06c4135a68e000c5a6929f0267000c5c0412f80062dfa06cc0031705032e800825d04be402204ad2d3012902ce3bd82e725c100e601c93348147493c085976a813f14b4859409588be4d2a043c4a102e502161d9850a81072d9c53e809515a5014e173812b0a26014c09383d7052a1352040c0d91c6101fe019803a80934d1c0244069ab5202ca024c271001e012400188ce8093032c03480030092031c48b81cf0eda1dac40487b12f9d01a6a15822c809308b4a15835300d201241938083010e0204732818b1edd01a602480690106021c040838300fe02144b0892906d2027a042c069009201fc1c18083010e0204042893f06be027e7bc818b1cd90216034804900fe0e0c043836519d2020c04293e680ff020c0438945130625c4497836f22c61e7c3d087f110ee4e648e48ab912d9012604180490b0201fcaa7809f128a24bc8b1925b15ad027e001954f00fe01242c08083010a23d412388f280ff01a402487032a9e25844c1808301020e0c49f835f1c1a063c7a8404981020214024807f013e062c726409f8092062c024807f013e1b140348081010a028c7228383035a21b472186630a824eec2a993e0814704cc051812e82670da41b78944825f24bc1b28928814702040428282813f01a404080850316028c0978e450506027a097c081010a0a0c1c140a392c2260c04080851ca20ac4722835f050624fa03fc04906b201fc12585750d8a232a04fc6e9130625841af893e80ff01a402495d106b21564884863500fe027c34080a3030a0bc409785531faa19d4140412fa7c24122051c35900d2156403f809f0d020124ae880811ce63a3c74182810cde3a3204fc07f0c6a0d642ac8049010204bc747813501023a3c03495d11ce60d6414085891cb619c4746407f86b2012403f809f0266054c0c3835900d2028c0ae815b00c609a42a8864904ad061e43686350ab2061cab5940f2b19061e436863509ce1b141a5415386b2156404081358d0612742ac91092f6a03d4016869b02ba1cf4268984f02a617ec2fc8e3e82670d642ac8681013e01fc31a8359009204ccbda8cfd03c221b4ac6413386b201a405195d1010204cc09a886d030e19cc3378e5c830f020414086c51c465f34bf44135810205740d182690ce6387a099c0811cae39bc374828113060a9c477409f8316012203fc0490316012436283590c6a15640408e3303465f34436834a80930d6403f855906b201fc024825304aa0344016945a809301fc03483590106020431a80491c2e33547ca809f025e3e2434082f11ed619cc099412f8c6a2e6409a889f1149012603f83592212020c0408049025e5ed400c8249026b11dc9ec412f825e1a0c5cc412f81060204124404980fe18d40348359010602040248e1319a63e3404f868102660bc413a8f66813f01a404f404980fe18d41ac8069025e028c02489d10d62027a097c12f0d0204ce9bb8268825f12dc09780cb1306259c2c2956b12d904be46e88ef2ad6161447040cb8102021412240a381060204042897113ba04bc47289d527824d949b3409f810602144b889dd27ce04ba03fcb87010602140c78f4a80d30d6403f8083010a1b0c11e967f030e01a49e8882b286e028c04f848d03363d2a04fc37f013d028e3198be0813f020c0428b870cf23d2a034c0a3236a061c1ac823d050e2e1cb3f86c3000601fc03498130266027cad3984d2315027e0658135013e1162099c08501060c9c7b140a3830e0d6411e8287170e59fc361800300fe06d405185a12d0256948c5809f12766132051c23d06b2061c37b8287170e59fc03f8083010a168431c8b050bba028c2288191026614a47b24287acfe1b0c041808122122f8431991b5036a3b7c34b856f013e382470d85310c0a383a0c3c23d0d860d640c38be10c6620ac8da83491dbd061e0c58081010a061c70e4283864e390a11ec359047a020c0438283031e3d5a141c359031608f63618087010202147248a0917c20a0c9e891b5047a444414c42838102021c0428e4914120a0ca004257939a27a412b934c85070c9c732428192f227d41b2895884eb19c47c54271800623ea134c083010e02144bc89f512b227143b193c084af492c3f48083010e02149cc856d06762582125d5bb2ba605d2124ce091c3617ec70c42478d7e0ce2122d3670f0a3ed2121c117009908b6001891e8427000c59c41cfa68a22ba0e3c39f2761060e26a81c11f9904d600181348277))) (q (ReplayFast.packedGroup 6 0xc05c80f90022032c5bd86b102b60364083962f1621041eaa780f9a68e04ca05cc00316fe02e4065c003167502e60f8800301722c9c09a84bd09722e0402d835f2a9e2c4205cc003018e02e4065800316762dfc07c96d515562dec5b5828b00ca12e402d800316760da40a940f98f561ffc1c7835d06d2036409a812f27a212e4a6c40b98172000c58840cb8172032c9a38cac819704d40658bd5097a2f62065c13500062e0406386bb0c3e1b4425c89ae81734d1c06580b906a2553c57d40b980062e040638b3b2db63ed435886b30f622dec5b58805051602e2065d3472a9e32b205cd5e100c902360018b94805b45ec01683fe80cb003c05c80f9002207640468107054e019406580031616111c5ac410780062b1a07cc167011a000c358806516b22b1cb6a883710e203e40ec81df0f2d03e6001806516b202e4aa782f5161651443208abd0d050196032967901710196007808d00060e1405c80650022076400196db158d032eaa780b88193061c06340b9a68e05a2058c653292208f203ac4c50ec22052023c4d32962019c24782bb0cf24ccc023406d8b9e174c65c406ba002032c5128e5280c306bc2da403b80062a02011c6fd095e1bea00fc04d14de045c5ad40118006018400885ab0066039400880591086553c03094f70a521b0cc188581253e168400f8791027e1904011806b0076055459a8b3b166e5a44131406bada22f245ea81ff17b5008e00880332a9e039402c821302fe046a00fc015004602dc0df801d025a071467c804c802301ac058855f2a9e58b403086cf00661784336929f231214942cf807500da14a45cd89952a9a007c26b807d058a0e0c2fe87af02ee0fdc41683b10ae611d434180f9033a0a7412380111fb2224431081570eb2207a035d29f00c2033c019834300ea01b416f89952a9a12c4341806b054258b40d985810a9a53441118e750bea159c1d98115018e22e48e2821281630184019897280eb018403683430066138c03a9748812b0784064406180c2039401980032c5a0af415a954f00d6154c36294d1044639d49aa85f50d4e1aa42eb94130a66151c27b81ab02121584a50834d02d602540c982c4812b041c0198061057a0ad403586c50aa6534473a86a70446175c29985472a9e04242b094a102d61aa4072962d26aa504c0d5834d0af217d404a92b7017202c4231818d070e0ed47eb418d831a0b947e884911ea1041e0198061057a0ad403586c50aa6534473a86a70446175c29985472a9e04242b094a102d61aa4072962d26aa504c0d5834d0bea025408392b71f9e06360fb83b482d75cf48fe410780c201ac2a994d11cea1aa4072962d04464d54a09954f0d8a1a9c2eb85330a8e06ac15a82bd0212000c2fa84f70326041a084d58327a22c0c011930e820f15841a682c4812b089411488de8103069cb8c406ba7a6088c37040618d124624030842b00ad01868c4954f2c5a1a24341806122f6107c117806b132a5e2203ccdab018d01ae1018689083e1a0c25180e5006610ccbb293e100d64bac083976880d7128c04a4061a312553c344868300c256a403c806b2c22194c040406ba312018403c868908ea01aa040c0332eca5c7c08440798d124b0c212853680c34a7c030806b8d061a248c4954f00f24c1404085ed0b9a1a9c07285f50066000c36c84b10c8215342a381ab0af2063426b820f06a6528424492ab048e0044035816b18420914570424782220ed2122c6b305fe1c62107c20f0e6906362f693050d4e553c03c91890db2151c0d580330d061a2404080e5000617d425884a308665b04c04866b0ee6484c9e8835306ba06345358c6d1669063601980e502d7016c0aa406b8426016c2e54061a3121a24212962d01ca00cc03c806b309217549aa853b2f161b643cd802b132a3564b6080612b2901ae8c4962d00f21b6434484252a9e000c34184a301ca00cc040806b04ee085468c866b124a17ac9e880590146565498f816b00990206924817905bd01e61198079046901ae8c48689084a553cb16868309460394019806b0866085468c866b0de224942f586c327a2016498f80a32b2901ae8c48689084a553c34184a30d8a01ac04080c1027e0b7a040d1890d121b1407292b72a9e000c3418081242606ac0a385230326042c0c686ad01173cfc16240818d120f74362954d079a039495b962d0006151c35384ff139e17bc4e989992a46022ca54808119f23bcc74f8f0713263a5a0d7c5ad0bf617e48224087810e06bc2f2423d8d06180c37d422d8b4e582a0f0cd2b059506c6a1585ca8077210c0ee8843000600ec063417f81ca210c00185cb0076098a0b5c6c33062547c001954d253e04fc01180b7037e0074581812d07ea33e209fd29f0d860ec408384ff0bb604ee2d58885302500ee01d868d2d4900ee361983100765a9400186b30d22241c56587910c8212945928ae70bb500ee94f86c33062000cb0b803b2d4a1acc1c2890716b62dac3c89755087e190455887fe8237000c30e85cb2d4a2eba034c07f00d203de9a384da80d30164001951502fe4d1c01980f700d20ecc2f686a13062000c063826315a62d1449086e30f4254245988ae7105a583c6d540f780b2039e9a3811a80d30164001951502fe4d1c1318ad3168a58d4371947317021e8407b95090cb22cc4034803a8153) (q (ReplayFast.packedGroup 6 0xedc12292f1044a46f441b885f0fd2092c1c88583048e44ec15184b1097611f413996ae804b030c12c825f03ba069406380252a2a0e9a012d2f100ca12e430a949f0cee1a341208836800f096412f81dd034a09248d48007096e009401380b8804b06948aa8825106e009433d4041896e0922013c6cb0c4613d4465825f034a188c06183a719ca035c6248cdf004b0a9c12340238012010200dc003041d00561dd806480130054004954f003602e4001800f002a1a5412f8009004e06ec0ee81572bc6174c011871925d2190421f81650049009e00a802680470054004954f002a00240dd8022804b000c1244023971e29a4416401b802a00243658bb30036528c01180bb004e20b4012402780fe0022012c0150012006ca5180230176279c525800f092e005400486cb0006006c47c80252946008c05d83af1766279c37b937b08b6544c18582fd02a1009600a801b00121b2ca51823c80471b2c5d989e701a5006e00a800900fe006c00a80090d9602c44f3984714d2525424b867f131a250c05480ef2a9e28ec0ab806d041a137200dc01500121b2c5d98689292a006c2d3882c8037005400486cb17661a24a4a82bf2c15005600a801b26210056364801b00060de4c188689002a08a436e812515ce28ba00ac04700360d4cc1886890046005400d8689057a000c36d8ae700b1008e39d81f8802b006c34482bd00460054355821b05aa0b4c1a98003004a1b74118802703362d7c02cc1250151009e001830100b2398a012c01b00061a2415e8379004a049404e40258036009494f80650ad607da012c01500361a243548e75057a60c41bc8145004a1bf41bd929f090d00962928144802b01a400d934f004a0a3400198310d12019c00a80270112023c09281310db61b743568975090208a40a2850f07d9019e15e882d00ce0dec03b406980364d3c012828d06f21a2415e806900ce09ac043834c804b006c344802506f20af404ec8ad00cf1be437e837b0ee9008e00d934f0d9615941bb960d00460dd460f401b8036019c365807f0aca0ddc16683af2c1a0cfc1a98375092e02da033c01b04ea1b241bc878305a6019c1bd8ac1067d019e3c18025047a60c403380a9131a250c3c080ef00ca00b4972811080372b9c00d86c906f1006e04e835100350276b9c827901ea204a00dc0df013a263402383531286268c00d80e302ba02fc0088003045e0b2410483ff021f044403240b782de450408791ac8037037c04e894300ca077405b80f50036055c30892552d8d02de04e898d008e250c05b40df808e02744c6894301de02de3ba975f259902760df80b7008e000c1a981c3024a1b0c36d854d295204a475b406980060044092401b802201a200cc00302cd00260c2809d04a61b0c0088003253e2e3c03286db0036006435584ff09fa147c44e81950df24d843b9945b091a11ac00787010dba037c004812d02a6089ca8c88ab089a05544a0960882ab0c8c006861129f9054e12980110d86000c94f86db171e006c00c851f0df21dcc235800f030a065427f86ab09fa027444e945b01be002403281112cda1e3c3c1815281bf1b0c00881550ef20f9200dc93107fd006600782530d8604ec00186db0912151c00c821b253e019400886dd1086037c00d81e50452209c004846880371a2400d822e81bf5dc410480df08460b5a00dc01d04ca5d6a00cc253253e0614361801100065f6c21d83eb00320b5caf6884300350616b70825282ab05540324167afb60faa096c0032822059c0968287045d027612981b7013a5e3c36180030456075204ec253013a1b0c0f1409d8502027412986c31766000cb2292c309a2547c32d818528ee25f41ad821d14aa0b6c1e5428185060a02143c0190f050a0e94f825285030d64278409d836e094c36184fb0139094e129869503b9094e00182812bc6003c1294281801e01a213bc003048909d689b96fb0d4217743c14253845a09140ff8711048d019eb168a9a808f123c050803302ae244c0ee80650bc2000c0339281235202e43208611008e094c1548248808f4a0432d86c9171e134c0f3804684e312cc032426b86f61b2405440f3806603cc4a18041038505860b080b882af4d1c0ab412fa68e04ba08dd347023501b69a3806c836b4d1c0da4083a68e020a061d347018509a69a38592814b4d1c052425fa68e5e7a12ed34717d5095e9a3831a84ab4d1c18b420da68e0832129d347142107ee9a381fa849b4d1cbbb424ba68e246a124d34716cd091e9a38b44848b4d1c598422da68e2c6a112d34716e9083e9a38ba084074d1c56d41ffa68e2b4a0efd34714f907669a38a84838b184403241bd8b4202e208fc2cd0d59034e08f822d01a506ce40380b8835f615405c41a7ac064eea0cec439031b15dc05c417f913602e2083c107136505a61dc806482cf262cbeb415b9cee02e20abc003172505560aa8fe31fe610147ee415582aa3f842048fda82ab103c2018fe680e3304c03885d52e7d054e492822f037a09aa005c353001504fe69785631b65029e0538064826b4ab49d8413380ce02e2097c26317265e7c974411b8006030a00dc0190036177a084c549218d041e1e783e30e0903e630a806481b312d403240cb877a019205cc00301962e040018b3b01721ae48dc88590f660e3c1ae93c726160362065d42b0173) (ReplayFast.packedGroup 6 0xc3c495810b02129c435846102b6083a027c0150006049c3fc8015009e61243b7870e809f000c0938353002a009400181270046013c46c83cf024a306a027c00f004a000c36684f30492138412a80c704be06944658ce12dbd00963bf80158006222c012800f02ae01fc027811d0242005407680d92352029206cc07f01b2578c12282470fee083a076c00f0ca2049438740d9802a4bc4012804f0242047403f800f0012036432894810e1d036600492f102ae07742e8811f0236069406c825f0c5103664128837018e027433b4015809e0094090811d001e01fc0ab801520ea0f1c1d981250e1e0364004807a81b3055c052c1dd03fe09340529498802b047c0078157009e1b3407685870a92092400a812509e6031cabb81dd039607fc08880d881db003c012804f02421b34279812f11b2152464282c901da150a097c00f009e009409086cd09e6092409781250a264b940e382c910a203b609a830f01d904be0ab8015025e0444063412f89c20954855404f804a04bc02788d920ea578c0b5412f804a013c46c814f015601fc0078157022a13ccb6a812f0ea21ffc06385b901a6052a03fc02506a601fc02788d880ff578c03f816702d70694063809d1b55059e1a9814f829e009203fc353004a01fc0a7c04f20e901feaf184f300fd009600784f320165b8cb7b851b004a578c1d9812f00ff0024063820f298a36ac2c0858504e2063403f8248825f055c00495e3018e083cb6a94c502221ffc9e68581004e063421c812e82230024af1820f049209c442391c30fa616042c2819d08d903d600781fe804b003c00181ff09e6146c1d996f72016055c0fa80990006003c063809d004a03d42e685e32dca16e2012c1570d620914012824929ce20f4130918e81270694b9281fe804b009435881a500eb07fc10788eb048d009612381ff065a00942cb86b1034a044412b883a800b07fc1968025034a0494002858102ce545436486f90dfa190414f809300ea091cb9381e6800b07fc1968025034a059ca8a814f03ba097c002414f8266053ca8a81ff02d610e436a93a501f2190441d824682d7457c099416783fe0cb48d4802480835454020820f018e21244028f1d007e1fdc0b2c3530489010606395151092201423180090b720104063416383ba0954270907f223610fc0da40d982e20362020c041034905561168369048d036635881a5048e0364153809927b5053e27780e681ef138412a80f721710516291808e81b3069406c82488277376463a8d38823302fc7f18ff30172352205fc0bf01ae038c6a740bf9a8e030c7f3406187ae22ac05f822726aa088405e801d07c6459c1ee83cf2c5a046401792d30cca047438a854d00c104661eb88ab017e4b4c6b686a107c60074b1683330006046428991990a8504661eb801d07c658b445d854d07ae22ac05f822726aa02f41ee866525a608848b3806180c2402c12a40f7a182158c7b840359dda36fc79d803501f6052408c87430e42181c7f190892f9a45d206dc1c109aa3f24289819a812b036c09d809502a2051204ac003012a036c004820e812b025406d80f38006091a04ac0db0766025400180f3084e10941ec83d7001e4bc425881bf02aa0b740ab85cf2daa053c3d580f7042254920aad5e30492020ca7340f38006036c08f83dd0492036c001811f07ba04ec0a880232d8206fc372843301e62dc4072815d07c658b419980950d7a0ecc0aa81dd136e243432796250b0206320aec083199d055625889df03b253a4101409580060da417686e501b604ec8b58155023e0f7421996c1071258b410a8095094627f427180ef09aa08ca0aac0db07ae578cb174153ae3e5794274415187ae316206dd16b0a9a475cb7186c501b504ee09d84d907ae4a7c0a2c00302d904eea158549023e03f400183cf07c606fc26a962d0e2a013c45d411f838a055a07ed1670212367c05c90b5093e4b4a07ac6cd023d024e123803f81ea003c09d80830492024c0ff81df04960024019820f02ae5b5431388470f561db43e9817d030247040a680fd06ba06641b2836906d609141169349072a08dc15082a504ce4a4401f81e9002a11c421c843d035d04ee0498145034a00cc0ab96d50f5624741ca41118c825b7437f40f5828a0692049c0c701ea0914088813b237a1ffc0a281f50012083c9e6807f00d2063203fc07f0125051600796db03fd04ee0ef800f03fe406c124413180fe06ba088c14d022204b6034808e8223003c0ff80c7237a1eac08881299f6a0692088d1bd0f561ffc004820f2ca645fa07ac1df001e07fc8de86e30f561db407a978d041d03d61968009004a06941249667054e17a419895f080cb100c03240e38812019206fc40700c9035e205806481a7104403240c3882a019205cc40d00c902de20780648163101403240a98826019204ec4b900c9026630d8064812f157c0ba408f8af202e2044c57d0171021e2bf80b880ff114c05c40778b1a02e2036c163017101a627d80b880ab5f340b5404f80aa013a033c6c902750166050809680870024021402d895a00b2023c2390669009e2c08585036500960128047004e205c05c4047abc60264a8a4027834a031c01380650c2a1b242d84027804a009c2a8816c804f0094013855102ad009e978822510ca203c0d280c7232e551c0f581e90766)))) (q (q (ReplayFast.packedGroup 6 0x6e43ad9225027a1afc02092728133000c04ac3530255024e1f78b0f010a1afc58b40918eae16e202ac0f100a9022e0018079018d022605a972a810b084c1b48b0e8107001419381ab0a52051203fd0e7016202e4868917d1b5101ee156848480eb01d42008005000601ec109801100fe0c9c30e8bcf2db6003c56c407f800a50ac0e0800302563a9caa7821680f701d403b8079000a172c1098003253e02743be805b054e0d7c5658351164901e6a15800480ef0014200801100062dca03ac005036201d403b800316ed01de109887d000901d600180052a9e084c035c6b12c5e2c3a013c02701c10196aa7800480c3239c22080b10dce3ada012c5810b0a009202bc78f2411013eb3884e0808b02a40588dbe807f00fc06180b701c636c201fc03f1b7601946e24033a21a037c6e940218066011402780530152008469a4053a1ee158c7bf404f818602dc09f4045808a030c05b8db8808b374405490fa806704ec26780d3006500fe06980d721e900d6a6880048037030c09c4015800a0f9400884e0800b004c0024007819600fa002c003000a00d41624005800a001c00d800301ea03cc1a9804504ee039c30987a8800b01140028015000654540078074802b000c0b2400586a609dc00a83590006013c0028156808b07d400ac0090006545407991bd0f56003c10780152f1a0912020c5810259001e00980070b5e000c1238041049100fe04c8698800f002400181a5000e01140f8800304920d640ee8133087e000c01f864329c220a442381df0d1e026a003c0450006031c001824702660774124843f007e0cb412f81ff00121eec11680532a2a190c00340538c8618aa027c0090006024c1234045801e000c063803f065a000c00482470126055c2ea813326aa4c144a384730a7203442cd865d116e171a01fc00f002a09da01ac00f002b0d4c00a402580da023a00ac00300265454123822503fe21943718aab236e1ecc3b687ff0252004ca8a803f0b0208940ef81fb0b660604063809101062f34042807680275b840098025023e000c00a96e109aa011401a8025009e0424063404f813a0692022c04506a6013cb7080150305013eb70801509aa0422022c0152dc2011201ac003002a5b8426a8013021200d40ab40458012135426488da806b1ac403c40339f16449c2b1911a80275b8400a84d50025008e6878efd01723bb2009d6e101560094009900b277a008c12a84e1218600cc17d8d9d0172027c85f4033adc20094009900b006603ac45595990a3100ce01296e10026402c9de802304aa13847e34023802613cc28d80252dc2008c00993bd2016005401980ab008a00d404a80570b1e33e201ac023006a000c0274045808a5b8401980250046004c9de900b002a13cc29781470052042c4d993550006039422281ff00a610cc04a825109aa404a029c0252dc2008c019852f008a00540a3810b13664d5400185ef0356002493386810712022a022c03307c61dbc009900b004a5b8400a84f30182011429781410ff600bc2f781d70d59011605d88ab0046036a019d3af00270094b70801509e6004c03080230066011428980530e4901163b780330046145426a81c1008a3f047e6931d016e00d2030d6e1004a005403083dd07a20aac03589950f120112035c7f900c3018408e806b10665b84012806b11b2095427090c32dc2009403588d904aa1384279851500c204740918013002a089c90490fd1ba60d4c06f812505ae44340f6852b0d5901ae030811d2dc2004c0128015079e144c1a9806b00f6054426a80fc80f701ec26a90c280f706fc4e9406badc2009400a8255235213541c184c921410186b708013004a0b8403583cf0a26014c2f580612cee025485f80e3216a31bc12e406badc2009400a88d909c2095401a406180a6042427082552185004e00980250bea144c0ac404589aa07047e08fc300ca037c01a8b971a8100d626a81c11f8d004e0098353002a004c08081ab2596484c1a780cd0a06049c1f18285279e2a5a009c101002a13cca50800f018a004c1ee8895050a06ac909930923f6033c68684828027031401a8003001e040401296e1002a06ac9099309019e270c0bf801301ee008c1ad4035802a5b84aae40258efe00d40128009002a5b8400181570d620bdc107824702aa5b9c01f403589e6152c28b811d20ea0f1c16796e102ae003c00192f1024a00bc012800906a61ac400a84d5099200d41508207048d00d61c1803503a609a420e8232806b000c136823503b6011403581fe804b1dfc2a584f30a2a0eccb708157000601ea010cdc90ac6374200ac88b002a303400a86cd001e13cc28280250042402c9de807f02ee008c28b851b2e62138412a80612f9a5cf48c9810703a206840a1820502be4b4c0ee88cb0cca42340b08163006a02e462b4061802a0084805807f2e6213cc28d93bd004a008c12a84e101563f1c0e8814300c210b203fc01500424ef480580250006003c0e080ad009e031c0ae8daa809f092413880c68043013c08e807f004223640e08015137e041408181430056009400184f3052a029404480bf0a4a1d7c98e80ed0d020952076cff11fd2158c7ac40bf8382050c36685f5082e1c1c05f835d048e036602d80c6814b13cc13781a680ff013c08e802102060094007823f087200544df81dd0056) (q (ReplayFast.packedGroup 6 0x7404d802b2366013c3178914803b004c01b800500ca00b4000806300160d4c3b9851f06b2003c04c84e901d203bc3a5805d0006064c02795cb08c24c1410d80b1045d002e0098037000a0004031800f013213a4077805d000604ac005801d002e032c01094fd1a0a02a475b4021a60a010a00ec0370a4a043a007c065005a06f40ad936106821dca005c01300ae00042588005013d00060018005018e000c000936106ba0084a8c80590016003c0c9801d07fa007e02d8a6a803b004c010951900b2002c000800f0326000c04e83111d5602dc75b4017802601d2007c013000600b4beb8053118e5682000c01300160084050951900b2000c0de8001032604542fa823b003e000ca5591b7002608ec4324001802600dc0028525037a160400580212a320164001812b00c20004019848500fe024cb5580c68003004c01b80050a3e002c0008529000604ac08980212a320164292806100ae160400e80a10d6e01fc8e180c68017004c0008037000a0084a8c8065005a05340d5806f00161a9c46385470b0206f4007801700fa02f402585d517ba057c02b81ef298a172a025c013037a1604a8c8003006613bc2b487ed236e141c03d80928067004c001823b003f004c00285cb0982084a007c09b037900361a98096801701bc032802d0d5a014c28f800b040100060098003006e008405086ab0d5217c411d804b001e014c0008439003e16040de80330f1a3b3c006814d26fd00360509519015a016400180610326029c0068a60806700dc35586a90096007c01080532a32028403280af0be2016493e914f00c2064c0538926803f00b49b080a30a8d00063558001037a012404340018042546423f80330042546423f86a90096014c3558067003e0002029c013000600b4b9f97d6803f028435485f12a32016400981150006014c18894fd003e13ac03a4053805a064c1a991b3012d012e0098003006e001401080a10d5217c411d86ab2a32149402493e1010e11fc019805300e613040634033800a000c0644021806e00cc2908525118e25d402493e10042021a024d36100ca00b41a38c54804f0e4c2dc40238062008c03286490c5a000c03280270046193c320801104c62c5402486b10d021a0c05982a1014a598c8244027804601940018b088047000c01880270c922d0c0088b3f0c9e098c17686e50c820714024804b0d021a0c05982b5015a029482486e903c20e0cb8c80810ac206b467c8ff70176008c04a40278062193c00182630c82009c34084b10171009e1b48079018e009c0c3805a8177031cb608585026102e61b4807901b102d600980310196084a059c49f27c20ffc1d58636806b35b401a40b1816600d2051c0a3006902be1108034815b08a401a40a5843a00d2050c227006900ce2188032813f36acb1a85ca807f0534194806c806700fc0194043a59a128c021409b80de025c1a98ee4813316a425192cc8127032c0b48b60811709f410b836914d6090c1094089ae3e4c9a041c08902f62d1a03fc3f904e2027455140578d6601d2022c1f300ad00ce03f8045006501fe6da90fd017243c200cc353003101ce10980cb02d230a2029c05321f50016050800480230044002406f82e6001202ec1790009016602c800480ab1224002405188d20012021c043000901261a18004807b59fc0024037a9ee0012016c6c30009008e2ab8004800300d40118ed11dfa00b411082271d8a3b0413d80312a3200042fd85ff1dfe3bb407c93e125aa240401e4031a53e0012016c005253e00140118ed11a1e037402e802d00923bf40098035064e3be4054852d0a4a3ba47498efb073e4ad41f28899033e59b40188051124a118c8bd8ec100023bfc130827f25f9008e002942b006a3bf40df821d1d8a088c76081c90452000c011871b0ee217ec77f8049095a00dc749810d1dc219f4216804c8073231c4ba4037809214b477c4023804600d477e81bf043a3b141118ec101aa3ac402a973d2f9a4c9c42a8e931dc23a6c1798c2f01fe02ba011c03504463b041148d0f006e3bf4039803900de3be40118ee90a5a0e7c216973d07fd00b600286c5005a012429686da809300140118553086900b600280490aa6008c0028e93006a0c9c7688efd1a1e037402e85530a4a3bec0cf807f1d8a08640168ec126aa3bfc13f86710936073c12c825b10f23b2a03fc0051dfa343c2a980a91dd20e7ca1586c500263b440df820b045e24940f981fd0bd6274c976879b13d63b2c0e68eb10382063c0bb84810002313c5a086231371017e0028035064e0106001808b0b5e01040448353013101268c48004808301fc04980410006022c7708f37009a017c07d85af006a05248718da91fa645f4113822103825f4c8689015207605dc0d481a3039201248728f7b0eb616140dc407f800a024c001809b01060d4c04490e30a5a154c03f90d88107026c04980030116020c04f83530111027e872852921c5020e01a858506a602240418fd48137022c2d780998382000c03a8041009a026c5358a6706d20262049c003012601d41ae8041011616bc02681c1013229ac04dc1171d61026602d808a81270014372809300690106002804100061b9401a812b01270c9c3d64041800a00d41938003025606240018099011200d4095808b022a024c87180831e6e05dc7bd819701fe) (ReplayFast.packedGroup 5 0x24032801129fa022c4344005800a2cfc05a80130426001459f8031038a1a62002c011000302ac00180130002001c032800501160d4c0414007806201e400582ed0002031c00680890382119421b8007173e2d0c35f80232e1e0d4c59740078026027402090e921ce001c5a3400d8026031c00582ed000a00040068fd90706054c1a98ff3013a0c42006c013018e002c0008005022a003c00695190326053407c8b9f16e62d0c01f872f165d003e00980c700ea0c4408b809d003d0036063800b0002001407c82ed173e1afc9f985810b0a01a41a9808f070606ac322400b800a01940098b190c3a2c2410b943506b22b0a003c6710cde009a002c003000201940038383010601e400583590009002e009812b03823aa2003c351000b001c002800100ca000c3168b9f168623a45c840078062004c002800304760194000800704262b2c5bb80852869001e0098005000608ec0328001000e023459f8b152e122b3a002c003006201940008005001601e400980c7013a16e43ff87fd10121f7c8a187b31f6a2b0c5658ad52d3a0e94286400b802600040028b4700f2031c04e805f086e087c214802301f23ff2002c003002600045cf836d16860194b17862c800300c4005800500020ecc01b814d00de08040068581037a5aa400b400d80ca06ac01680490072151a005c00500020ecc0ad9635002d00160098001006e0014032802d0016056c00683c30032011400a800f0b5216ac294801d06a617dc4ca8021076257b408985d503222f74230821f0901008600980370002002c0ad800d07860074032802d00320d4c001800f0a4a011435482d7006a04140c9847b023100760098065005a0d4c01d400f80260004005815b001a0f0c032802d003201140078015800a000c27e84ff139e5cc4017400f80ca00b4000800b006e056c1ac83b306a601542a39635002600dc000800b02b600340078065005a0f0c00c9361000601143ec92eb06a61dcc67e835d118e25d4160826315962dcc0238b24801f004c001802d27ae00f41d0945b00e2064a006c013000a0abc49c97cd2e7a19e402c843700020ecc01b8065000600b41a987732fb6160428f821b045e4bb42408439001a084c2e585b310121ecc1c78b0f06be2c92006c137235e4c52005c00b00de019401681bd00da1dca005c06f0002002c0068013005a10ec2ea91b280170004005806f00ca000c016801506a6003c3b997db12290056009806f00024674006400f83161202005c01300de0194002802d002a087c23a8359001e0d4c04d80290876093c9758bdc80030014032802d0002018c10f8099001e002c1a9877300a2))) (q (ReplayFast.packedGroup 2 0x31c03285b30ffa20248a187b322ae5e341a98b068017002c0028079018e00c40328001002216149e687ff0ffa1f7c8a1813722ae032c58a400b802600140328001001219b403b806b16ed001e009804d00f2031c0188075038204ac0038eb7001602a405b809080171434b2787df0035001e00980050002) (q (ReplayFast.packedGroup 1 0x4c03280010012002c58e8011000a08eca3d8b328017004c003800500f2031c000800900ca004411d800b00d2003401280832381003603c8007000a) (ReplayFast.packedGroup 0 0x1800706a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37849 : (runProg 6 (evenMask 217) (s37849,get4 s37849 0) p37849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h44 h46 h51 h54 h61 h64 h76 h84 h94 h96 h107 h115 h116
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s37849 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z7502 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z905 84),(R Z4743 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,Z5529,Z1818,Z1818⟩,⟨(R u51 Z2629 51),Z6905,(R u51 Z2629 51),(R u51 Z2629 51)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3974 u76 76),(R Z7682 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z4952,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5704,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7027 u44 44),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4268 u26 26),(R Z7815 u116 116),(R u65 Z415 65)⟩,⟨Z1370,Z5308,Z1370,Z1370⟩,⟨(R u121 Z2126 121),(R Z6727 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3263 u125 125),(R Z7167 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4466 u96 96),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1600 u96 96),(R Z5395 u26 26),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2401,(R Z6825 u44 44),Z2401,Z2401⟩,⟨Z3524,(R Z7375 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R (R Z7562 u44 44) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z1004 84),(R (R Z4792 u26 26) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1851,(R Z5594 u96 96),Z1851,Z1851⟩,⟨(R Z2692 u20 20),(R (R Z6936 u16 16) u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z289,(R Z4034 u76 76),(R (R Z7737 u28 28) u44 44),Z289⟩,⟨Z1182,Z5005,Z1182,Z1182⟩,⟨(R u71 Z2012 71),Z5778,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z7069 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,(R Z4308 u26 26),(R Z7839 u44 44),Z484⟩,⟨Z1393,(R Z5328 u26 26),Z1393,Z1393⟩,⟨(R u107 Z2217 107),(R Z6760 u44 44),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3355,Z7203,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),Z4508,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5417 u26 26),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2439 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3596,(R Z7416 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,Z7604,(R u1 Z44 1)⟩,⟨Z1049,(R (R Z4836 u76 76) u96 96),Z1049,Z1049⟩,⟨Z1885,(R Z5648 u96 96),Z1885,Z1885⟩,⟨Z2825,(R Z6969 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),Z4100,(R Z7760 u28 28),(R u71 Z324 71)⟩,⟨Z1235,Z5056,Z1235,Z1235⟩,⟨Z2054,Z5869,Z2054,Z2054⟩,⟨(R u57 (R u51 Z3033 51) 57),Z7090,(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩⟩,⟨⟨(R u107 Z532 107),Z4368,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u94 Z1476 94),(R (R Z5348 u26 26) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u107 Z2238 107),(R (R Z6783 u16 16) u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3415,(R Z7283 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4636,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1731,Z5448,Z1731,Z1731⟩,⟨Z2498,(R Z6865 u44 44),Z2498,Z2498⟩,⟨Z3651,(R (R Z7445 u16 16) u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,Z7642,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z4921 u26 26),Z1088,Z1088⟩,⟨Z1923,Z5670,Z1923,Z1923⟩,⟨(R Z2872 u115 115),(R Z6993 u28 28),(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u7 Z344 7),Z4223,Z7786,(R u7 Z344 7)⟩,⟨Z1322,(R Z5235 u96 96),Z1322,Z1322⟩,⟨Z2077,Z6473,Z2077,Z2077⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7140,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z632,Z4419,Z632,Z632⟩,⟨Z1555,(R Z5367 u26 26),Z1555,Z1555⟩,⟨Z2306,(R Z6808 u28 28),Z2306,Z2306⟩,⟨Z3449,Z7323,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z854 65),Z4684,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,Z5498,Z1757,Z1757⟩,⟨Z2560,(R Z6886 u16 16),Z2560,Z2560⟩,⟨Z3710,(R (R Z7466 u16 16) u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R Z7512 u28 28),(R u1 Z12 1)⟩,⟨Z915,(R Z4770 u76 76),Z915,Z915⟩,⟨Z1824,Z5549,Z1824,Z1824⟩,⟨(R u51 Z2637 51),Z6919,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3988 u26 26) u76 76),Z7713,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4966 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z5715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z7032 u44 44) u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4282 u26 26),(R Z7823 u44 44),(R u65 Z424 65)⟩,⟨Z1376,(R (R Z5314 u26 26) u96 96),Z1376,Z1376⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6738 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3323,(R Z7173 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R u94 Z684 94),Z4473,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1604 u96 96),(R Z5400 u26 26),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2426 u43 43),(R Z6829 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3534,Z7389,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7572,(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),(R (R Z4797 u26 26) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1859,(R Z5602 u96 96),Z1859,Z1859⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6940 u16 16),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R Z4048 u76 76),(R Z7742 u28 28),Z296⟩,⟨Z1202,Z5030,Z1202,Z1202⟩,⟨(R u71 Z2019 71),Z5826,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7073 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4315,(R Z7848 u116 116),(R Z488 u76 76)⟩,⟨(R u84 Z1435 84),(R Z5333 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2222 107),Z6767,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3373,(R Z7236 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),Z4532,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5425,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2444 107),Z6851,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3614,(R Z7425 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,Z7615,(R u65 Z64 65)⟩,⟨Z1062,(R Z4857 u76 76),Z1062,Z1062⟩,⟨Z1898,Z5655,Z1898,Z1898⟩,⟨(R u51 Z2830 51),Z6976,(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u71 Z328 71),Z4116,(R (R Z7765 u28 28) u44 44),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),(R Z5197 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2061,Z5977,Z2061,Z2061⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7107,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z548,Z4374,Z548,Z548⟩,⟨Z1487,(R Z5352 u26 26),Z1487,Z1487⟩,⟨(R u107 Z2269 107),(R Z6788 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3425,(R Z7294 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),Z4642,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z5457,Z1741,Z1741⟩,⟨(R Z2505 u128 128),Z6869,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3663,(R (R (R Z7449 u16 16) u28 28) u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R Z7656 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z4938 u26 26),Z1103,Z1103⟩,⟨Z1931,Z5684,Z1931,Z1931⟩,⟨(R Z2876 u115 115),(R (R Z6997 u28 28) u44 44),(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u71 Z364 71),Z4244,Z7790,(R u71 Z364 71)⟩,⟨(R u94 Z1331 94),Z5250,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2081,Z6577,Z2081,Z2081⟩,⟨Z3231,Z7147,Z3231,Z3231⟩⟩,⟨⟨Z641,(R Z4430 u96 96),Z641,Z641⟩,⟨Z1560,(R Z5372 u26 26),Z1560,Z1560⟩,⟨(R (R Z2318 u46 46) u61 61),Z6812,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3455,(R Z7349 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z871,Z4691,Z871,Z871⟩,⟨Z1761,Z5508,Z1761,Z1761⟩,⟨(R Z2586 u54 54),Z6890,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3733,(R Z7474 u16 16),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7521,(R u1 Z18 1)⟩,⟨(R u84 Z945 84),(R Z4783 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1831,Z5576,Z1831,Z1831⟩,⟨(R u51 Z2669 51),Z6926,(R u51 Z2669 51),(R u51 Z2669 51)⟩⟩,⟨⟨Z247,(R (R Z4000 u76 76) u96 96),(R Z7719 u44 44),Z247⟩,⟨(R u71 Z1163 71),(R Z4984 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),Z5741,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2937 57),(R Z7036 u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4292 u26 26),(R Z7827 u44 44),(R u65 Z431 65)⟩,⟨Z1384,(R Z5319 u26 26),Z1384,Z1384⟩,⟨Z2171,(R Z6744 u44 44),Z2171,Z2171⟩,⟨Z3331,(R Z7191 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R u94 Z695 94),Z4482,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5405 u26 26),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2430,(R Z6835 u44 44),Z2430,Z2430⟩,⟨Z3550,(R (R Z7393 u44 44) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3824,(R Z7591 u28 28),Z35⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4811 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1867 u116 116),(R Z5611 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2758,(R (R Z6944 u16 16) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z308 7),(R Z4060 u26 26),(R Z7748 u28 28),(R u7 Z308 7)⟩,⟨(R u84 Z1209 84),Z5038,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7077 u16 16),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4320 u96 96),(R Z7852 u116 116),(R Z492 u76 76)⟩,⟨Z1461,(R Z5338 u26 26),Z1461,Z1461⟩,⟨(R u107 Z2226 107),Z6772,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3380,(R Z7252 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z748 71),Z4566,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5436 u96 96),Z1706,Z1706⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6856,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3618,(R (R Z7430 u16 16) u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,Z7626,(R u65 Z68 65)⟩,⟨Z1072,(R Z4879 u76 76),Z1072,Z1072⟩,⟨Z1903,Z5660,Z1903,Z1903⟩,⟨Z2849,Z6981,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z332 71),(R Z4192 u26 26),Z7771,(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5204 u26 26),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2068,Z6073,Z2068,Z2068⟩,⟨(R (R Z3092 u44 44) u64 64),Z7123,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z615,Z4392,Z615,Z615⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5357 u26 26),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u107 Z2274 107),(R Z6792 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3433,(R Z7298 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z827 1),Z4651,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1749,Z5471,Z1749,Z1749⟩,⟨(R u57 Z2512 57),Z6875,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3672,(R Z7455 u16 16),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z163,Z3882,(R Z7665 u116 116),Z163⟩,⟨(R u94 Z1116 94),(R Z4942 u26 26),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5691,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2885,(R Z7005 u44 44),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z368 71),(R Z4254 u26 26),Z7798,(R u71 Z368 71)⟩,⟨Z1355,Z5260,Z1355,Z1355⟩,⟨(R u57 Z2100 57),(R Z6716 u16 16),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7155,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z649,(R Z4443 u96 96),Z649,Z649⟩,⟨Z1579,(R Z5378 u26 26),Z1579,Z1579⟩,⟨Z2334,(R Z6816 u116 116),Z2334,Z2334⟩,⟨Z3498,(R Z7357 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z892 84),Z4722,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,(R Z5514 u96 96),Z1765,Z1765⟩,⟨(R (R Z2610 u116 116) u122 122),Z6894,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3739,(R Z7480 u16 16),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,Z7547,(R u65 Z22 65)⟩,⟨(R u84 Z998 84),(R (R Z4787 u26 26) u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1845,(R Z5587 u96 96),Z1845,Z1845⟩,⟨Z2677,(R Z6930 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z269,(R Z4018 u76 76),(R Z7733 u28 28),Z269⟩,⟨(R u71 Z1171 71),Z4995,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),Z5772,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z7053 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z462,(R Z4304 u26 26),(R Z7833 u44 44),Z462⟩,⟨Z1389,(R Z5324 u26 26),Z1389,Z1389⟩,⟨(R Z2186 u122 122),Z6752,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3341,(R Z7197 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),Z4498,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5413 u26 26),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2434 107),(R Z6841 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3591,(R Z7404 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,Z7599,(R u1 Z39 1)⟩,⟨Z1032,(R Z4824 u76 76),Z1032,Z1032⟩,⟨Z1871,(R Z5631 u96 96),Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6955 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4080,(R Z7754 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z1221 84),Z5046,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2047,Z5858,Z2047,Z2047⟩,⟨(R u57 (R u51 Z3020 51) 57),(R Z7081 u16 16),(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4360,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5342 u26 26) u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2234 107),(R Z6777 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3386,(R Z7261 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z788,Z4582,Z788,Z788⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6860,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3642,(R Z7439 u16 16),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z87,Z3864,(R Z7633 u28 28),Z87⟩,⟨Z1076,(R Z4899 u76 76),Z1076,Z1076⟩,⟨Z1919,Z5665,Z1919,Z1919⟩,⟨Z2859,(R Z6988 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z337 7),Z4206,Z7777,(R u7 Z337 7)⟩,⟨(R u94 Z1315 94),Z5212,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2073,(R Z6321 u16 16),Z2073,Z2073⟩,⟨Z3107,(R Z7132 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z625,Z4411,Z625,Z625⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5362 u26 26),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2282,(R Z6796 u28 28),Z2282,Z2282⟩,⟨Z3443,(R Z7302 u16 16),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),Z4668,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1753,Z5486,Z1753,Z1753⟩,⟨(R u121 Z2542 121),(R Z6881 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R (R Z7459 u16 16) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3895 u76 76),Z7672,(R u84 Z183 84)⟩,⟨(R u7 Z1132 7),(R Z4948 u26 26),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z5696,Z1957,Z1957⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7020 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4262 u26 26) u96 96),(R Z7806 u116 116),Z387⟩,⟨(R Z1363 u28 28),Z5275,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),Z6720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7163 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z657,(R Z4459 u96 96),Z657,Z657⟩,⟨Z1594,(R Z5390 u26 26),Z1594,Z1594⟩,⟨(R (R Z2344 u110 110) u125 125),Z6820,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3517,Z7364,Z3517,Z3517⟩⟩,⟨⟨(R u84 Z901 84),Z4732,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u107 Z1793 107),Z5522,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u51 Z2619 51),Z6898,(R u51 Z2619 51),(R u51 Z2619 51)⟩,⟨Z3756,(R (R Z7485 u16 16) u44 44),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z7503,(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R Z4749 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,Z5530,Z1819,Z1819⟩,⟨(R u51 Z2630 51),Z6906,(R u51 Z2630 51),(R u51 Z2630 51)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3976 u76 76),(R (R Z7683 u44 44) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4953 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5705,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7028,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4272 u26 26),(R Z7817 u116 116),(R u65 Z418 65)⟩,⟨Z1372,Z5310,Z1372,Z1372⟩,⟨(R u121 Z2128 121),(R Z6729 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R (R Z7168 u44 44) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z679,(R Z4467 u96 96),Z679,Z679⟩,⟨(R Z1601 u96 96),(R Z5396 u26 26),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2403,Z6826,Z2403,Z2403⟩,⟨Z3527,(R Z7379 u44 44),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R Z7568 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z1007 84),(R (R Z4793 u26 26) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1853,(R Z5595 u96 96),Z1853,Z1853⟩,⟨Z2719,(R Z6937 u16 16),Z2719,Z2719⟩⟩,⟨⟨Z291,(R Z4040 u76 76),(R (R Z7739 u28 28) u116 116),Z291⟩,⟨Z1191,Z5009,Z1191,Z1191⟩,⟨(R u71 Z2013 71),Z5784,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R Z7070 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z485,(R Z4310 u26 26),(R (R Z7844 u44 44) u116 116),Z485⟩,⟨(R u84 Z1422 84),(R Z5329 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2219 107),(R Z6762 u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3357,Z7204,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),Z4510,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5419,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2440 107),Z6848,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3610,(R (R Z7419 u16 16) u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,Z7612,(R u1 Z45 1)⟩,⟨Z1053,(R (R Z4837 u76 76) u96 96),Z1053,Z1053⟩,⟨Z1893,(R Z5650 u96 96),Z1893,Z1893⟩,⟨(R u51 Z2826 51),(R Z6972 u28 28),(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u71 Z325 71),Z4108,(R (R Z7761 u28 28) u116 116),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R Z5193 u26 26),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,Z5871,Z2055,Z2055⟩,⟨(R u121 Z3045 121),(R Z7091 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4370 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u94 Z1478 94),(R (R Z5349 u26 26) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u107 Z2239 107),(R Z6784 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3417,(R Z7285 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z808 u96 96),Z4638,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1735,Z5451,Z1735,Z1735⟩,⟨(R (R Z2501 u110 110) u128 128),Z6866,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3654,(R (R Z7446 u16 16) u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R Z7645 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4925,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨(R Z2873 u115 115),(R Z6994 u28 28),(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u71 Z361 71),Z4224,(R Z7787 u44 44),(R u71 Z361 71)⟩,⟨(R u94 Z1325 94),(R Z5245 u96 96),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2078,(R Z6485 u116 116),Z2078,Z2078⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7141 u44 44),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z635,Z4420,Z635,Z635⟩,⟨Z1556,(R Z5369 u26 26),Z1556,Z1556⟩,⟨Z2310,Z6809,Z2310,Z2310⟩,⟨Z3451,(R Z7333 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z856 65),Z4686,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,Z5504,Z1758,Z1758⟩,⟨(R Z2581 u54 54),Z6887,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3712,(R Z7469 u16 16),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7513,(R u1 Z13 1)⟩,⟨Z917,(R Z4778 u76 76),Z917,Z917⟩,⟨Z1825,Z5550,Z1825,Z1825⟩,⟨(R u51 Z2639 51),Z6920,(R u51 Z2639 51),(R u51 Z2639 51)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3992 u76 76),(R Z7714 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z4977,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),Z5730,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2933 57),(R Z7033 u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4284 u26 26),Z7824,(R u65 Z427 65)⟩,⟨Z1378,(R Z5315 u26 26),Z1378,Z1378⟩,⟨(R Z2161 u46 46),Z6739,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3325,(R Z7184 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z686 94),Z4474,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1605,(R Z5401 u26 26),Z1605,Z1605⟩,⟨(R Z2427 u43 43),Z6830,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3545,(R Z7390 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,Z7577,(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),(R (R Z4798 u26 26) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1862,(R Z5606 u96 96),Z1862,Z1862⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6941 u16 16),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z297,Z4056,(R Z7743 u28 28),Z297⟩,⟨(R Z1203 u20 20),Z5032,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2021 71),Z5833,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z7074 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4316,(R (R Z7849 u44 44) u116 116),(R Z489 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5334 u26 26),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u107 Z2223 107),(R Z6769 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3375,(R Z7248 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),Z4540,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5429,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2446 107),(R Z6852 u44 44),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3615,(R Z7426 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7616 u116 116),(R u65 Z65 65)⟩,⟨Z1064,(R Z4865 u76 76),Z1064,Z1064⟩,⟨Z1899,Z5656,Z1899,Z1899⟩,⟨(R u51 Z2832 51),(R Z6978 u44 44),(R u51 Z2832 51),(R u51 Z2832 51)⟩⟩,⟨⟨(R u71 Z329 71),Z4118,(R (R Z7766 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),(R Z5198 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2062,Z6001,Z2062,Z2062⟩,⟨(R u121 Z3057 121),Z7113,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4376,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1490,(R Z5353 u26 26),Z1490,Z1490⟩,⟨(R u107 Z2270 107),(R (R Z6789 u16 16) u44 44),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3427,(R Z7295 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z817 1),Z4644,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z5462,Z1743,Z1743⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6870 u44 44),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3665,(R (R Z7450 u16 16) u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,Z7659,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u94 Z1107 94),(R (R Z4939 u26 26) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R Z2877 u115 115),(R (R Z6999 u28 28) u116 116),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u71 Z365 71),Z4246,(R (R Z7792 u44 44) u116 116),(R u71 Z365 71)⟩,⟨(R Z1338 u122 122),Z5252,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2082,Z6597,Z2082,Z2082⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7148 u44 44),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z644,(R Z4438 u96 96),Z644,Z644⟩,⟨Z1562,(R Z5374 u26 26),Z1562,Z1562⟩,⟨(R (R Z2319 u46 46) u61 61),Z6813,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3456,Z7350,Z3456,Z3456⟩⟩,⟨⟨Z883,Z4692,Z883,Z883⟩,⟨Z1762,(R Z5509 u96 96),Z1762,Z1762⟩,⟨Z2596,(R Z6891 u28 28),Z2596,Z2596⟩,⟨Z3735,(R (R Z7475 u16 16) u44 44),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R (R Z7529 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z948 84),(R (R Z4784 u26 26) u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,Z5582,Z1834,Z1834⟩,⟨(R u51 Z2671 51),Z6927,(R u51 Z2671 51),(R u51 Z2671 51)⟩⟩,⟨⟨Z265,(R Z4002 u76 76),(R Z7723 u44 44),Z265⟩,⟨(R u71 Z1165 71),(R Z4989 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),Z5748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7048,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R Z4298 u26 26),(R (R Z7828 u44 44) u116 116),Z436⟩,⟨Z1385,(R Z5320 u26 26),Z1385,Z1385⟩,⟨Z2177,(R Z6746 u116 116),Z2177,Z2177⟩,⟨Z3333,(R (R Z7192 u16 16) u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z700 u110 110),Z4488,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5406 u26 26),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2431,Z6838,Z2431,Z2431⟩,⟨Z3574,(R Z7394 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R (R Z7593 u28 28) u44 44),(R u1 Z36 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4812 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1868 u116 116),(R Z5615 u96 96),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2761,(R Z6945 u16 16),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),Z4062,(R Z7749 u28 28),(R u7 Z316 7)⟩,⟨Z1212,Z5039,Z1212,Z1212⟩,⟨Z2041,Z5848,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7078 u16 16) u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z493,Z4322,Z493,Z493⟩,⟨Z1464,(R Z5339 u26 26),Z1464,Z1464⟩,⟨(R u107 Z2228 107),Z6773,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3382,(R (R Z7253 u28 28) u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),Z4568,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5437 u96 96),Z1712,Z1712⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6857,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3619,(R Z7436 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R (R Z7628 u44 44) u116 116),(R u65 Z69 65)⟩,⟨Z1073,(R Z4881 u76 76),Z1073,Z1073⟩,⟨Z1905,Z5661,Z1905,Z1905⟩,⟨Z2853,(R Z6982 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z333 71),Z4196,(R Z7772 u44 44),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R Z5206 u26 26),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2070,Z6273,Z2070,Z2070⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7124 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z618,Z4396,Z618,Z618⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5359 u26 26),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u107 Z2276 107),Z6793,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3434,(R Z7299 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z840 65),Z4652,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,Z5472,Z1750,Z1750⟩,⟨(R u57 (R u51 Z2518 51) 57),(R Z6876 u116 116),(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,⟨Z3675,(R Z7456 u16 16),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3883,Z7667,(R Z164 u20 20)⟩,⟨(R u94 Z1119 94),(R Z4944 u26 26),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5692,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2888,Z7006,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z369 71),(R Z4255 u26 26),(R Z7799 u44 44),(R u71 Z369 71)⟩,⟨Z1358,Z5262,Z1358,Z1358⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6717,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3254,(R Z7156 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z650,(R Z4446 u96 96),Z650,Z650⟩,⟨Z1590,(R Z5379 u26 26),Z1590,Z1590⟩,⟨Z2336,Z6817,Z2336,Z2336⟩,⟨Z3501,(R (R Z7358 u28 28) u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z894 84),Z4724,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u51 Z1768 51),(R Z5515 u96 96),(R u51 Z1768 51),(R u51 Z1768 51)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6895,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3752,(R (R Z7481 u16 16) u116 116),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R Z7550 u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R (R Z4788 u26 26) u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1846,(R Z5588 u96 96),Z1846,Z1846⟩,⟨Z2678,Z6931,Z2678,Z2678⟩⟩,⟨⟨Z270,(R Z4022 u76 76),(R Z7734 u28 28),Z270⟩,⟨(R u71 Z1172 71),Z4996,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),Z5773,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7063,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4305 u26 26),(R Z7835 u116 116),(R Z465 u26 26)⟩,⟨Z1390,(R Z5325 u26 26),Z1390,Z1390⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6754 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3351,(R (R Z7198 u16 16) u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),Z4502,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5414 u26 26),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2435,(R Z6842 u28 28),Z2435,Z2435⟩,⟨Z3593,(R (R Z7407 u16 16) u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,Z7600,(R u1 Z40 1)⟩,⟨Z1041,(R Z4825 u76 76),Z1041,Z1041⟩,⟨Z1873,(R Z5636 u96 96),Z1873,Z1873⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6957 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4082,(R (R Z7755 u28 28) u44 44),(R u71 Z320 71)⟩,⟨Z1224,Z5052,Z1224,Z1224⟩,⟨Z2050,Z5860,Z2050,Z2050⟩,⟨(R u57 Z3022 57),Z7083,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4362,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5344 u26 26) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2235 107),(R Z6779 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3388,Z7273,Z3388,Z3388⟩⟩,⟨⟨Z799,Z4584,Z799,Z799⟩,⟨Z1724,Z5444,Z1724,Z1724⟩,⟨Z2485,(R Z6861 u116 116),Z2485,Z2485⟩,⟨Z3644,(R (R Z7442 u16 16) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z7634,Z88⟩,⟨Z1077,(R Z4901 u76 76),Z1077,Z1077⟩,⟨Z1920,Z5666,Z1920,Z1920⟩,⟨Z2860,Z6989,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z338 7),Z4210,(R Z7780 u116 116),(R u7 Z338 7)⟩,⟨Z1317,Z5220,Z1317,Z1317⟩,⟨Z2074,(R (R Z6333 u16 16) u44 44),Z2074,Z2074⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7133 u28 28) u44 44),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z626,Z4412,Z626,Z626⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5363 u26 26),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2285,Z6799,Z2285,Z2285⟩,⟨Z3445,(R (R Z7303 u16 16) u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),Z4670,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,Z5490,Z1754,Z1754⟩,⟨(R u121 Z2550 121),(R Z6883 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3696,(R Z7461 u16 16),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3899,Z7673,(R u84 Z186 84)⟩,⟨(R u7 Z1135 7),(R Z4949 u26 26),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z5697,Z1963,Z1963⟩,⟨(R (R Z2902 u54 54) u64 64),Z7022,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4263 u26 26) u96 96),Z7809,(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),Z5290,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7164,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4460 u96 96),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1595,(R Z5391 u26 26),Z1595,Z1595⟩,⟨(R (R Z2345 u110 110) u125 125),Z6822,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3519,Z7365,Z3519,Z3519⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4735 u26 26) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u107 Z1796 107),Z5524,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u51 Z2620 51),(R Z6899 u116 116),(R u51 Z2620 51),(R u51 Z2620 51)⟩,⟨Z3757,(R (R Z7486 u16 16) u116 116),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R Z7508 u44 44),(R u1 Z6 1)⟩,⟨Z909,(R (R Z4768 u26 26) u76 76),Z909,Z909⟩,⟨Z1821,Z5531,Z1821,Z1821⟩,⟨(R u51 Z2632 51),(R Z6913 u44 44),(R u51 Z2632 51),(R u51 Z2632 51)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3982 u76 76),(R Z7684 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z4964,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5706,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7030,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4274 u26 26),(R Z7819 u44 44),(R u65 Z421 65)⟩,⟨Z1373,Z5312,Z1373,Z1373⟩,⟨Z2136,(R Z6733 u16 16),Z2136,Z2136⟩,⟨Z3321,(R Z7169 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z680,(R Z4468 u96 96),Z680,Z680⟩,⟨(R Z1602 u96 96),(R Z5397 u26 26),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2404,(R Z6827 u116 116),Z2404,Z2404⟩,⟨Z3528,(R Z7384 u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,Z7569,(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),(R (R Z4795 u26 26) u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1855,(R Z5596 u96 96),Z1855,Z1855⟩,⟨Z2735,(R Z6938 u16 16),Z2735,Z2735⟩⟩,⟨⟨Z294,(R Z4042 u76 76),(R Z7740 u28 28),Z294⟩,⟨Z1196,Z5010,Z1196,Z1196⟩,⟨(R u71 Z2016 71),Z5786,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R Z7071 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z486,(R Z4311 u26 26),(R Z7845 u44 44),Z486⟩,⟨Z1424,(R Z5330 u26 26),Z1424,Z1424⟩,⟨(R u107 Z2220 107),(R Z6764 u16 16),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3359,Z7218,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z736 71),Z4512,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z5421,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2441,Z6849,Z2441,Z2441⟩,⟨Z3611,(R (R Z7421 u16 16) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,Z7613,(R u65 Z62 65)⟩,⟨Z1058,(R Z4847 u76 76),Z1058,Z1058⟩,⟨Z1894,(R Z5652 u96 96),Z1894,Z1894⟩,⟨Z2827,Z6973,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z326 71),Z4112,(R (R Z7763 u28 28) u44 44),(R u71 Z326 71)⟩,⟨(R u121 Z1265 121),(R (R Z5195 u26 26) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2058,Z5872,Z2058,Z2058⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7102,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4371 u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u94 Z1481 94),(R (R Z5350 u26 26) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u107 Z2240 107),(R Z6785 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3422,(R (R Z7288 u44 44) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4639,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1739,Z5452,Z1739,Z1739⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6867 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3656,(R (R Z7447 u16 16) u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R (R Z7648 u28 28) u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4935,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,Z5680,Z1925,Z1925⟩,⟨(R Z2874 u115 115),(R Z6995 u28 28),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u71 Z362 71),Z4227,Z7788,(R u71 Z362 71)⟩,⟨(R u94 Z1326 94),Z5247,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2079,Z6489,Z2079,Z2079⟩,⟨Z3211,(R Z7143 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z637,(R Z4422 u96 96),Z637,Z637⟩,⟨Z1557,(R Z5370 u26 26),Z1557,Z1557⟩,⟨Z2313,Z6810,Z2313,Z2313⟩,⟨Z3452,(R Z7339 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z859,Z4688,Z859,Z859⟩,⟨Z1759,Z5506,Z1759,Z1759⟩,⟨(R Z2582 u54 54),Z6888,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3713,(R (R Z7470 u16 16) u44 44),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R Z7518 u44 44),(R u1 Z14 1)⟩,⟨(R u51 Z935 51),(R Z4781 u76 76),(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1828,Z5564,Z1828,Z1828⟩,⟨(R u51 Z2667 51),Z6923,(R u51 Z2667 51),(R u51 Z2667 51)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3996 u76 76),(R Z7716 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z4978,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),Z5736,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2935 57),(R Z7034 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4286 u26 26),(R Z7825 u116 116),(R u65 Z428 65)⟩,⟨Z1379,(R Z5316 u26 26),Z1379,Z1379⟩,⟨(R (R Z2162 u44 44) u46 46),Z6741,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3326,(R Z7188 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z690 94),Z4475,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5402 u26 26),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),Z6832,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3546,Z7391,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,Z7587,(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4799 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1865 u116 116),(R Z5607 u96 96),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6942 u16 16) u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z298,(R Z4058 u26 26),(R (R Z7744 u28 28) u44 44),Z298⟩,⟨(R Z1205 u20 20),Z5034,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),Z5835,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7075 u16 16),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4318 u96 96),(R Z7850 u44 44),(R Z490 u76 76)⟩,⟨Z1447,(R Z5336 u26 26),Z1447,Z1447⟩,⟨(R u107 Z2224 107),Z6770,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3376,(R Z7250 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),Z4548,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5431 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2451,(R Z6854 u116 116),Z2451,Z2451⟩,⟨Z3616,(R Z7427 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7622,(R u65 Z66 65)⟩,⟨Z1067,(R Z4866 u76 76),Z1067,Z1067⟩,⟨Z1900,Z5657,Z1900,Z1900⟩,⟨Z2834,Z6979,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z330 71),(R Z4190 u26 26),(R (R Z7768 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R Z5201 u26 26),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2064,Z6029,Z2064,Z2064⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7114 u44 44),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z599,Z4380,Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z5355 u26 26),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2271 107),(R Z6790 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3428,(R Z7296 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),Z4647,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5466,Z1744,Z1744⟩,⟨Z2507,(R Z6872 u116 116),Z2507,Z2507⟩,⟨Z3670,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z7660,Z141⟩,⟨(R u94 Z1110 94),(R Z4940 u26 26),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5686,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,Z7003,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z366 71),Z4248,(R Z7793 u44 44),(R u71 Z366 71)⟩,⟨Z1341,Z5256,Z1341,Z1341⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),Z7153,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z646,(R Z4439 u96 96),Z646,Z646⟩,⟨Z1563,(R Z5375 u26 26),Z1563,Z1563⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6814 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,(R Z7355 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4712,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1763,(R Z5511 u96 96),Z1763,Z1763⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6892,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3737,(R (R Z7477 u16 16) u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,Z7534,(R u65 Z20 65)⟩,⟨(R Z969 u115 115),(R (R Z4785 u26 26) u76 76),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1837,Z5584,Z1837,Z1837⟩,⟨(R u51 Z2672 51),(R Z6928 u44 44),(R u51 Z2672 51),(R u51 Z2672 51)⟩⟩,⟨⟨Z267,(R Z4006 u76 76),(R (R Z7728 u44 44) u116 116),Z267⟩,⟨(R u71 Z1167 71),(R Z4990 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),Z5750,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z7049 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R Z4300 u26 26),(R Z7830 u116 116),Z440⟩,⟨Z1386,(R Z5321 u26 26),Z1386,Z1386⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6749 u16 16),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3335,(R Z7193 u16 16),Z3335,Z3335⟩⟩,⟨⟨Z705,Z4490,Z705,Z705⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5407 u26 26),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),(R Z6839 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3575,Z7396,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R (R Z7595 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4813 u76 76) u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1869 u116 116),(R Z5616 u96 96),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2764,(R Z6949 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z317 7),Z4068,(R (R Z7750 u28 28) u44 44),(R u7 Z317 7)⟩,⟨(R u84 Z1215 84),Z5044,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2042,Z5850,Z2042,Z2042⟩,⟨Z3018,(R Z7079 u16 16),Z3018,Z3018⟩⟩,⟨⟨Z499,Z4330,Z499,Z499⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5340 u26 26) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2232 107),Z6774,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3384,(R (R Z7255 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),Z4578,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1713,(R Z5441 u96 96),Z1713,Z1713⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6858,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3620,(R Z7437 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R Z7630 u116 116),(R u65 Z70 65)⟩,⟨Z1074,(R Z4891 u76 76),Z1074,Z1074⟩,⟨Z1911,Z5662,Z1911,Z1911⟩,⟨Z2854,Z6983,Z2854,Z2854⟩⟩,⟨⟨Z334,Z4200,(R Z7774 u116 116),Z334⟩,⟨(R u121 Z1280 121),(R Z5207 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6281,Z2071,Z2071⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7128 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z620,Z4400,Z620,Z620⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5360 u26 26),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2279,Z6794,Z2279,Z2279⟩,⟨Z3437,(R Z7300 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z843 65),Z4663,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1751,Z5481,Z1751,Z1751⟩,⟨(R u121 Z2538 121),Z6877,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3677,(R (R Z7457 u16 16) u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3885,Z7668,(R Z166 u20 20)⟩,⟨(R Z1125 u118 118),(R Z4945 u26 26),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1951,Z5694,Z1951,Z1951⟩,⟨Z2897,Z7017,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z370 71),(R Z4259 u26 26),(R Z7801 u116 116),(R u71 Z370 71)⟩,⟨Z1359,Z5266,Z1359,Z1359⟩,⟨(R u121 Z2115 121),Z6718,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3255,Z7158,Z3255,Z3255⟩⟩,⟨⟨Z651,(R Z4448 u96 96),Z651,Z651⟩,⟨Z1591,(R Z5380 u26 26),Z1591,Z1591⟩,⟨Z2339,Z6818,Z2339,Z2339⟩,⟨Z3503,(R (R Z7360 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z897,Z4727,Z897,Z897⟩,⟨(R u51 Z1771 51),(R Z5519 u96 96),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6896,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3753,(R Z7482 u16 16),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7557 u44 44),(R u65 Z25 65)⟩,⟨(R u84 Z1001 84),(R (R Z4789 u26 26) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1848,(R Z5590 u96 96),Z1848,Z1848⟩,⟨Z2680,(R Z6934 u16 16),Z2680,Z2680⟩⟩,⟨⟨Z286,(R Z4026 u76 76),(R Z7735 u28 28),Z286⟩,⟨(R u71 Z1174 71),Z4999,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),Z5776,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z7064 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,(R Z4306 u26 26),(R Z7837 u44 44),Z473⟩,⟨Z1391,(R Z5326 u26 26),Z1391,Z1391⟩,⟨(R (R Z2188 u110 110) u122 122),Z6757,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3352,(R Z7199 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),Z4504,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5415 u26 26),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2437,(R Z6843 u28 28),Z2437,Z2437⟩,⟨Z3594,(R (R Z7409 u16 16) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R Z7601 u44 44),(R u1 Z41 1)⟩,⟨Z1044,(R (R Z4826 u76 76) u96 96),Z1044,Z1044⟩,⟨Z1876,(R Z5641 u96 96),Z1876,Z1876⟩,⟨(R (R Z2770 u118 118) u125 125),Z6962,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4092,(R (R Z7757 u28 28) u116 116),(R u71 Z321 71)⟩,⟨(R u84 Z1227 84),Z5053,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2052,Z5861,Z2052,Z2052⟩,⟨(R u57 (R u51 Z3029 51) 57),Z7084,(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4364,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u94 Z1474 94),(R (R Z5345 u26 26) u96 96),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u107 Z2236 107),(R Z6780 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3390,(R Z7274 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4586,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1726,Z5446,Z1726,Z1726⟩,⟨Z2487,Z6863,Z2487,Z2487⟩,⟨Z3645,(R Z7443 u16 16),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R Z7639 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z4902 u76 76),Z1079,Z1079⟩,⟨Z1921,Z5668,Z1921,Z1921⟩,⟨Z2865,(R Z6990 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z340 7),Z4211,Z7781,(R u7 Z340 7)⟩,⟨(R u94 Z1319 94),Z5223,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2075,(R (R Z6341 u16 16) u116 116),Z2075,Z2075⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z7135 u28 28) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z629,Z4414,Z629,Z629⟩,⟨Z1553,(R Z5365 u26 26),Z1553,Z1553⟩,⟨(R Z2294 u76 76),Z6806,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3446,(R Z7304 u16 16),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),Z4671,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,Z5496,Z1755,Z1755⟩,⟨(R u121 Z2551 121),Z6884,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3707,(R Z7463 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3923 u96 96),(R Z7676 u116 116),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),(R Z4950 u26 26),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5702,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7025 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4264 u26 26) u96 96),(R Z7810 u116 116),(R u1 Z392 1)⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6724,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7165 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4462 u96 96),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1597,(R Z5393 u26 26),Z1597,Z1597⟩,⟨(R (R Z2346 u110 110) u125 125),Z6823,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3521,(R Z7366 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u84 Z903 84),(R Z4736 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u107 Z1802 107),Z5526,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u51 Z2621 51),Z6900,(R u51 Z2621 51),(R u51 Z2621 51)⟩,⟨Z3758,(R (R Z7488 u16 16) u116 116),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7510 u116 116),(R u1 Z7 1)⟩,⟨Z910,(R Z4769 u76 76),Z910,Z910⟩,⟨Z1822,Z5540,Z1822,Z1822⟩,⟨(R u51 Z2633 51),(R Z6917 u16 16),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3986 u26 26) u76 76),(R Z7687 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z4965,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7031 u44 44),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4276 u26 26),Z7822,(R u65 Z422 65)⟩,⟨Z1375,(R Z5313 u26 26),Z1375,Z1375⟩,⟨(R (R Z2157 u44 44) u46 46),Z6735,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3322,(R Z7170 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u94 Z681 94),Z4472,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1603 u96 96),(R Z5399 u26 26),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2423 u43 43),Z6828,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3531,(R Z7388 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,Z7570,(R u65 Z30 65)⟩,⟨(R u84 Z1010 84),(R (R Z4796 u26 26) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1857,(R Z5597 u96 96),Z1857,Z1857⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6939 u16 16),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R Z4046 u76 76),(R Z7741 u28 28),Z295⟩,⟨Z1197,Z5019,Z1197,Z1197⟩,⟨(R u71 Z2018 71),Z5788,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R (R Z7072 u16 16) u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4312 u26 26),(R Z7846 u116 116),(R Z487 u76 76)⟩,⟨(R u84 Z1429 84),(R Z5332 u26 26),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2221 107),Z6766,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3372,Z7227,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),Z4524,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z5424,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,Z6850,Z2443,Z2443⟩,⟨Z3613,(R Z7423 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R Z7614 u44 44),(R u65 Z63 65)⟩,⟨Z1060,(R Z4856 u76 76),Z1060,Z1060⟩,⟨Z1897,Z5653,Z1897,Z1897⟩,⟨Z2828,Z6975,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z327 71),Z4114,(R (R (R Z7764 u28 28) u44 44) u116 116),(R u71 Z327 71)⟩,⟨(R u121 Z1268 121),(R Z5196 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2059,(R Z5969 u16 16),Z2059,Z2059⟩,⟨(R u121 Z3048 121),(R Z7103 u44 44),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4372 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1485,(R (R Z5351 u26 26) u96 96),Z1485,Z1485⟩,⟨(R u107 Z2241 107),(R Z6786 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3424,(R Z7289 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4640,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1740,Z5453,Z1740,Z1740⟩,⟨(R (R Z2504 u110 110) u128 128),Z6868,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3661,(R (R Z7448 u16 16) u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4937 u26 26),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,Z5681,Z1928,Z1928⟩,⟨Z2875,(R Z6996 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z363 71),Z4240,(R Z7789 u116 116),(R u71 Z363 71)⟩,⟨Z1328,Z5248,Z1328,Z1328⟩,⟨Z2080,(R Z6533 u28 28),Z2080,Z2080⟩,⟨Z3230,Z7146,Z3230,Z3230⟩⟩,⟨⟨Z638,(R Z4427 u96 96),Z638,Z638⟩,⟨Z1558,(R Z5371 u26 26),Z1558,Z1558⟩,⟨(R (R Z2316 u46 46) u61 61),Z6811,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3454,Z7348,Z3454,Z3454⟩⟩,⟨⟨Z864,Z4690,Z864,Z864⟩,⟨Z1760,Z5507,Z1760,Z1760⟩,⟨(R Z2585 u54 54),Z6889,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3715,(R (R Z7472 u16 16) u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R Z7520 u116 116),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z4782 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1830,Z5575,Z1830,Z1830⟩,⟨(R u51 Z2668 51),Z6925,(R u51 Z2668 51),(R u51 Z2668 51)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3998 u76 76) u96 96),Z7717,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4979 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z5740,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2936 57),Z7035,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4288 u26 26),Z7826,(R u65 Z430 65)⟩,⟨Z1381,(R Z5317 u26 26),Z1381,Z1381⟩,⟨Z2164,Z6743,Z2164,Z2164⟩,⟨Z3328,(R Z7189 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R u94 Z692 94),Z4476,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5404 u26 26),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6834,Z2429,Z2429⟩,⟨Z3547,(R Z7392 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R Z7588 u28 28),(R u65 Z34 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4800 u76 76) u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1866,(R Z5610 u96 96),Z1866,Z1866⟩,⟨Z2757,(R Z6943 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z306 7),(R Z4059 u26 26),(R (R Z7746 u28 28) u116 116),(R u7 Z306 7)⟩,⟨(R Z1207 u20 20),Z5036,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2023 71),Z5837,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7076 u16 16),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z491,(R Z4319 u96 96),(R (R Z7851 u44 44) u116 116),Z491⟩,⟨Z1459,(R Z5337 u26 26),Z1459,Z1459⟩,⟨(R u107 Z2225 107),Z6771,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3378,(R Z7251 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),Z4562,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5433 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z6855,Z2454,Z2454⟩,⟨Z3617,(R Z7428 u16 16),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R Z7625 u116 116),(R u65 Z67 65)⟩,⟨Z1070,(R Z4867 u76 76),Z1070,Z1070⟩,⟨Z1902,Z5659,Z1902,Z1902⟩,⟨(R u51 Z2836 51),(R Z6980 u116 116),(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4191 u26 26),Z7769,(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z5202 u26 26),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,(R Z6041 u16 16),Z2067,Z2067⟩,⟨Z3071,(R Z7118 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z609,Z4384,Z609,Z609⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5356 u26 26),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u107 Z2273 107),(R (R Z6791 u16 16) u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3430,(R (R Z7297 u16 16) u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z825 1),Z4650,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1746,Z5470,Z1746,Z1746⟩,⟨(R u57 (R u51 Z2509 51) 57),(R Z6874 u44 44),(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,⟨Z3671,(R Z7454 u16 16),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,Z7661,(R Z162 u20 20)⟩,⟨Z1114,(R Z4941 u26 26),Z1114,Z1114⟩,⟨(R (R Z1948 u46 46) u54 54),Z5687,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2884,Z7004,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z367 71),Z4251,(R Z7796 u116 116),(R u71 Z367 71)⟩,⟨Z1352,Z5258,Z1352,Z1352⟩,⟨(R u57 Z2089 57),Z6715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7154 u44 44),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z647,(R Z4442 u96 96),Z647,Z647⟩,⟨Z1566,(R Z5376 u26 26),Z1566,Z1566⟩,⟨Z2332,Z6815,Z2332,Z2332⟩,⟨Z3491,(R Z7356 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z4716,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1764,(R Z5513 u96 96),Z1764,Z1764⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6893,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3738,(R (R Z7479 u16 16) u44 44),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7535 u44 44),(R u65 Z21 65)⟩,⟨(R u84 Z997 84),(R (R (R Z4786 u26 26) u76 76) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1844 u44 44),Z5586,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u51 Z2674 51),Z6929,(R u51 Z2674 51),(R u51 Z2674 51)⟩⟩,⟨⟨Z268,(R Z4010 u76 76),(R Z7729 u44 44),Z268⟩,⟨(R u71 Z1169 71),Z4992,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),Z5752,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z7051 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z453,(R Z4303 u26 26),Z7831,Z453⟩,⟨Z1388,(R Z5323 u26 26),Z1388,Z1388⟩,⟨(R (R Z2185 u110 110) u122 122),Z6751,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3337,(R Z7195 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),Z4492,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5412 u26 26),Z1659,Z1659⟩,⟨(R u107 Z2433 107),(R Z6840 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3589,(R Z7403 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,Z7598,(R u1 Z38 1)⟩,⟨Z1023,(R Z4822 u76 76),Z1023,Z1023⟩,⟨(R Z1870 u116 116),(R Z5630 u96 96),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6950,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4070 u96 96),(R (R Z7752 u28 28) u116 116),(R u71 Z318 71)⟩,⟨(R u84 Z1220 84),Z5045,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2044,Z5852,Z2044,Z2044⟩,⟨(R u57 Z3019 57),(R (R Z7080 u16 16) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z514,Z4342,Z514,Z514⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5341 u26 26) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2233 107),(R Z6775 u44 44),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3385,Z7260,Z3385,Z3385⟩⟩,⟨⟨Z754,Z4580,Z754,Z754⟩,⟨Z1720,(R Z5442 u96 96),Z1720,Z1720⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6859 u44 44),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3641,(R Z7438 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,Z7631,(R u65 Z71 65)⟩,⟨Z1075,(R Z4892 u76 76),Z1075,Z1075⟩,⟨Z1914,Z5664,Z1914,Z1914⟩,⟨Z2855,Z6987,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z335 7),(R Z4204 u96 96),Z7775,(R u7 Z335 7)⟩,⟨Z1282,Z5211,Z1282,Z1282⟩,⟨Z2072,(R Z6313 u16 16),Z2072,Z2072⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7130 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z621,Z4408,Z621,Z621⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5361 u26 26),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2280,Z6795,Z2280,Z2280⟩,⟨Z3439,(R Z7301 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z845 65),Z4666,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1752,Z5482,Z1752,Z1752⟩,⟨(R u121 Z2541 121),(R (R Z6879 u44 44) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R Z7458 u16 16),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3886,(R Z7671 u116 116),(R u84 Z179 84)⟩,⟨Z1129,(R Z4946 u26 26),Z1129,Z1129⟩,⟨Z1954,Z5695,Z1954,Z1954⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7018 u44 44),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z386,(R Z4260 u26 26),Z7803,Z386⟩,⟨(R Z1362 u28 28),Z5271,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2117 121),Z6719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,(R Z7159 u44 44),Z3257,Z3257⟩⟩,⟨⟨Z652,(R Z4458 u96 96),Z652,Z652⟩,⟨Z1592,(R Z5381 u26 26),Z1592,Z1592⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6819 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3505,Z7363,Z3505,Z3505⟩⟩,⟨⟨Z899,Z4730,Z899,Z899⟩,⟨(R Z1787 u43 43),Z5521,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u51 Z2616 51),(R Z6897 u44 44),(R u51 Z2616 51),(R u51 Z2616 51)⟩,⟨Z3754,(R (R (R Z7484 u16 16) u44 44) u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R Z7561 u44 44),(R u65 Z26 65)⟩,⟨(R u84 Z1002 84),(R (R Z4791 u26 26) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1849,(R Z5592 u96 96),Z1849,Z1849⟩,⟨Z2683,(R Z6935 u16 16),Z2683,Z2683⟩⟩,⟨⟨Z288,(R Z4028 u76 76),(R Z7736 u28 28),Z288⟩,⟨(R u71 Z1175 71),Z5000,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),Z5777,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7066 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z476,(R Z4307 u26 26),(R (R Z7838 u44 44) u116 116),Z476⟩,⟨Z1392,(R (R Z5327 u26 26) u96 96),Z1392,Z1392⟩,⟨(R u107 Z2216 107),Z6759,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3353,(R (R Z7200 u16 16) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),Z4506,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5416 u26 26),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2438 107),(R (R Z6844 u28 28) u44 44),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3595,(R (R Z7413 u16 16) u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R Z7603 u116 116),(R u1 Z43 1)⟩,⟨Z1046,(R (R Z4835 u76 76) u96 96),Z1046,Z1046⟩,⟨Z1879,(R Z5642 u96 96),Z1879,Z1879⟩,⟨(R Z2771 u125 125),Z6964,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4096,(R (R Z7759 u28 28) u44 44),(R u71 Z322 71)⟩,⟨(R Z1232 u96 96),Z5054,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2053,Z5862,Z2053,Z2053⟩,⟨(R u57 Z3031 57),(R Z7085 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z531,Z4367,Z531,Z531⟩,⟨(R u94 Z1475 94),(R (R Z5346 u26 26) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u107 Z2237 107),(R Z6782 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3413,(R Z7276 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z806 u76 76),Z4628,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1729,Z5447,Z1729,Z1729⟩,⟨Z2489,Z6864,Z2489,Z2489⟩,⟨Z3647,(R (R Z7444 u16 16) u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R Z7641 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z4903 u76 76),Z1082,Z1082⟩,⟨Z1922,Z5669,Z1922,Z1922⟩,⟨Z2866,Z6991,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z341 7),Z4212,(R Z7783 u44 44),(R u7 Z341 7)⟩,⟨(R u94 Z1320 94),Z5233,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2076,Z6449,Z2076,Z2076⟩,⟨(R (R Z3120 u122 122) u128 128),Z7138,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z631,Z4416,Z631,Z631⟩,⟨Z1554,(R Z5366 u26 26),Z1554,Z1554⟩,⟨Z2295,Z6807,Z2295,Z2295⟩,⟨Z3447,(R (R Z7305 u16 16) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z853 65),Z4682,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z5497,Z1756,Z1756⟩,⟨(R Z2556 u115 115),Z6885,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3708,(R (R Z7464 u16 16) u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,Z3967,(R Z7680 u116 116),Z194⟩,⟨(R u7 Z1139 7),(R Z4951 u26 26),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1973 u118 118),Z5703,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2914,Z7026,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z398 1),(R Z4266 u26 26),(R (R Z7813 u44 44) u116 116),(R u1 Z398 1)⟩,⟨Z1369,Z5301,Z1369,Z1369⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6726,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7166,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4464 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1598,(R Z5394 u26 26),Z1598,Z1598⟩,⟨(R Z2347 u125 125),Z6824,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3522,Z7372,Z3522,Z3522⟩⟩,⟨⟨(R u84 Z904 84),(R Z4741 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1814 u115 115),Z5528,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u51 Z2623 51),Z6903,(R u51 Z2623 51),(R u51 Z2623 51)⟩,⟨Z3759,Z7492,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37849 ok37849)
