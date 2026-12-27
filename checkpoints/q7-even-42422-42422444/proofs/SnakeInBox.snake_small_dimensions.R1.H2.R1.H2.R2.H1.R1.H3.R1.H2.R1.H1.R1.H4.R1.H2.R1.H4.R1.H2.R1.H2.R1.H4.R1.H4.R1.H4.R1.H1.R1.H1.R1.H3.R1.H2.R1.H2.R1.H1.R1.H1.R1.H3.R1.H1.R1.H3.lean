import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s22241 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987273641803820) (lf 90117) (lf 90117)) (node (lf 12416508041) (lf 1130500274902138922) (lf 12416508041) (lf 12416508041)) (lf 7449731143) (lf 3162407)) (node (node (lf 1155211) (lf 1116992771199942710) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 7231979435594699227144) (lf 12819226791) (lf 12819226791)) (lf 14631485646) (lf 3490145)) (node (node (lf 7748434236364146507923) (lf 126457528238156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 882806693040783396) (lf 34638576115755) (lf 34638576115755)) (lf 1957999) (lf 119855827861562)) (node (node (lf 121506572181645) (lf 1130484879725854732) (lf 121506572181645) (lf 121506572181645)) (lf 125908377182403) (lf 2056381) (lf 14227767320))) (node (node (node (lf 1335431) (lf 116560312827956) (lf 1335431) (lf 1335431)) (node (lf 1044936279761125512) (lf 138001461477438) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 14027423888) (lf 3424565)) (node (node (lf 7527046280383705464964) (lf 14227767354) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 7010429357724455305228) (lf 3691421747) (lf 3691421747)) (lf 57731139018789) (lf 3424633)) (node (node (lf 117108525670533) (lf 14362165334) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956091) (lf 936849888971980842) (lf 69823350956091) (lf 69823350956091)) (lf 1666396739890462770) (lf 117654187327499)) (node (node (lf 11476967587) (lf 1130500273425743892) (lf 11476967587) (lf 11476967587)) (lf 57729259987013) (lf 3285391) (lf 9150395794262824747036))) (node (node (node (lf 2483200005) (lf 1035927976698921014) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 138004279394374) (lf 26941055131661) (lf 26941055131661)) (lf 186922681647124) (lf 3506497)) (node (node (lf 1695919) (lf 136347898544186) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 1044936278015803404) (lf 99517816152213) (lf 99517816152213)) (lf 128108608643239) (lf 100064618266648)) (node (node (lf 100065692762246) (lf 126459138850916) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691421881) (lf 130854232637510) (lf 106115691421881) (lf 106115691421881)) (lf 2007269) (lf 8456585227)) (node (node (lf 12148121765) (lf 1130534358420930582) (lf 12148121765) (lf 12148121765)) (lf 99740291233317385855918090) (lf 3244301) (lf 126454307012636))) (node (node (node (lf 581639) (lf 116560447045686) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 7674521149379438624776) (lf 3288719399) (lf 3288719399)) (lf 1794139) (lf 3211601)) (node (node (lf 1450129) (lf 1116998269160849472) (lf 1450129) (lf 1450129)) (node (lf 7010591510958326464662) (lf 738672806958759958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 136904835916005) (lf 11543085067)) (node (node (lf 119857237680266) (lf 1130488177992351752) (lf 119857237680266) (lf 119857237680266)) (lf 5033730115) (lf 16712130743) (lf 981884780365135896)) (node (node (lf 10847144912193109417990) (lf 138001058660388) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 114912724082829) (lf 3293463) (lf 8412580083304722071596)))) (node (node (node (node (lf 155659) (lf 8043600170231632674868) (lf 155659) (lf 155659)) (node (lf 11879620745) (lf 138000118366250) (lf 11879620745) (lf 11879620745)) (lf 1695947) (lf 3309863)) (node (node (lf 1155085) (lf 1116992771602710582) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 7674728314962298044424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 23623114832) (lf 3309929)) (node (node (lf 46732801122323) (lf 136353133035596) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414164371814563866) (lf 7674728330355460833316) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 69826438324303) (lf 7114014731)) (node (node (lf 4228112407) (lf 1130494775330652172) (lf 4228112407) (lf 4228112407)) (lf 125908377182341) (lf 1153058959936684220) (lf 126450683084824))) (node (node (node (lf 1597579) (lf 12080382004) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 138002669437008) (lf 32438747504683) (lf 32438747504683)) (lf 6107619411) (lf 3424567)) (node (node (lf 253963) (lf 14630469690) (lf 253963) (lf 253963)) (node (lf 3959840787) (lf 7674512144379207122956) (lf 3959840787) (lf 3959840787)) (lf 1099005867797004484) (lf 3539321)) (node (node (lf 954848892909928580) (lf 125358956118106) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705591) (lf 7674728336952530599984) (lf 69823216705591) (lf 69823216705591)) (lf 2056439) (lf 119853881704459)) (node (node (lf 12013887651) (lf 1130514567077117972) (lf 12013887651) (lf 12013887651)) (lf 57729259986953) (lf 3350935) (lf 10469457948))) (node (node (node (lf 11074084997) (lf 100064014319670) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 1130534361910591562) (lf 97318390292645) (lf 97318390292645)) (lf 14295802005) (lf 3162439)) (node (node (lf 3288473613) (lf 954868682575216704) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 7674584206371291693076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108016365787996386) (lf 119852807421963)) (node (node (lf 153933305790484) (lf 15301853284) (lf 153933305790484) (lf 153933305790484)) (node (lf 12953575609) (lf 1071984267011932264) (lf 12953575609) (lf 12953575609)) (lf 8523817079) (lf 16644137080)) (node (node (lf 15369412773) (lf 1130500273828397082) (lf 15369412773) (lf 15369412773)) (lf 8043708269824413548682) (lf 3244303) (lf 8486313016404165951532))) (node (node (node (lf 1122313) (lf 8486484158687564480566) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 828753600028393480) (lf 4228243499) (lf 4228243499)) (lf 14698504347) (lf 3424597)) (node (node (lf 1543675923) (lf 14630469704) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 101165136658454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136355080093924) (lf 1026919677798285323)) (node (node (lf 15944730714125) (lf 1130500272620437512) (lf 15944730714125) (lf 15944730714125)) (lf 15235326147) (lf 2039929) (lf 475160)) (node (node (lf 15503515811) (lf 1130517866685792292) (lf 15503515811) (lf 15503515811)) (lf 121510062301325) (lf 3162395) (lf 11543314476)))) (node (node (node (node (lf 548883) (lf 98963160514612) (lf 548883) (lf 548883)) (node (lf 15637717129) (lf 1130534359763107882) (lf 15637717129) (lf 15637717129)) (lf 44535523156041) (lf 3244331)) (node (node (lf 95118293082253) (lf 12885426234) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702701) (lf 8560226073697495678984) (lf 11879702701) (lf 11879702701)) (lf 15504023779) (lf 3244399)) (node (node (lf 46732801155093) (lf 125358553464916) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559213) (lf 936849888703545382) (lf 12953559213) (lf 12953559213)) (lf 16040902830) (lf 12885426187)) (node (node (lf 1573020) (lf 1130507969470382092) (lf 1573020) (lf 1573020)) (lf 1026937276495052932) (lf 17249018049) (lf 868376))) (node (node (node (lf 7158066364012550996100) (lf 12080463924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 1130514569895690302) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14295916691) (lf 3473723)) (node (node (lf 1187979) (lf 15301640250) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 6272586616372495335436) (lf 12282388643) (lf 12282388643)) (lf 1099005867796758692) (lf 3359103)) (node (node (lf 30238650343447) (lf 14630600794) (lf 30238650343447) (lf 30238650343447)) (node (lf 12886466742) (lf 104465953243198) (lf 12886466742) (lf 12886466742)) (lf 2056419) (lf 9060728928)) (node (node (lf 10773132750418740527108) (lf 1130496975025029142) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 57729796874249) (lf 3178761) (lf 8412670146501176623132))) (node (node (node (lf 13221601413) (lf 864791191127326774) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 5460866824533992112136) (lf 103915460010125) (lf 103915460010125)) (lf 1540295949585793046) (lf 3342663)) (node (node (lf 5436219409) (lf 1026926275271098432) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 101165002440724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1108016365787996326) (lf 126452897726488)) (node (node (lf 50031738724379) (lf 16643981418) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248559295) (lf 1044939574134489150) (lf 17248559295) (lf 17248559295)) (lf 8523800679) (lf 10469212184)) (node (node (lf 125905692565637) (lf 137999044624410) (lf 125905692565637) (lf 125905692565637)) (lf 981897982089117834) (lf 3178773) (lf 819749697295401004))) (node (node (node (lf 79791760533807327459983364) (lf 12214599734) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 828759097586614280) (lf 7449600047) (lf 7449600047)) (lf 14832853149) (lf 3424599)) (node (node (lf 10403094675) (lf 15435874376) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 7674728322658879438870) (lf 12953526455) (lf 12953526455)) (lf 61030076604459) (lf 100064618610742)) (node (node (lf 10537361557) (lf 1130511267736879112) (lf 10537361557) (lf 10537361557)) (lf 1613893) (lf 25233924200) (lf 116553870278680)) (node (node (lf 8486322024707295297670) (lf 138001058676774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 990904631520952460) (lf 3293467) (lf 9150503889449974857772)))) (node (node (node (node (lf 1204357) (lf 12080185396) (lf 1204357) (lf 1204357)) (node (lf 15637880969) (lf 1130514568956166192) (lf 15637880969) (lf 15637880969)) (lf 14027440332) (lf 3309873)) (node (node (lf 112711552835717) (lf 1035940071326974010) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 6124985642184786214924) (lf 11879686289) (lf 11879686289)) (lf 15504007331) (lf 3506547)) (node (node (lf 99516339626131) (lf 136353669906516) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 7674728331454972461094) (lf 12684992669) (lf 12684992669)) (lf 131407076245678) (lf 13690830859)) (node (node (lf 2617548835) (lf 1130534357749841932) (lf 2617548835) (lf 2617548835)) (lf 98531217785703672605851654) (lf 3195139) (lf 94568469331996))) (node (node (node (lf 2483101701) (lf 918834384642457654) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 138001863196740) (lf 94569476931722) (lf 94569476931722)) (lf 14698569923) (lf 3350935)) (node (node (lf 1433739) (lf 136347495776314) (lf 1433739) (lf 1433739)) (node (lf 169328347856932) (lf 828759097855049740) (lf 169328347856932) (lf 169328347856932)) (lf 57731273252903) (lf 3539327)) (node (node (lf 84023517438318590189256710) (lf 15301640288) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1581121) (lf 1044942878038360132) (lf 1581121) (lf 1581121)) (lf 1859763) (lf 868363)) (node (node (lf 12148056227) (lf 1103489670912180246) (lf 12148056227) (lf 12148056227)) (lf 58829979639883) (lf 3293449) (lf 981870487116922908))) (node (node (node (lf 1105927) (lf 8486421108292781178934) (lf 1105927) (lf 1105927)) (node (lf 846771849111306380) (lf 8559955857719852957704) (lf 846771849111306380) (lf 846771849111306380)) (lf 16644751572) (lf 3293515)) (node (node (lf 14026940557) (lf 1116998268758081600) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 936830091722801172) (lf 105015777091735) (lf 105015777091735)) (lf 57731273498697) (lf 981870486713761803)) (node (node (lf 85232590957989897477251082) (lf 1130480481410842632) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17248559281) (lf 1044949469739221062) (lf 17248559281) (lf 17248559281)) (lf 7986798647) (lf 1026919677798285336)) (node (node (lf 56628540203047) (lf 1130534358689366042) (lf 56628540203047) (lf 56628540203047)) (lf 44535388921869) (lf 3162391) (lf 1026915279751823404))) (node (node (node (lf 106507) (lf 1035927976967716918) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 101164197134344) (lf 16040468655) (lf 16040468655)) (lf 14631485646) (lf 3539291)) (node (node (lf 12013723795) (lf 116561923440716) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184565) (lf 8560226081394077073430) (lf 136902151184565) (lf 136902151184565)) (lf 876589) (lf 12214255627)) (node (node (lf 10537312397) (lf 1130517864806744072) (lf 10537312397) (lf 10537312397)) (lf 55531042086981) (lf 9445854497302812360888) (lf 1026932871938015256)) (node (node (lf 15637733541) (lf 1130514568285077542) (lf 15637733541) (lf 15637733541)) (lf 5436465223) (lf 3178789) (lf 1026915280154820652))))) (node (node (node (node (node (lf 155653) (lf 94566456573996) (lf 155653) (lf 155653)) (node (lf 15637880999) (lf 138001058709546) (lf 15637880999) (lf 15637880999)) (lf 14027448523) (lf 3211559)) (node (node (lf 1269899) (lf 100064014712886) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 855758700689211400) (lf 16040452263) (lf 16040452263)) (lf 23623114832) (lf 3514795)) (node (node (lf 1220629) (lf 1035940072937799756) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 101166076182564) (lf 34638576050203) (lf 34638576050203)) (lf 69826438324327) (lf 119852807700491)) (node (node (lf 8117414155484147122316) (lf 1130485979237498892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125908377247941) (lf 2105565) (lf 1117009263874179096))) (node (node (node (lf 1597575) (lf 9150539922645040398388) (lf 1597575) (lf 1597575)) (node (lf 1044936280432230536) (lf 16845832262) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 5839167571) (lf 3506485)) (node (node (lf 253969) (lf 116556688949306) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 7231790286609372577804) (lf 3959857203) (lf 3959857203)) (lf 128108474425541) (lf 3449251)) (node (node (lf 117110136348821) (lf 136353804124246) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738356211743) (lf 1044936280029069354) (lf 35738356211743) (lf 35738356211743)) (lf 2023669) (lf 14362001419)) (node (node (lf 12013838499) (lf 138001058529300) (lf 12013838499) (lf 12013838499)) (lf 40136939708425) (lf 3293443) (lf 8043600157037493141532))) (node (node (node (lf 4630814725) (lf 100062672142390) (lf 4630814725) (lf 4630814725)) (node (lf 3288703019) (lf 138004682096710) (lf 3288703019) (lf 3288703019)) (lf 186922681532436) (lf 3522881)) (node (node (lf 927837190414745734) (lf 12885491776) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 9002857885867424759972) (lf 7453340366678639755276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 131407277777063) (lf 3892510731)) (node (node (lf 117657878806662) (lf 15301689444) (lf 117657878806662) (lf 117657878806662)) (node (lf 106115691421873) (lf 936859785516154954) (lf 106115691421873) (lf 106115691421873)) (lf 2007253) (lf 9329164394)) (node (node (lf 11611185285) (lf 1130493676758532122) (lf 11611185285) (lf 11611185285)) (lf 99740291233317385788735498) (lf 3293453) (lf 10469851164))) (node (node (node (lf 1122439) (lf 954863185017077814) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 8559964864919107715080) (lf 4228259887) (lf 4228259887)) (lf 190221619183642) (lf 3342673)) (node (node (lf 1712273) (lf 13690830920) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925158) (lf 747680006213517334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15638257893) (lf 11543863340)) (node (node (lf 981870491076804746) (lf 1130493675550572552) (lf 981870491076804746) (lf 981870491076804746)) (lf 5033746499) (lf 16577781975) (lf 12214255640)) (node (node (lf 88859811120685952352403462) (lf 1130507971080994852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 112713566560397) (lf 3408153) (lf 864785693569187884)))) (node (node (node (node (lf 286731) (lf 819754095341912116) (lf 286731) (lf 286731)) (node (lf 15637815461) (lf 1130514568553513002) (lf 15637815461) (lf 15637815461)) (lf 16040714443) (lf 3326247)) (node (node (lf 80999653353768227677749252) (lf 954868679756480570) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369129474381430828) (lf 8560172030501967134728) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 6913040483) (lf 3391851)) (node (node (lf 29139004497941) (lf 13691240524) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414162721943142426) (lf 936838887815823396) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 69826438291535) (lf 9329000506)) (node (node (lf 12953297041) (lf 1130496974353940492) (lf 12953297041) (lf 12953297041)) (lf 1026937276964839618) (lf 210015244697710) (lf 786456))) (node (node (node (lf 1335443) (lf 8486529193584326639668) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 138004280049768) (lf 58827831877675) (lf 58827831877675)) (lf 14430150867) (lf 3359035)) (node (node (lf 385055) (lf 119855223881786) (lf 385055) (lf 385055)) (node (lf 12282405043) (lf 8559955859918876213260) (lf 12282405043) (lf 12282405043)) (lf 1099005867797004452) (lf 3187075)) (node (node (lf 954862087519248530) (lf 1035947768177016922) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 69823216705567) (lf 936845484885590064) (lf 69823216705567) (lf 69823216705567)) (lf 2023651) (lf 1106016)) (node (node (lf 15235113123) (lf 1130517865612050452) (lf 15235113123) (lf 15235113123)) (lf 57729796874309) (lf 3449251) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 7527136373262611120182) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 1130531063778312272) (lf 97318390292621) (lf 97318390292621)) (lf 9003002017000365523092) (lf 3211591)) (node (node (lf 5435957261) (lf 117660629778496) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424645268) (lf 7674593213570546450452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9076870068535266394278) (lf 9060483096)) (node (node (lf 153933305774088) (lf 15435907174) (lf 153933305774088) (lf 153933305774088)) (node (lf 141300197744825) (lf 882809985267433534) (lf 141300197744825) (lf 141300197744825)) (lf 8121147495) (lf 1032203)) (node (node (lf 15369281669) (lf 138001058578458) (lf 15369281669) (lf 15369281669)) (lf 927853687049044106) (lf 3260687) (lf 98967589650476))) (node (node (node (lf 40133852209157) (lf 119858981978166) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449468971) (lf 7231871349203642138632) (lf 7449468971) (lf 7449468971)) (lf 9224362949183415074970) (lf 3490133)) (node (node (lf 1812111379) (lf 1035953265466703944) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 936849887629803542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449960523) (lf 12080021515)) (node (node (lf 156132597514260) (lf 134702523547656) (lf 156132597514260) (lf 156132597514260)) (lf 14161633475) (lf 206716307161192) (lf 1035933474257109016)) (node (node (lf 12282355879) (lf 1130534359360454692) (lf 12282355879) (lf 12282355879)) (lf 121509793800333) (lf 3195163) (lf 8412634126500250615852)))) (node (node (node (node (lf 548899) (lf 8412580087702768582708) (lf 548899) (lf 548899)) (node (lf 12416589961) (lf 138001058758704) (lf 12416589961) (lf 12416589961)) (lf 53331750412361) (lf 3178801)) (node (node (lf 112711552868493) (lf 1116998268757737530) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 5534689831825006821388) (lf 106114751783085) (lf 106114751783085)) (lf 15369789635) (lf 3285391)) (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559197) (lf 1044936279760633894) (lf 12953559197) (lf 12953559197)) (lf 131407076245678) (lf 119852807815179)) (node (node (lf 12886179984) (lf 137998105100300) (lf 12886179984) (lf 12886179984)) (lf 1026937276964839556) (lf 17249009856) (lf 8456585240))) (node (node (node (lf 1089541) (lf 98964503085108) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 1130517868430622782) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14698602707) (lf 3506491)) (node (node (lf 1187975) (lf 126450951569466) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 7010456379322219577356) (lf 12282388627) (lf 12282388627)) (lf 1892455) (lf 3383707)) (node (node (lf 47830836387863) (lf 136354072559706) (lf 47830836387863) (lf 47830836387863)) (node (lf 12886466734) (lf 1044939579503476798) (lf 12886466734) (lf 12886466734)) (lf 2056403) (lf 1117018060974129252)) (node (node (lf 10773348923200854310916) (lf 1130500273559961622) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12101532530700077023300) (lf 3211529) (lf 954848890023739420))) (node (node (node (lf 11074183301) (lf 105565330604086) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580123812) (lf 630578719320277000) (lf 846773498580123812) (lf 846773498580123812)) (lf 14430134423) (lf 3457353)) (node (node (lf 9731940489) (lf 125357211287616) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 936849887495585812) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1108016365720846502) (lf 1105944)) (node (node (lf 50031738740763) (lf 1032298) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559217) (lf 936856480001867844) (lf 12953559217) (lf 12953559217)) (lf 8523800663) (lf 1116978477548142616)) (node (node (lf 125906229436549) (lf 1130514567479771162) (lf 125906229436549) (lf 125906229436549)) (lf 1679437) (lf 3195157) (lf 100067101294636))) (node (node (node (lf 9740205138888510980100) (lf 1026920777712959542) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 792708305905909768) (lf 11879702699) (lf 11879702699)) (lf 14832804045) (lf 3359067)) (node (node (lf 12013707411) (lf 868424) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 909809593067552790) (lf 136902151184567) (lf 136902151184567)) (lf 13355938164155175485482) (lf 1035927978913873974)) (node (node (lf 10537361549) (lf 134699301781512) (lf 10537361549) (lf 10537361549)) (lf 46734412161093) (lf 16712130793) (lf 125351037042712)) (node (node (lf 11879637157) (lf 1130507971215212582) (lf 11879637157) (lf 11879637157)) (lf 990906280989720716) (lf 3391773) (lf 116559775957036)))) (node (node (node (node (lf 1335429) (lf 112162266251316) (lf 1335429) (lf 1335429)) (node (lf 828759099600830600) (lf 1130517867491098672) (lf 828759099600830600) (lf 828759099600830600)) (lf 114912791199888) (lf 3326257)) (node (node (lf 112711552966797) (lf 112157300195386) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 6272559594774731063308) (lf 106114751766673) (lf 106114751766673)) (lf 1035953273856082082) (lf 3252619)) (node (node (lf 117108525670547) (lf 14228111444) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 909818389160575014) (lf 1564735) (lf 1564735)) (lf 974931) (lf 981901273039798283)) (node (node (lf 2885984291) (lf 1130488178797658132) (lf 2885984291) (lf 2885984291)) (lf 98531217821735768226848774) (lf 3219847) (lf 8412526031313100505116))) (node (node (node (lf 4630585349) (lf 954863182198292534) (lf 4630585349) (lf 4630585349)) (node (lf 95668988559498) (lf 1130534361507938372) (lf 95668988559498) (lf 95668988559498)) (lf 14698569875) (lf 3375425)) (node (node (lf 1695883) (lf 8456585274) (lf 1695883) (lf 1695883)) (node (lf 169328347856916) (lf 882806691430170636) (lf 169328347856916) (lf 169328347856916)) (lf 61029808136231) (lf 9059893259)) (node (node (lf 84023517546404981246148614) (lf 868448) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 175926223028272) (lf 1071964475802632260) (lf 175926223028272) (lf 175926223028272)) (lf 1728691) (lf 1138794)) (node (node (lf 15369281699) (lf 137998776188950) (lf 15369281699) (lf 15369281699)) (lf 58829979607107) (lf 3326217) (lf 8486484144393913319452))) (node (node (node (lf 73735) (lf 918834386655871030) (lf 73735) (lf 73735)) (node (lf 846773498580074636) (lf 828744803935240200) (lf 846773498580074636) (lf 846773498580074636)) (lf 1753300) (lf 3342667)) (node (node (lf 1187977) (lf 105561572851776) (lf 1187977) (lf 1187977)) (node (lf 101717107859607) (lf 1044916484390305812) (lf 101717107859607) (lf 101717107859607)) (lf 66527500755017) (lf 10469212167)) (node (node (lf 85232590957989897410068490) (lf 1130484879457419272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 9445602264933595545776) (lf 7986667575) (lf 98963160465432)) (node (node (lf 10846928735012479320070) (lf 1130494776941264932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5167947789) (lf 3211543) (lf 94565114003500))) (node (node (node (lf 221195) (lf 126456051843126) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 936849886690279432) (lf 11745452199) (lf 11745452199)) (lf 1786070) (lf 3318163)) (node (node (lf 14161207443) (lf 119860458373196) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 936849887898239002) (lf 16711622837) (lf 16711622837)) (lf 827469) (lf 4832313355)) (node (node (lf 14832345237) (lf 1130531058946473992) (lf 14832345237) (lf 14832345237)) (lf 97926681079912863791333380) (lf 2056411) (lf 13690830872)) (node (node (lf 12416589991) (lf 1130517866820010022) (lf 12416589991) (lf 12416589991)) (lf 7449747535) (lf 3195173) (lf 125355869110316))))) (node (node (node (node (node (lf 286725) (lf 136350985551916) (lf 286725) (lf 286725)) (node (lf 15637733513) (lf 1130507971483648042) (lf 15637733513) (lf 15637733513)) (lf 1712335) (lf 3227943)) (node (node (lf 1400971) (lf 136351656640566) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 7674701293364533772296) (lf 16040583343) (lf 16040583343)) (lf 2883681) (lf 3457383)) (node (node (lf 29138736029715) (lf 13691076684) (lf 29138736029715) (lf 29138736029715)) (node (lf 1414164371814629418) (lf 936849888569327652) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 61030076833871) (lf 119856096297018)) (node (node (lf 2080595991) (lf 1130488178260787212) (lf 2080595991) (lf 2080595991)) (lf 117111747289221) (lf 2105533) (lf 119853210615832))) (node (node (node (lf 1204363) (lf 117659824472116) (lf 1204363) (lf 1204363)) (node (lf 1044936280432214152) (lf 138002266783818) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 6107603027) (lf 3522869)) (node (node (lf 385041) (lf 1035947767908483130) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 666609715362562060) (lf 3959873587) (lf 3959873587)) (lf 125909316706469) (lf 3473785)) (node (node (lf 117110136283269) (lf 14362329174) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956087) (lf 936849889374634032) (lf 69823350956087) (lf 69823350956087)) (lf 2056437) (lf 119853210615819)) (node (node (lf 15235063971) (lf 1130507970007253012) (lf 15235063971) (lf 15235063971)) (lf 57729796874311) (lf 3318163) (lf 100066027552796))) (node (node (node (lf 9463472261) (lf 12214288438) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1130517869235929162) (lf 24741897609229) (lf 24741897609229)) (lf 14832804037) (lf 3547567)) (node (node (lf 1187857) (lf 112163071557696) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 7674728317161321299980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 131407143526567) (lf 105562176487448)) (node (node (lf 117659959222406) (lf 125352782151780) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953575613) (lf 1044946176573243466) (lf 12953575613) (lf 12953575613)) (lf 2007221) (lf 16644104312)) (node (node (lf 15369347237) (lf 1130494776270176282) (lf 15369347237) (lf 15369347237)) (lf 113813212455107) (lf 3162383) (lf 136349911810076))) (node (node (node (lf 1237127) (lf 117659958689846) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 693629114103578632) (lf 7449485359) (lf 7449485359)) (lf 190221619118106) (lf 3375445)) (node (node (lf 14027202705) (lf 14227767368) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 765694404723032086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16712016103) (lf 1116987274648551468)) (node (node (lf 119857170497674) (lf 1130494775062216712) (lf 119857170497674) (lf 119857170497674)) (lf 13624713411) (lf 16577781943) (lf 119852807700504)) (node (node (lf 11745419427) (lf 137999715713060) (lf 11745419427) (lf 11745419427)) (lf 121510062301381) (lf 3424537) (lf 105564659515436)))) (node (node (node (node (lf 548875) (lf 100067638165556) (lf 548875) (lf 548875)) (node (lf 12416491657) (lf 1130517867088445482) (lf 12416491657) (lf 12416491657)) (lf 1958095) (lf 3162411)) (node (node (lf 81000833945388945089052676) (lf 981890277923356730) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369121227842879504) (lf 936823494653034504) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 7181492323) (lf 3457387)) (node (node (lf 46731190542357) (lf 119860995244116) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834533905444192282) (lf 792724798580326438) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 13503516619794991923246) (lf 475147)) (node (node (lf 12886179984) (lf 1130500272888872972) (lf 12886179984) (lf 12886179984)) (lf 954875284410613892) (lf 1720444884563640382) (lf 15301640216))) (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 138004682702958) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14698586323) (lf 3391803)) (node (node (lf 647215) (lf 786490) (lf 647215) (lf 647215)) (node (lf 12148170915) (lf 8781316788803793485836) (lf 12148170915) (lf 12148170915)) (lf 9003056068993060733092) (lf 3219847)) (node (node (lf 954862087049461892) (lf 126458467762266) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 96111964126363120197550110) (lf 1044931877553094704) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2023635) (lf 136348502524000)) (node (node (lf 1351717) (lf 1130534358286712852) (lf 1351717) (lf 1351717)) (lf 44535120437257) (lf 3514795) (lf 10469572636))) (node (node (node (lf 10000375941) (lf 7822284278442500816950) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1130534362313244752) (lf 95119232770189) (lf 95119232770189)) (lf 1761367) (lf 3227975)) (node (node (lf 3288473609) (lf 119859653066816) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 7674638249566820237332) (lf 1499191) (lf 1499191)) (lf 1071984270166999206) (lf 6442647563)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 7674728344649111994430) (lf 12953575601) (lf 12953575601)) (lf 8121147479) (lf 1026906483658555416)) (node (node (lf 99517413499013) (lf 1130507970409906202) (lf 99517413499013) (lf 99517413499013)) (lf 981897982156300426) (lf 3293455) (lf 819749694074175532))) (node (node (node (lf 40133852274697) (lf 981884782781349942) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228243495) (lf 747672309632122888) (lf 4228243495) (lf 4228243495)) (lf 14832853205) (lf 3539285)) (node (node (lf 1812127763) (lf 15301640264) (lf 1812127763) (lf 1812127763)) (node (lf 106115288719541) (lf 1044936278686892054) (lf 106115288719541) (lf 106115288719541)) (lf 7449960491) (lf 1116991672695062580)) (node (node (lf 1279038238836817932) (lf 138001058430984) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 15235375299) (lf 206716307161192) (lf 12885426200)) (node (node (lf 15503581351) (lf 1130496976098770982) (lf 15503581351) (lf 15503581351)) (lf 990906280989769924) (lf 3244315) (lf 918828889097732140)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790091615698996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881009) (lf 1130507971886301232) (lf 15637881009) (lf 15637881009)) (lf 53331750395977) (lf 3211569)) (node (node (lf 95118293049477) (lf 7114129466) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460911) (lf 5682263784414951669772) (lf 12953460911) (lf 12953460911)) (lf 15369789603) (lf 3482023)) (node (node (lf 83417800140907063963435012) (lf 14227947604) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685058221) (lf 1071957877524906022) (lf 12685058221) (lf 12685058221)) (lf 16040706222) (lf 1105992)) (node (node (lf 1573008) (lf 1130514566540247052) (lf 1573008) (lf 1573008)) (lf 56630687899719) (lf 3162371) (lf 16643981336))) (node (node (node (lf 872488965) (lf 136351522422836) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 1130531062570352702) (lf 783720904639398026) (lf 783720904639398026)) (lf 14430134467) (lf 3522875)) (node (node (lf 1433745) (lf 15435874362) (lf 1433745) (lf 1433745)) (node (lf 819754100241744018) (lf 828752500785184780) (lf 819754100241744018) (lf 819754100241744018)) (lf 61029942616135) (lf 3441023)) (node (node (lf 47832447000599) (lf 14630764634) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565935550638) (lf 107764488126532) (lf 105565935550638) (lf 105565935550638)) (lf 2056371) (lf 1117018061242564708)) (node (node (lf 10773348927598900822020) (lf 138001058545686) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 50032947060803) (lf 3227913) (lf 116558702215196))) (node (node (node (lf 13221666949) (lf 9150449851752004452406) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 828743704423596040) (lf 792728653582860428) (lf 792728653582860428)) (lf 1761431) (lf 3162443)) (node (node (lf 1187981) (lf 126456722931776) (lf 1187981) (lf 1187981)) (node (lf 101717107957927) (lf 1044936278552674324) (lf 101717107957927) (lf 101717107957927)) (lf 1908841) (lf 196619)) (node (node (lf 85231410240267290920763402) (lf 136347898544234) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526449) (lf 1044942872669372484) (lf 12953526449) (lf 12953526449)) (lf 8523800631) (lf 1035922479140667416)) (node (node (lf 8412526040113556504708) (lf 1130517866014703642) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 44535388921925) (lf 3277077) (lf 819749698637578284))) (node (node (node (lf 9740205143287027277830) (lf 125356540198966) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879702695) (lf 855785093397463048) (lf 11879702695) (lf 11879702695)) (lf 14832803997) (lf 3440987)) (node (node (lf 14161191059) (lf 16643981384) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 936831191234428950) (lf 16711622839) (lf 16711622839)) (lf 876645) (lf 100062672109579)) (node (node (lf 12684861595) (lf 137997836664840) (lf 12684861595) (lf 12684861595)) (lf 55530505183301) (lf 17249018089) (lf 589848)) (node (node (lf 12416508069) (lf 1130511269750145062) (lf 12416508069) (lf 12416508069)) (lf 1695823) (lf 3440925) (lf 119858310889516)))) (node (node (node (node (lf 1597573) (lf 8412670159695316156468) (lf 1597573) (lf 1597573)) (node (lf 1044936280432230564) (lf 1130531061630828592) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 114912791199888) (lf 3375413)) (node (node (lf 6346382602072256233604) (lf 13690830906) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 6493920523659648335884) (lf 12953460881) (lf 12953460881)) (lf 1876069) (lf 3375481)) (node (node (lf 117110136283283) (lf 119861129461846) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356244535) (lf 936839987327451174) (lf 35738356244535) (lf 35738356244535)) (lf 974899) (lf 14227767307)) (node (node (lf 2886000675) (lf 1130494775867523092) (lf 2886000675) (lf 2886000675)) (lf 98531217821735768159698950) (lf 3227907) (lf 810733701947621404))) (node (node (node (lf 1409392645) (lf 981884780365168694) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 138002265882694) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 3408193)) (node (node (lf 1433735) (lf 16643981370) (lf 1433735) (lf 1433735)) (node (lf 169328347742228) (lf 101164465569804) (lf 169328347742228) (lf 169328347742228)) (lf 108203214782563847118798918) (lf 85770966892568)) (node (node (lf 84023517546408279781031942) (lf 16643981408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 21475369022) (lf 114361557975110) (lf 21475369022) (lf 21475369022)) (lf 9224480056518695862450) (lf 136348770959466)) (node (node (lf 125905692565667) (lf 1130514567211335702) (lf 125905692565667) (lf 125905692565667)) (lf 99739700883462732043010058) (lf 3178765) (lf 119857237147676))) (node (node (node (lf 188423) (lf 112162400469046) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 7231799291609604079624) (lf 1433647) (lf 1433647)) (lf 2031830) (lf 3457357)) (node (node (lf 11879456905) (lf 136352327729216) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 8560226080294565445652) (lf 135802102669479) (lf 135802102669479)) (lf 66527500738633) (lf 10469212171)) (node (node (lf 120407060603027) (lf 1103464381204840456) (lf 120407060603027) (lf 120407060603027)) (lf 1597507) (lf 16712130791) (lf 12080021528)) (node (node (lf 10847144907794593103878) (lf 1130496975964553252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12248998395249496195084) (lf 3227927) (lf 11543199788))) (node (node (node (lf 352267) (lf 1035927978309894198) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 1044936277747367944) (lf 12819226795) (lf 12819226795)) (lf 1786062) (lf 3408225)) (node (node (lf 12013756563) (lf 1026932872340865100) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 1044936278955327514) (lf 16711688377) (lf 16711688377)) (lf 827437) (lf 116553870163979)) (node (node (lf 12684861581) (lf 1130534357481406472) (lf 12684861581) (lf 12684861581)) (lf 117111747289283) (lf 2105595) (lf 1026937269984591896)) (node (node (lf 11879637129) (lf 1130531060959739942) (lf 11879637129) (lf 11879637129)) (lf 5302214727) (lf 3227941) (lf 126455380754476))))) (node (node (node (node (node (lf 548869) (lf 11543756844) (lf 548869) (lf 548869)) (node (lf 12416589989) (lf 1130511270018580522) (lf 12416589989) (lf 12416589989)) (lf 16040730831) (lf 3260711)) (node (node (lf 1663115) (lf 12214845494) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 882780298453483528) (lf 1450033) (lf 1450033)) (lf 23623114832) (lf 3228009)) (node (node (lf 29139004465171) (lf 1117004865827848268) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414164371814629402) (lf 855774093852000292) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 61030076833839) (lf 9060565050)) (node (node (lf 4228112411) (lf 1130493675819008012) (lf 4228112411) (lf 4228112411)) (lf 125907840311429) (lf 1810621) (lf 14630469656))) (node (node (node (lf 1335435) (lf 119858847760436) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 134704134553680) (lf 1400875) (lf 1400875)) (lf 5704933443) (lf 3359031)) (node (node (lf 647185) (lf 119853881704506) (lf 647185) (lf 647185)) (node (lf 3959840803) (lf 7453151215494289850380) (lf 3959840803) (lf 3959840803)) (lf 128108474179749) (lf 3506553)) (node (node (lf 810733704834072708) (lf 14630518874) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638576148511) (lf 855780690921766960) (lf 34638576148511) (lf 34638576148511)) (lf 2007219) (lf 1026940568519524363)) (node (node (lf 11476983971) (lf 1103489670777962516) (lf 11476983971) (lf 11476983971)) (lf 44535120453641) (lf 3326211) (lf 981870486714007580))) (node (node (node (lf 10000343173) (lf 1116992771199549494) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1130531063375659082) (lf 26941055082509) (lf 26941055082509)) (lf 14832803989) (lf 3195205)) (node (node (lf 1140957193) (lf 116561118134336) (lf 1140957193) (lf 1140957193)) (node (lf 9002839869819446395028) (lf 936825693676290060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135805726941351) (lf 112159246352408)) (node (node (lf 13745439023113) (lf 136354743648356) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389105) (lf 1044949475108126800) (lf 106115691389105) (lf 106115691389105)) (lf 2023543) (lf 16643981323)) (node (node (lf 12148056197) (lf 1130496975293464602) (lf 12148056197) (lf 12148056197)) (lf 120410282221763) (lf 3211535) (lf 10470015004))) (node (node (node (lf 1368199) (lf 981884780768084022) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 828752500516749320) (lf 3154468903) (lf 3154468903)) (lf 1558295504352788506) (lf 3391829)) (node (node (lf 1204243) (lf 14362001480) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 792716002487304214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16712016101) (lf 981883680853491723)) (node (node (lf 1286173) (lf 1130496974085505032) (lf 1286173) (lf 1286173)) (lf 14161584323) (lf 16577650871) (lf 7114014744)) (node (node (lf 12282290339) (lf 1130514568150859812) (lf 12282290339) (lf 12282290339)) (lf 114912724033677) (lf 3490073) (lf 864785694911365164)))) (node (node (node (node (lf 286739) (lf 981883680853540916) (lf 286739) (lf 286739)) (node (lf 15637880997) (lf 1130531061228175402) (lf 15637880997) (lf 15637880997)) (lf 1712209) (lf 3195179)) (node (node (lf 81000834017446539126980612) (lf 105560230330426) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369129474381430800) (lf 1044909887320539144) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 6913024067) (lf 3162479)) (node (node (lf 29138736029701) (lf 14227865684) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953559221) (lf 101166210400294) (lf 12953559221) (lf 12953559221)) (lf 16040902862) (lf 105562445267008)) (node (node (lf 1278096) (lf 138001058463756) (lf 1278096) (lf 1278096)) (lf 1026932878448541828) (lf 210015244697662) (lf 15435874328))) (node (node (node (lf 1597603) (lf 126455917625396) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 138001460543550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295916739) (lf 3440955)) (node (node (lf 81605370723245044590002182) (lf 125351439925306) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 675616914617319436) (lf 12148170899) (lf 12148170899)) (lf 1099004218327990436) (lf 3416479)) (node (node (lf 954862087519248516) (lf 1035947769519194202) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565935550638) (lf 882809992917844030) (lf 105565935550638) (lf 105565935550638)) (lf 2023603) (lf 136347495694347)) (node (node (lf 55528894341157) (lf 1130488178931875862) (lf 55528894341157) (lf 55528894341157)) (lf 57729259970569) (lf 3383707) (lf 112160655638556))) (node (node (node (lf 11074117765) (lf 8043645207327418089526) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1130534363923857512) (lf 97318390243469) (lf 97318390243469)) (lf 1540295949585891398) (lf 3293511)) (node (node (lf 5435957257) (lf 981890280339488832) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 882806691967041556) (lf 34638307581975) (lf 34638307581975)) (lf 1108013067185963174) (lf 125353386082328)) (node (node (lf 50029725442067) (lf 15436071014) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197744817) (lf 936853181466984510) (lf 141300197744817) (lf 141300197744817)) (lf 8121147447) (lf 85769020735512)) (node (node (lf 125906229502117) (lf 1130511268944838682) (lf 125906229502117) (lf 125906229502117)) (lf 981896882577490058) (lf 3326223) (lf 7084369473998944649260))) (node (node (node (lf 9739988966106397196292) (lf 1035927976699232310) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468967) (lf 828755799051681800) (lf 7449468967) (lf 7449468967)) (lf 14832853197) (lf 3359063)) (node (node (lf 10134659219) (lf 1117018059967332424) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 855766397270605846) (lf 12416639157) (lf 12416639157)) (lf 7181262891) (lf 98964502642699)) (node (node (lf 156132597465100) (lf 1130507969201946632) (lf 156132597465100) (lf 156132597465100)) (lf 1017928978064244931) (lf 25233924214) (lf 112155286896664)) (node (node (lf 15503646887) (lf 1130500274633703462) (lf 15503646887) (lf 15503646887)) (lf 990906280989769868) (lf 3277083) (lf 112161729380396)))) (node (node (node (node (lf 1106053) (lf 105565196386356) (lf 1106053) (lf 1106053)) (node (lf 15637815433) (lf 138000521019440) (lf 15637815433) (lf 15637815433)) (lf 12396576851988690042896) (lf 3244337)) (node (node (lf 112710479093893) (lf 589882) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 6051198665889813790732) (lf 12953460909) (lf 12953460909)) (lf 15504007363) (lf 3359091)) (node (node (lf 83418980732527781374738436) (lf 116556689129556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685058205) (lf 855775193363628070) (lf 12685058205) (lf 12685058205)) (lf 131407076245678) (lf 981896874993221643)) (node (node (lf 1335331) (lf 1130517865075179532) (lf 1335331) (lf 1335331)) (lf 98530627489893313900199942) (lf 3187075) (lf 1032216))) (node (node (node (lf 1409359877) (lf 12080627764) (lf 1409359877) (lf 1409359877)) (node (lf 95669055742090) (lf 1130534361105285182) (lf 95669055742090) (lf 95669055742090)) (lf 14430134419) (lf 3309887)) (node (node (lf 1695889) (lf 868410) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 747674508655378444) (lf 1482805) (lf 1482805)) (lf 61029942616103) (lf 3506559)) (node (node (lf 84022336846697872777953286) (lf 1035953265466703968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819284142) (lf 936856486981271620) (lf 12819284142) (lf 12819284142)) (lf 1859795) (lf 15435874315)) (node (node (lf 11611185315) (lf 1130507970141470742) (lf 11611185315) (lf 11611185315)) (lf 58829979623499) (lf 3260681) (lf 9150539909450900865052))) (node (node (node (lf 13221798021) (lf 12214403126) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580123788) (lf 7674512142180183867400) (lf 846773498580123788) (lf 846773498580123788)) (lf 16711868629) (lf 3195211)) (node (node (lf 11879456909) (lf 12885770304) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 7674728321559367811092) (lf 105015777091751) (lf 105015777091751)) (lf 66527500755045) (lf 136348502523928)) (node (node (lf 85232590831888008332066826) (lf 16644030584) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17248559289) (lf 8560226106682844512324) (lf 17248559289) (lf 17248559289)) (lf 7986798679) (lf 11543085080)) (node (node (lf 1368103) (lf 1130531060154433562) (lf 1368103) (lf 1368103)) (lf 5436448843) (lf 3293461) (lf 864785690750566444))) (node (node (node (lf 79174032212100) (lf 1026920779055136822) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243183) (lf 882806691161735176) (lf 12819243183) (lf 12819243183)) (lf 14832738461) (lf 3473755)) (node (node (lf 10403111059) (lf 1032264) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 1044917583901933590) (lf 12953526453) (lf 12953526453)) (lf 876621) (lf 12214919222)) (node (node (lf 86322065875085) (lf 1130514566271811592) (lf 86322065875085) (lf 86322065875085)) (lf 55531042054213) (lf 16712016057) (lf 954875276826345496)) (node (node (lf 11208532105) (lf 137999849930790) (lf 11208532105) (lf 11208532105)) (lf 5436465227) (lf 3490077) (lf 981879285223211052)))) (node (node (node (node (lf 1204359) (lf 954862084163272756) (lf 1204359) (lf 1204359)) (node (lf 1044931881714614408) (lf 1130534360165761072) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14027440272) (lf 3391797)) (node (node (lf 7526974222789667537028) (lf 112158642372666) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 828743704692031500) (lf 864788446912544912) (lf 864788446912544912)) (lf 7047258149) (lf 3408249)) (node (node (lf 99516339626117) (lf 126458199326806) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738356244511) (lf 1044926379994955814) (lf 35738356244511) (lf 35738356244511)) (lf 679987) (lf 981902372551442443)) (node (node (lf 11208532131) (lf 1130496974890811412) (lf 11208532131) (lf 11208532131)) (lf 44535120453701) (lf 3252619) (lf 98966515908636))) (node (node (node (lf 2483134469) (lf 1026920777309962294) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 138002668585030) (lf 26941055131685) (lf 26941055131685)) (lf 186922681647172) (lf 3440961)) (node (node (lf 1695879) (lf 1032250) (lf 1695879) (lf 1695879)) (node (lf 101716973740181) (lf 936849886958714892) (lf 101716973740181) (lf 101716973740181)) (lf 108203214782563847118798886) (lf 98965106622488)) (node (node (lf 118209782145171) (lf 1032288) (lf 118209782145171) (lf 118209782145171)) (node (lf 21475369008) (lf 127555697705030) (lf 21475369008) (lf 21475369008)) (lf 2040053) (lf 9060728938)) (node (node (lf 125906229436579) (lf 1130517865746268182) (lf 125906229436579) (lf 125906229436579)) (lf 99740291179273090748661770) (lf 3195149) (lf 125354795368476))) (node (node (node (lf 319495) (lf 918834387998048310) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 675614715594063880) (lf 3288719403) (lf 3288719403)) (lf 2031828) (lf 3178833)) (node (node (lf 14026940553) (lf 12885934144) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 693636810684973078) (lf 105015642742935) (lf 105015642742935)) (lf 1621353597059760200) (lf 94567328989228)) (node (node (lf 85772310036618) (lf 1130485978969063432) (lf 85772310036618) (lf 85772310036618)) (lf 4765294659) (lf 16712130775) (lf 1116991671687872536)) (node (node (lf 10847144912192639614982) (lf 1130500274499485732) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 114912724082885) (lf 3277079) (lf 94566456180780))) (node (node (node (lf 614411) (lf 12214681654) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 1071957875511640072) (lf 16040452267) (lf 16040452267)) (lf 1753294) (lf 3440993)) (node (node (lf 14161240211) (lf 125358016593996) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780468) (lf 747687702794911780) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 630829) (lf 117653516009483)) (node (node (lf 14832345229) (lf 1103463281961631756) (lf 14832345229) (lf 14832345229)) (lf 125907840311491) (lf 2056413) (lf 116555346771992)) (node (node (lf 15637815463) (lf 1130534359494672422) (lf 15637815463) (lf 15637815463)) (lf 7449731147) (lf 3309861) (lf 11543593004))))))
set_option maxRecDepth 524288 in
private def p22241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x313c62acbe11435314e2008a1698a3038c0ca4c4f93de309c5ed8a01033a09bc02f82cd03b6313c4c64bf581062fd2627c07907f6180c2cd8657189a102450c8a1709e20f641b183be989b15ec23e4c4b8666310e05a8194815702a414080ab184e310c199833705e207bc509898f048231163fe8c450ffd31263c787970a061e42623c3f508f931162818806988702ac6138bdb0502280c16b8336988301bc0018136987f03441fd8bee987b022c14485bf18771ab430a4c2d908a1f4c115887e815730b40fa80aa97232e4405748d591be235c28188d4986b1774619c69b0b912e462e582df972604da055c28101aa30b40408c0f00ce02a4199833701860ce416f8c31172208f40554b7f8b4a1862055c3f50af62dfc05180ab186630d414486130b2e1a3c2048c3b030a26f427888b702a624c261dc9d313a213c428681f9096a275a5bfcb7f142530e6003839896ff30dc1fa8c39019a15ec0fb81f903de25d4617897b16fe12d44964c3984ca2fbc02e8061137530de03d807d138d30be06880cd12f12e460cf804f0102160429a85330a6214940508be7058a04040ea8b9103f20dfc2544c2d8502020460780670152160429a853304a630b4199833706720b5c16f80d5018630c45f38101185e280c4da8a13139609ac0c2807b07ea0204299853100ba2fbc06880cd145225b4022840301422e441f3836e986b27240c289b29867271c0c289b0985f284c61789e097cf02040bc8be6985f08fc50145d98d5617625f5c06f015e2fac2d845ef8d2617ba616c28103ce0cda607c1a70475093e1a382d7066102a60548c1d143d02a612780a90b020a1c129827d017228b2600c26100be02bc5f785c90672167c1988605059a076a5f9cc0f0c010a6e0c28136849f30bc1668bf30152093c50f8c2d12fa033402d824d1422097c14d8c0106660634140817913fe26b45fd80370c02165c2d8806f145a051c16c89c0986305cc60c4c2f98020cc2616c20d145930ae355860098531ab42f54bf38152309c13b833301522fcc613c5811847095c12d808504fa308a14dc0a90b0202c405a83330536035412b8c2584b6308e0d0823a98431aac3244c1f8bd61ab42e34c1d84ee306e1a68332815302a45164c198af6020c0b04be58a6a14a4032806705ce2f9260ac0bd017102a605480b986920cca054cbff016a02e45ed8a11015209dc50f823f13d609044cc804f013a0a044ff82cd05b227040b981791829305e2ef86930c0d30564ec80ed030a017c4d6820d12fa051c01b80cd182704dc0378c118bb2303e35585b0981b1ab42e94c01869228b2054cbdb015228425f9c34714592f862bd8b7497b7021460040a997b60ce45f080a90af601f4606825d050209dc4ff8a1f00be2fca606c339066e0b3416f89ff00be067413381db0c02165c309834d143e0a240628065143e0324066899912fa30260228076980f0f841e64bdb97b62f86054857b1382302419980c104fa1204508844d180e039c0768be09813270402e80a90af60ce4604825d04ee09f450f8a1100fa2fca605c0871719302619b82f11459301e02e833106660b3412e8281027a27fc2f0819d03b630162d286088d171abc3454c038c1202bc2d285cc97b72f6c1984bf58af62fd2600c27d046d02a605489d9030a270451682d917ff0d2419840a98152028c2bd808302c205c40b38173135a266401e808b0b7e166c30a80ab01462fe41998339069a0a2450f4bfd81062fd25fdc19d03b52fe62bd8bf7818211f25fac0f702c92fce5f48bf196ea29325f7c28917db02bc3098beb8d5617125f4c0d10512184c2cb85c5015e0fe45214be7809a02725f2c0bd066d2f8e224812c97c32f744ec4bdf83922e725eec57b010605925b4c54916d12f6e16c8a2c97732ee43154bd98cd615bc2d6c5ad0d4d2f5e2ab8bbc97ab15245e685578aae1ac25e9c54b09b615aa5e8c15102d52f3e33582a30b5a188c15d4bcd8a92163a5d9cbb30c552f2e34f861f8d5e187a2d7c5451795155e2d7869d0add108e2118440889f155c1ca844e97970aac1624bc9818211fa5e3c51f05752f162a4856e97872e3c0184bc18b5e18ea5dfc6690881190634085ad0c820cf25dec5550b1d189e31d86218d66189a2d5c621067a16ac31f4bbb8d622ee6359861c976f0a8415d42d3826a0b4a334c6a30cd1179e2d685e6976b1994339c6b30ce52ece359869c976316ac31482d28cdf1acc33745f58bea2ebe3518620975b00ac016849a975709ec11a4ba988e60e0c1f644838906108635086a30cfd106620c80b708412e9e2a084a8974b108c21f4ba3803200b41c64ba184fa08d25cfc2c101e6049a5cec54505ee0c3c1614b9b851a2e663008b978d56184a5cac0b7031d2e4e34985de972302ec05f8030971f068c0d2853c971b10241e84b8b8aee117a5c4c40d01852e1e2028478970b036c0c74b8381b62e06031807696ff11845ba4b7d81de04a20c9c0b303252dee202841e96f3038414f4b778a8a07242584b71810e0d945b84b75880a11f25b9c06301be01da5b8c3df08060f225b7c1d3037e00c25b6c477063216225b5c4770b112da62b6858d16cf1a745b2c6b30d612d8e2a7856e886310bc218803096c315bc28e82b896bf2d7c27c81c910612d7e0e281c90f952d76152831d06092d6e0d3827b03e1) (ReplayFast.packedGroup 6 0x1442303c40d0a29142e0f7851085bf0b7c02f85cb0c0e02bc28581e293bb1aac306459f93ba167c4c54c89833a12ec0f14c5980be2fec62c81e0990f1a6c3024c859362267c4b38c83828e04da640c0cd019225624eec247048227722dac69b0b690b6602f82d898ef13c44fc4c6180ba02bc61a813c98bf02bc2e285978b2e184c1474c2781a202ba520c4b709762902600c27d06652fe62bd8087079a264c1f08a3e93fb0ce41474655979615b22d0c60f18760a32048c0ab01222fe4145459f847e261a2cdc04717050b6601b806e851714d429480b905ce0cda048c0ab05b20242121c9f9097628f2048c09117ea02a42d08265015630dc62f82430b360a2c4fc8c5d13ee100432a859f0a0627f25f6c6ad0b7d27f62bd8935117e08ac0a987f797da0a322cfc0ab0b42195405489f7096a167c4fe465581a203244fd85df1311167e05480ab0af627dc2008c5d0b4209942cf828d0c26165c63b89308b3f08fc4ed820f13e10a2e05480ab17ea0244121859b18be30dc1454505841e2892145c0a90976067402f85a104ca28f42cf828b015212ec2d0857b0a0a140c60085df184e264c3fb87df01921952600c5a10af628fc49a88bf01a219560a98c008b3f02a425d84b714821684132823f048227944c982110bbe28fc61783fb0b3e140c11588be8b3f067402f857b126222dc63081530b2e02bc30985c9051e167c19c860506620b345fd424397ea024405580a90486166e4e284bb13a1090e0548c5f09e20ffc5fa8c370122168413280ab0b3631744fb84b506c627f41218c7b051a184c2cb865518ee0f0a63dc57b01a22dd44fd4c778b8a183411782310336054c4ed80af042203344b2459b8152317c5fa8c370b42090c2cd4c618b8a183405781530465166e0ce805f09e20994145c22f0c1a183c2cb859b0c26180c5fd82cd06620ce41454c5f812202a405589ed18b312ec5044c5781b2013c04e42d9810a09f411b82d9184e01940228c7a988b01f402f819d134208bc3018c338d5a183a5cdcc330c09142602f89a08123168462b824318c2315c03e80ab18ba14a429884d317ea02a42d08265012227140ce89a10c02180c2cb859b0c26183c11784f113a6177c4ea80d118bd024662b8c4518c201f40558c5d0a5214c426980a90b422e6c6378c8101022fd4132857b18ee252c49688b5129e024463a809b0a1230bc1e680c118b1320603e857b148a30e44fc80d1033a30044968c7f82a622d25cdcc5718c202ac62e85290a62134c5fa80a90b42099406c85df18de31dc63a8b9a98df13c44a54b9b93f225dc4d080cd1735311605585290a62134c62280a898c316846308bf5018a0334064895918ea2e12630c57b18c202dc23e4c61984e315c05585290a62134c5fa85a101522f846308c450482264c4c28997074e31dc63a895898af02ac62e80a90b4209942bd8c5705b227b4504896708020334637898b0c920e9c5ba8a0c98e3171435585bc98df31bc62b80ab05b2259c504808118e20e9c1d18a0d140e03641f38051014131be62b80ab05b2259c5048c27010231c41d383a3141a281c06c83e718de31f6060841a85b3021413e823705b2309a62bc06518ae021413e82370476309c00d8c7b81a601da62bc0ab0a5214c42698bf5138e315c06f8c7518ed31e60408045013931de2bd892d116a05443e04c7580ca31ce03b85810afe0114023818298af02a4504840117ea30dc0558c5d0a5214c426980650b4209942bd8a0d01a224b445a88f118b20e7c05a8c57140d192601a85a500e607742d880130b2e19241cc45df8806177a61cc3ff080228f22d4c651015e16a42e745a58c0218242cb85a50b62193c61c4c7181560b640408c5d0a5214c42698bf50152168413289ed1412259c20080cd18d2036463780c10bbe282c1b183990c92193c2cb85a50b621824039800503b931be0328c6d880a030a635c5c9015d0b66040827d046e0cdc12682d9043531a661782650af630dc4e38a0912ce100449688b502a6319e05785c50b92165c2cf85b10c9a30e661c807298cb1a6c3264c5997ea0ccc19b8339059a0a3c30985970b8a180405781e118b1318e126823698c33174294853109a6314a62fc94b116a08ac1464c5d80be01844fb4c5380fa09942bd8c5307f6252c49688b504560a3430985970b8a180405789a118b3054c4e24c538af627ec51f89a1080218242d2864f07320e6c1b1844d148a10242404c4f83ba30260cb823a934306740ee45a1989e317406285a100ca30244d04c0780ca01da4d0c57b12d2033c5ba8a1a8bbf02042bd8c068b43317406280a3189e02a405589ef04de017c4d98c5f140206746298969186231644e481db01da181c2d085df026e051c50989a1069205e40c64c53815602a46278c5f142627bc500819d18a609bc02f85810a6214a410c820d0996287412984b703ba18142cf86910ffa143411588b498bb2fe405589ef0152313c62f8a01033a020462e8c5304de017c2bd85350a6214a4199833705e20b345f280d505ce076c0618bf50c0a27242cf85c9015e10242698a17143212ec27888b302a624aa62fc08104fa08dc1268333066e08ec178801b0042035403b821a98bb01ec03e89c914022f7413e8c5b805608ea62cc2cd18b1313e6278c5986620d245094c57809601da627c0ab0152)) (q (ReplayFast.packedGroup 6 0x65236fc7db10060c843f14105854e0c1c08a86df020a271236fc9cd0b4616042be8c0f0e0e1b7c3ed880306421f8c178835a8dbf160436f4707939a160408786df84a607d44e546018c56223a087c7d10fb5041608a83070b460a9c2c0857d03ae041419c835b05e20bf408745a38b02021404082570dbd043e18389c9054e273413181150af6043c40586010d56184c14480d1063f2dd44ea410f821e0c1c4e482a7139a098c08a858106520b3c401873f12aa26bc0a0802b0476271c1298c45041e07144eb84d71289043e18389c9054e273413181150b021f6c383884311720b3c4d78141005608ec4e38253188a083c0e289d709ae22ba082c9c500be0c1c4e482a7139a098c08a85810af60c7c45d88a70fb61c2c384888f064a210c40589cb0c121814177867b0d3620443b385a30c2208c44e3823b005e065c0d0825b01aa06340bc809b13360f3c44d810f020a274c1da8014863f0a9c3c98065138a0c1c4e489cd022a0c7c06280cd031a31d44b0431f8c560b3402f82630e1e0c8418f87431016182433d85cd102a1d04057481587ea030c28a80e313b20fec4ea480b80be202a387c05f0e1e0a2430b869b0c0a202e5fd81db1812271a3c9c9c5139a14d429489af05d60b3c3158842854f0c1c1538c8d13910c1e08a8793022a0c1c32ccc9506650c1e45b8307139a202c1908952860f22dc29a852917ea19640fd82eb060e18ac14b87d190060ca43e8462b8c560c7419488da8c57220c1908850860f14c42928659040e08542558bf50a6a14a40fd82eb13c628d44058307093e21ca183c8b7050e0a94315830690171e4c46b462b86762f043154793852e1ffa32ccbf5116e14d429482e50cb20a5c40187930fa1196629a852905ca22dc32c885111b61e4e1948a208cb314d429482e5116e2884190831d110518ee19288428ba707cc171450b97960ae208ac115116d0d864d083098966143a153cc950a1602e45094115822a325c15389ca8553154c2c742a7822a08a664a80b8822b045415382a90c561acc31d8229142a0c2410389e3067620ca184c2a7144108a608a82a7139a2fd44db823d0602281411482a90c561acc30e823f048226440b189a501d2174c122c2a30571045615382a90c561acc30e823d059a0a941b083090602281408a89f3144207d40fd89e3047e285208ac2cd061208f41808a05022a09146188990895328c41ff8a368603020c18041159442020c11e89e305720834103896f142a04544c88241140a068411c4115819a05dc5fa89b702c62694074814705b2324408a4361859a0a9c4e68309992a0cda153cc2d054d0c0611c802b17b90a9e180831b055218ac359869d0c3a08f42c085350a5215f41538309064212a41b0808317ea0b94428835b052a08dc5014361847a271c1b080850b2d0c26180831b047a1d0c1848bf5138e0d842cbc197047112a6292853109520bc417a82ef11b6236440a85490ada0ae426a81ad09561e4a254c5250a62220c4288c9905fa0ae444081ad035e15242b6887309aa12aa153c301063614d429482a709510aa629a852905520c6c180830b054e0a94254c2a306c22fd418483210952165c0fa8c9905d621422cbcbf501061604292857b0a6a14a4172880b058a03c40b244a98a6a14a42548c99173a0b9440544a98b02149429a881510a20bbc1614361847a15ec4e38085047208dc00d802f0342069c05a80c104ba09cc13f83d1138627144e489d913a6091c02f81db00fe0ffc4c28609014219ec1e985cd0cb20efc1b089cf07ce275406880af0656254a180c229060212a44a98321122e272c64d81f5040e25844e289c900b603345fd85970c01245e4e1823f1392272c419c5250a620854255879310a221cc0d78c988f270bc41778815035e2342254c301047a149429882cd06520c743a1873f11b631e44e581f5041e081c17b89c5139220cc3c982cf048226bc4c2814101aa013c5f3802b0142266c0ea811109520e0c48b4c798a4a14d429889c3173a08fc41989c9035e2514255821513950c061808c2d8652254a180cbf506020c6c29a852906120c8463c81ad185a07d4175885119320bf444082b90a923272616cbf5047a14d42948c2c98f32fd411e85350a5231e4616c2e5185931e629a8c7905de2e744284c7997ea0c24292853118f2202c42882fd1102152464f823f035e091443984ab042a324a64fc2b9193b189432286a90add31e629285350a6214a417582f1040612ac27e88d08613149429a85310a52220c17282eb03ea080c25584fd12890aa6183830905520a9415182290ba7174c63c8c9712c2272c64dc213041a272411f89c298f308f44e6896f19362644069817318f1326e122824113c6082450a45d38af6326c4e6808317ea26dc0b28c3101e226444d280c7028e05dc02d806f0b6216cc35586ad0c02174c5fd89f3022a2644122824113c607cc50a4115810615ec0b189a5022a059c0b04163810615ec0b14177810615ec01a8037132226940b1c0f102ee058a64dcc95192e0ccc4e58c9985e20bdc4054c97992a142c05c8c1d1425325614282770121324e618898c8a172fd429a8529050e024414280b9066e142c1734be781aa2f9a5e6c4070a291ac635986b1179932462e986ad0b65323e4e384f113a5323614380910c0f0a143034c8b8966) (q (ReplayFast.packedGroup 6 0x16c282c00700e508c61818269030e01ec11843bb8a0a0eec5248a47881a32aa282cb870c1a09a403d818700b602bc2e4869b0c0a171c356860f06060eec4fc8a19033a08b44d0823f0972279c2828a46970f0eec6528a4887771834134807b030e016c05785c90d3619342e386ad0c1e17ac1dd899d0af611f44fac405081a29324cec05b0af62672306c60d130f1024626460d994e22bc3068271030e01ec02d80af0b921a6c32689870dea282c50489e58dea016c2bd8363189a1014506899d874e205640a8396930f18341388187170e053c4c3818700f627dc138805b015e267405e80850b921a6c30285c50d56184c138805b142e279411e82390056065c0ed82cd059e05044dd49e584e20a324cec085046e08f42e286ab0c2609c41468a16930f0214138807b030e016c05785c90d36181432683b513f2090c0ee81e1032e004c16682cf04760e744de80bd187d0ed603d805b015e15ec1b183b517ee17e604285c70d5a16642e286ab0bf216c403d805b046e08ec11e801b0056065c0d089db007200540d8807301d60adc1d1899d17c627d21dac363010a016c05785c90d3619342bd84bb073a113424080c10476065c427414f810a01ec02d80af04e609241258237047608f40cb814f147a171c35685990b8a1aac2de807b00b627944c980390769053e03d805b015e171c35685990b8a1aac2de89870072318c4fc898906c6053a631c05b193d261e2e386ad0b32171435585bd00f6016c4f3898706c600d40a7c14f01152e1e138807b030e016c05785c90d36193450589ed1412016c2bd836309760e7461b844d170e2832306cca7149222bc50880850c1a0c6c436818700f6016c05785c50b921aac34d85b10c9a290c5f8c57b06c6318c1d38bf098c7021402d857b072e01cc2268035007212044cc89eb0182318a656c5c90d36181450880850c1a27fc18d886d00b6200c13981990476076c010802b059a0b3c0a089c099570a0c28a479d859e1e72654c26304da27ba627c05b13ee2824042827f189d329e2bd840d08f925565058b9d12a93296206873e994703b4650c2cf18c1327e25d884e993722fc64cc503116d325e2698c95897622ca125c27304950ed6622808b076a053e0a78014922f090448b4c93896a32460ff8a4a98f307fc2644917922e3112511ca2f06660d1c5114a3b93e628ec1994c75859a0cda609c0870af6100c0728c1307a131c625c8a4f042a28b251dc34713e128de0548a36877f016c52183bf1475319e27b8416988b00d40474c41897622e261fc44d028930b602d8c2c986f0fdc02d8363186d30e602d8c37874e0e624c6c0cd018e2632616c309109d3026042823b0042160404282370476030c0d08c08983f11340a1488180b62202609c0230185303e14285149813036412d4c03810a09fc11d802f0af6102c1e8495580b6282c52280850c1a09fc06789549783097428a4b9d880e2e6e13f851492ab08ec1d389f9034209b44f380af007225525cbc9c1146e03b4181815a939f093c50145cf8b9e02ba118c4f1077608c24d9c69b0b3926be3d98a0504d628da4cdc0af12ab171435585b100e52516224845e922f0f4c1e648db874e051c03848d9820a323c4ec48cf89e20f0a3d9c2690f650efe01d83a300e508c611884ff077d0eee13483030022004c0ad83bb046522ee1d488b980b6319a457cc3914860ff452448838b8a02ba440c00500e521ce3e88263140921b6436826f04e227ca436c9ff04da28da428c4bb1341213e60181dc90670674181823d04591dfe2bd877f063a0c94455481f8af6213c46783291119204602d881080eb016c03a4815889a11ea408c03900dd202e25985189007284412489ea8fb7016c5f547d184d2097c50a47b384e228423cec05b0f3a19ec30481db001e0014609479d80b616e42f08c408f272e6c0f0477f8af621b4190883c8ecf285416789b28e871d0c4ec4249834209223adc0c1083d1d3e032845502851d0e1818a108e1f061c03d870e8e83068412b46518c721942125c081049608da39fc2790a291c3e19681550c6e19ec2f8470b98e202ba384c5c7015d1c1e18180af183e055237ac0850c191b7e30a833e8493021412482388d4309dc199466780fa08b231dc321067518b6139823a8c571abc3164615864e18fa306c1a704f608ea300c6010eb6207c086879c8c03180408581110f6518063bf81130e9d16b62d6866a8843108424245a38a9215b2193c6a30d410c1e2e680ae854f27345fa89b6822b1abc333410f85460aea082c115060e0a9c087810482c3086451a410f8b46043c50a857b02ca0584618802b01e2059c4c889a500f2032401e808b0b7e16f435686ab0c2a1834193823b04ba0a32193c99100f22854502825f045e06740cd89f313c607d4510410f97ea168c2c0857b064e043c0b28c310056095c5fb823a864f168c2c085350a520bac17281eb181e07d417882530dbd041615389cd0e12041418fc3390c5618ec45d4105822a0a9c4e68709021e0c1c4e482630b0215f4300835b020a271c61b870704a62714106819d12c208bc066860d172e0a22082c307054e273438481051392098c08a857b04f609fc4e289d900be22dc37a874111060c9c18f46f584c615ec194832b0dea0c7e61f831e8e13041405a82a70a6a14a40f582e305e2) (ReplayFast.packedGroup 6 0x172435586ad0d3616c42f5864d076a0f5c1818a3709da24c21ebc14f00f6016c5c343b58af6284449a89310a0630dc2048a0a8007053c2988529081a134c0018187146e02a62bd89351262140c4964003802210340488011081a02a41da822700f6016c05785290a62134c1d3800313e627fc2048303112a226a001c07b00b602bc2e386ad0bd6171435585b1029e053462980730976000c51b874302b502a6436898b01510ed600880c10176053420783a7081a0f5c11b823b047a00bc03d805b015e17142e486ab0d3616c432f864d113e0ed45f88a48913f0e9c2bd83cf07a6105a1ebc5290a62134c44f8a108023183451c8011030e0f5a008c011147230fa4f2c407147d004662689e5002228e437a814f00f6016c20680a9080a10245068a4504d602bc46788150b8d279662680110dea01ec02d840d135e02bc2e386ad0cae28e4008814f00f62794202840913ea233c5224c4789e228f251ccc4d183a28e2467c363119d31060c38a2e947328e451780110dea28e460fc14f0af628245f2c303115128e60088be5030e28e25f2c0110dea10344d7814f00f6016c05785c70d5a195c60f8a37081228c41b18be4983f004437a840d135e01ec02d80af0b8e1ab42f585c50d5616c41d3814f13ca0c0c5c3c15b000601ca4f2c4090b921a6c32686f513ca282a51cc1fb14410f065178a09078228f2008cc1d00211e4e3c980ae9447099c5fd4011802231340a7857b0a6214a4202840d13ea327c4fd84d309df12ec49643c1860613bc4534011878200444f9857b08fa053c03d840d081228bc51b8a3109760d8c61b8be51067192c40ac6ad0cad004600883c187ea0fe41fd873f14850046008873f10da15ec240844d0e7e01ec0c3805b015e172434d864d0782311c4fb43cd810e0f321e0c05b074e288a008c18700f6016c206840910da02bc2e4869b0c9a00444fb881513f1004603d818700b602bc2e386ad0cae183c2e286ab0b7a102406080bb029e00441d38881147a20cc1e083bd09e2001c51c401180f6061c02d80af0b8e1ab432b860f0b8a1aac2d88529081a14c42698409017e053c0088a3d10662e1c1de401180f6061c02d80af0b921a6c32685c70d5a17ac0a7857b18820c0c0ad88a501ce004407684bb072e307c4e04c4180f6061c02d80af188232b2629c05b015e171435585b100e600144274bf781c2063a5f2c8cf077a28141ec824b132128e6504824b046e264c11e808e906709b405b80bb00f60f4c1ea83d91472264c1258051141220cc0504a3b93da092c4c44a23872e0e6c1ae836307a2090c52449cf9322092c5024231830e053c03d801106c6056c1818954829f08c40a780cd019e22cc60e8c54829f15ec0a7847c916715ec4594505815e17142e486ab0d3616c43268505072d22ce5ba8a3287af15ec5ba8c1d14650f462bd824f810e0f420a9cbe50185053e118840d029e28bc04880c10462288c0a7c231081a10140a78a33012203041188405029e28cc19983471451053e118840d146e10241fa807b00b60e9c0a7826b049e22cc0558a3109e222dc0a980af0b8a1aac32f83d7082d22ce2068405049e08c451b814f04d60e9c20483f500f6053402d85310a52134c45984f1112a02bc0a988b69167016c50c824318a522562e4869b0c9a20561d3805b1029093e118840911662254518824f144922564e78231081a28dc0a784f1074e22524e7c4090462273c60e8a30939f0fd403d8231081a28dc0a7826b00b6054c05785c90d3619341d388158af60d8c40a48b38462053c20480c1139e22cc5188333068e2892459c40d0a5214c42698231146e030427888b3097628ea4e7c231081a28dc0a7826b08120fd4060807b00b6054c05785c90d3619343028a3b033a12ec61b81e318ea28c20a7c40d0462053c4e786f5015628124e7c40d080a053c1d38231146e10241fa80c101760534298852909a6227c11b823d076a054c4cecc9b11690ed64c5807b00b60ed43fb8a189317099413789ee913f016c0348a0113da12ec634414f8462053c37a89cf1409053e118840d146e102420285310a52134c0a7889b1132227c1258c1d1409227e1188c1d132122662bf808907b20fbc44c489b848622d244cc89b113e140c44c414f84620fd4060807b02a605444ce83bb029e092c5028333068e280a0a7c231081a28dc20483f51316053c4c4499d8462103451b840907ea282c4fc814f84de053a1ddc03506c60f6404685c10d3619344ce42318af60eec067823117ed328e16784f11085327e2028a3e846315ec118847c992f019c13a80c2846310241184c938af62dd4648c99704962832633ca1104962662118c3bb019e031c06680a700b6101420689f5148a286c4cb83630496283418184f118ce08c4356864b1922324c1cc4c91819a033c50d83a9192108c62f5860f0cae08c2633c5310a52325c4fd43bb8af60eec631c40908f9311e5f1845513750eee30683ba987f15ec5fbcb75147d18362bd8c4687771834134818700f6016c05785c70d5a17ac307865707762fdc1188a3c97ef0eec4408a4319562204306826900f6061c4fb819d185a290a5f1c18700f6328a440c40d14850eee2bd847d0c1a09a403d818700b602bc2e386ad0bd6183c32b83bb04621714355865f0b620c0c2028a45074e22046338232970f)))) (q (q (ReplayFast.packedGroup 6 0x276413886f509da271a138c00313b209c41d380cf07ea04144e284bb06c2102464743618006016c125864913090c2629a852903e207ec172423981c2030a118c003018e033c4cb8c3113a908b601b814700dd056661085b082a7101c39f40a5800615ec4e68a05010602920a7c0030af627440528a08814f000c2bd89d31416029662d81648023016c03f85a9186d000e00180c5019a033c00880a5131a286c0408091050a101c05c8152814b3074008c003019e033462a80a7029e000c06680c7019e0044052857b0a6214a40ac8275182608b451b8a31145e13c40ff8a35099212d4495422d829e000c06680c7019e00440528159014e03142bd83030e0a101464b4159814e053c00180cd018e033c00880a50af605644c88a370bbe0f5a0acc003018a15ec0a780a706061c1438080cf0022056406188ab114e14d4298852909a6229428189ff148612e45278295042a0b8c05541598af622ac45385310a52327c26988a50a0631c44ff40a78006033405380cf18a9029e00180c7019e324a052c57b143628cc5268c910606229c278822c8023000c0668231080e1cfc50b8231080e1cfc00180cd018a2634040857b029e033c0088a1506061c04061828313de177c50c80a7014601ec02d8363014a20f43b381450eca0504226806d01ce0e5c0ad8c290c95029611884070e7e000c06780cd00222854181814f0af603144c680810e02030c14189ef0146029403d805b0a6a14a416682e317f60bc40ac86088463000c06780c7019a053c50d8a3319220c0c11881fb145108c613c857b0a6214a464588a5099e085451441598cf606342f8816702b108b64c38a4481571dfc40f40038c1a000a008ca1b140209fc60440038022000c04886070007053c11c83c1047208b4001823100f6016c32f801101561bd443980af0b8e1ab432b85c50d5616f40a7857b061228cc51b88cf1462021c2ef8403122e2642184c239029e0c0c2bd88a8847302ac37a800317c22832116c003046201ec02d865f002202ac37a8873015e171c356860f0bd60a0c11c822d1466101c28c84b3098628bc45d8a34845b0a0c001814f00f615ec181870502b6056400780eb02ce08b411e8241047e2f344d5899713d232ac02980b7013908e614186f5141a101c28c84b30986282445d8a0e8157000c118865f00f6016c055886d015e17142e385c90d561ab434d86130bd6183c3028361047228bc0a78003193e21b4118807b0af60c0c453815b001e08b41208bf906120ed663b89fe8613000c118807b029e0c0c0ad80e70af61c04455805b17f62684166830902822e5a11cc361145e0d844fb8361000608c403d805b015621b405785c50d56184c32f814f0af60ed411c8a43126a0c262bd85030612229a1dac361141108e604280af0b8a1aac3098793109e0b340cb877f047208f41444361800608c403d805b015621b405785c90d3618142e386ad0c1e17ac2e286ab0b62197c0a78361076a0efc18189f310a228da1dfc5290a62134c0a7807b0af6229c455870502b60564452800f01d6059c281822d135a0efc11e824100aa266406c809c876b02ac43680030462197c03d805b076a27cc5028a37010a12ec2cb43b5829e000c0558361046201ec02d886d015e0ed44f68c4d0182100c2fc836313f10ed60a78011000602ac1b085290a62134c118807b00b621b405785c90d3618141da84ef181202d4294853109a6053c054814f00060d8403d805b015e171c35686570b8a1aac2d8857b077e2dc45248363083913be2bd8a1118b212ec4528329125d0ed60a78003015610141b0c5290a62134c2bd89fb09de2932055c0030462004403d80ab13ca0d843e887430c9a0ed44f9464d80f6016c05785c70d5a183c2f5800313ca197c0a7857b06061c140ad8159001e059c116823d048208fc616864c8e87000c118807b00220d843e880ab13ca0ed44fd4361800608c405589e517362822118c187116502ae055823100221f4432f814f00f6016c2bd80af0b8e1ab42f5860f06c227cc181870502b605640078167045a08f4120823f0c9b262462b89da86c3172434d8605080e016c1b0423180221f4432f8003029e01ec02d85810af614d4294857d13f628cc0ce818706061934427823f097227a4525820f05c60d6c3bf888c8157053c03d805b0af61d0c2038b9d178228140c380af0156171c1d186ad140e17ac32b8b71046214544aa80b5083b0ef41e9841c8e87197c00189fb141a28cc136808504fe08ec11b8187032e08f4326465f80223154001c00307ea0fe41fd8a43181e0fe41fd8a4307ea145413f8a09029e0f062bd8be5145d000e00883c10122000a2cbc7f7109e08f42cb430986420a3a001c003061228bc37a8003183d0c261e08003029e0c22326c07b00b602bc2e4869b0c0a053c5f781db059a1dfa184c5310a520c2452143c18c0e000c0a7857b0c9a1bd4655840b078119360018c4100061934206807b0cbe27cc5cd8261076a281232fc0030c9a098c0a7857b17ca000c206850f096601ec02d80af0b921a6c3028c4e8c9b004450b43b5833a30b2184c4d30151000e0018c4c815701ec4f6830918a5000e008814f0af6000c37a840d01560ed40c38a37140a10241ebca3109e224c21dac14f0022000c37a840d015626bc1d3807b00b615ec05785c50b8e) (q (ReplayFast.packedGroup 6 0x582057c07b0022000c2bd81871952329c5ba823712ee27e450c8a49148a017c1fd80d1015e17143558613054e27f450c4237994e004429a8529046e0c2412182e3049613ac18f424b9122237c1948852848701ec0c380111952329c2bd8b75046e0c241ff824304960d841ddc0db03290d862bd8b7506c20ed606a819486c3000c4bc857f12b20fbc1ec889d0642242a125c5310a52092c10c84cb11a9090e1218a12814b0294190885e8613000c4be82a781b6018c639818c846f15f42bd8b751952061c03d85810a6214a419c835b046e0ffc121824b0432132c1538c7b13f60a3c30c867b0b9a317406542a784320bc41538a41129d0a9e1538329193222d2153c87b0a0621fa125c00312ca30bc02f8c5e8487000c29285310a5225a44f7820d0432277c26584ab143a12dc24f8940845b000c4b38303045908de19c857b16ea000c4be8a1f13fe293410683f701a227ac121823f142208dc23e424393fe017c5f7423780be021406089f5046e08f45f441dd80be07720cbc0850b02309411b414f8a6214a40a740f18b9602ba065c3f7184d02962bd8843107a0edc41c4011814a000c00840a5814a089c07889cf0492278c01f89f300be0eec2548a3100f621b404282730476065c5178363048626dc0768185002a166435685c7015e032c4594243800625bc052808504e60c2411d40f1830e01ec1dd80a5010a09cc11d8021049615fc29a85310a52134c07882eb077e0fbc15389f9137a292412182cf10f213dc42c42a78afe092c1f78085049209cc11b823d0476008403d8187054e14a429884d318ba065c1138361076a0f0410989f0878315fc1f782cf137e260c4dd83d9113212ec1948902876b092c11383b507ae28ec1e089fa876b15ec1da886887af12ec51f899307830f6442d850310bd0ed643c83b710b10d8603d89c1149a319c4018a4301da0ed2153c8af18ba000c4bb83bf054d03c629483bb115e3174052808504e608ec0158021046e08f412582490a6a0efc0788360877f039463643bb814a10341398514876b0d8c01f83d90196023c00a89b30b810d8600182a712ed0c2601580210a6a14a407842a7800625944bc896312b209b401f83d9019609c6385808e814b000c052817782ee25ba052c529194a14c4269827111b214d405282eb06060a9c4fc89bd1492090c1678840854f09c465288d90a6a14a405282eb06060a9c18485290a62134c1b089ff09e20c7c4f88355111d0d8616789bb13820ed464a43098a5214c42698843108213c44ff8a430972085c52742a7800625944af8ca312f909c665285350a5202941758a05141627b44d882cf142214c42948a0909a60d84275887882ef084c51040a5994a2364052857b08aa1202052cca5014a05dc05b819506aa085c51285290a62134c13889f3146e29046374271860628b4116c4f1116d03c6078814082ef000c298852912ca25bc4bb897d060613c42698c9512e9053e267851081e3084c17140a7808a2e0a052c00312ce084c501401192c2084c4e54003800630740018011012101c634985d48023181c001c0030af600444e6808302ca00b420e80030022041403889f30dea28142788a47146d01c603f800300220a9c4e6857b0106059407889a5028e30640b380a509da05dc16c85b30d5a16fc4598c3113220f640464011930e000c0828ca700e21bd41848bf50782004451e8ca700e21bd4184857b0106059407880a509da2fd43d9805b00fe029c45780ae814f000c08286f5076a016c2e286ab0b62029c278822d133d029e2e286ab0b62016c11689ac80e300441eb8bf500e206244dd4071994e21b40528011014e0f5a008cca7014a000c08280110dea0c245fa84ed07820c242bd808302ca03c45fa87b3115e016c0a78a0b137a26a403e8037028e02bc2e286ab0b6201c41d3827108f9053e2bd847d0f66016c03f80af0b8a1aac2d88003020a2fd42bd808302ca03c460c8167080a09c40a783bb09e20efa1dac3b51381004665380a510da13bc626801104e1029e2bd808302ca03c4073802b17ea13b423e80c10476029a277c5290a62134c457800313b2274c4e284bb09de22d4195894e89df12ec03f80031392033402d884f117606644eb89c3041e272a276cc31131908c63e888731401053e118805b133e26c4506803711b5029600181050af632940a789cd146e020c0b2802d014a13c420ecb8d146102960a780a504e628121ebc00313a1053e0a78c4c8613000c46c42df80fa31820a7c14f04e3030405d8003020a15ec20289f508122754522816509e200ac11d8a0c829f09c406080bb000604144408409188e053a053c3f50006041402d80a700fa02bc2e4869b0bba0c2427889f9137a0b7c4d4430980b627044d682df13fd029e1fa80c10176016c03480a713da26c403f82cf015e30d464242718a5232941388bf5002202fc2bd80bb02ca00ac29880c118f20c22008c0c1017615ec0b2802b047603c40738bf50006041429a852905d6102400883c1831227044de83b589e226c2008c7b3019e0fd4001810500b600441b0807d015e172434d85dd076a016c25d89c1135a0b7e1678c82802314a429884d3019e0fd406080bb00b6004452489f9014e26f44d4819d00fa0b7a1dfcc3113310b7e167814705be21f21b0ca11097627b2138c003020a) (ReplayFast.packedGroup 6 0xe720d8c199036118fe1aa8349164d18f619e863d0c7e187c1938b60900701245c047f789ba23c2358c4db09ae23b2054c6b10d39005605480148fa3038c06a8aa882ab0614076815486d30da42e047b380ae00c23c9c4970aca14f2057c25f051202bc333422f84be066c11f822e8eff100425a83988ecf0aac18b82c48ecb09f41974743975e18fa39fc32917ad1ade24285c30d6d1c2e0e082c2825f16442c4412b825e006409543938136096a1c5c38b003a0e4a383c52b08951c1629c83c08e0310b41dc46b3839e0b22357c38307711ab618781c905951aae1878588858f0aac16346a387060f0234dc62f175e043a34cc4950061198603d807f0d0e10945df86748a4b1494330469782420ee234ac495092600c2349c5410b111a3e30a833c8d1b048c164416d8b52044c0b6430b85460c2a344c29706b51a1e21284668d0b020406a80c28d070d8c1d4815987320564039468181c631b233dc03b019a0ebc0394045808a027a338c4b50a1904de0c482cf026d168611f819b0b4105f60be85888cd7126c29e466388ea162232fc277053d197632883968cb701f413487068caf0c5c161435386b20d4c2c4465383322044326cbf303b5192e29583b68c930aac161464784f20a7a322c347065d190e03280c28c7311cc2c446378606061c0aa463584ee0efa316c129025e03cc1614517881a145a314c2851711189615183048c33035420f425184a216221f4c0d903020fa404f434b86961622309c02f071d145e14285168c1f11540a2460d971e07522d0c25f0b4208ba19ac28506691826253839086d316d4037436786d20d9c29e40c984c200fe064803f048e1822174c0e308350b86170852f05d1182603c8c3c8c0f017c427460580be1e4a2d2c0610b4917fe03f88ce8bfb09b45f145fb80c232222fcc477031d053e060814e8bef0fe461c45f380f23112039c05b00e501be02d806e82ab01ec0aa41db80be076a047c079011d08be03e822e82af01ec0ab415b80f6056a1ccc0610731022e03c808a872f01841cb439d80c20e721cdc0610735077e02f81de83c7017c0f141e180be078209ec05d027904e602e81388277017409d413780ba04da1dec07f0779023603c808c846701f411943c380fe0f0a2f5c6a30ce117a635186288bcb1a8c2f245df8d5e17ca275c69b09d5177634d86868bab1a6c2fe45cd8d56220a257c6ab095d172e355868e8b93191432145c78c8a18d22e2c6450c49170e34186808b7f1a0c33545a98d0617da2d3c6950d19167e34a86848b3b1a5432e45998d2a194a276c6b309d9165e31c86628b2b19ec34445798cf617fa258c6ad0961149635686468a431ab42fd44ef8d321482276c6970a4100562d3801489d7167400a44b18b320052257c59500290cb6181818704d20cb2256c05f14450a6e076805d053512ae0428baa895302145d0449f80a62e7a235c0e316f50f2604383c881430204050444b8a8212aa163c545058d0b262a282c88797021c1e543cf810e0f3a0f8c06703e108ee042823a846b021411a441d8af611aa0a2c0650289027e040809e813b020404e414380ca050a1ecc54109610f5e2a084ac8783150425743b98a86112a162c54505890b2e2a282ca8587151416143b78a7e15e20afc08302bd0d860258b828657019c5ad431f800625e2184c00312e90c06001897085b3000c4b442a78006259a138c00312c9092e00189628487000c4af42418006258211bc00312dd08c6001897a845b033416c414180ca05020b2c31504a5032e1ab8588815f30ec30740ab8cf618da054c6390cb502960b0801104ee0d1c19940778d5617a2008c077144a004403b8a208023004460c8171186201fc0a685350a522fd403b82e5020a15f4052858106b6032c05583b9076e02a437a8231136a01740c480af03ee167c4f089a3131e01040648270815f029403b8a12815300440a685350a522fd403b82e5020a15f4052858106b6032c2bd808302ca0064618857f015202bc5b983ee80ef02940088bf5000601dc4bb8a31143226f4100820d195201744fc89e7059e06640ed86090cf6170c6188c19132a059c03c80c9048e00fc0454077810615ec116806301b6059400c8076845b000c4b780cb80fe30640b8816718622fd4001857b12d2257c640895912b6098c02e8189007a08b404585bf0d5a171c0658b7512f108b6001823d04820c044b340a5800602940fd81fd12d905de04183be814b00445fa80030a6a14a4175817717ea05340828c31010615ec0b2802b0c5a02940b08019003e038403b40a586aa084c05240af815e02aa054c0a913690586001896c814b02ac001857f12ca25dc4af8967059e0edc27880a512fa054c1f740af876e0292054c2cf13e10296052884a8023000c00880a912c208044e540a98022000c0548011015e0c0c0b082050402291c294853109922674516416180221bd4523800312ee08b44be40af80221bd400189670402280a054c96f04022882008c57b002202a44e689d3139232a403f8b7513aa0fdc0688ca7139627644e2805f000625842988529041a08644e184cb13ae066425b894f109e0cac45a40a9802201ec05789f3142a329c51b84a9116603440548161144102a651b89f30a6214a42698a2f015212ec63f4161800625bc10689e30332098402f884f096e))) (q (ReplayFast.packedGroup 6 0xfdc363836907c62c6a083c0cf0dae135401b8261045a16c42d985b90bb230ac2908b7f041e1664166854f0ad61a94354859f0b920cbc31e8107067a0a3a083cc2b04c206640ee86bb00ca01641678323097a123c24584af036606d40758247020e2b7c55781730d790c8e14783fb0646173231ec06515c22c1c0748136865f02f41a4832e8b330194360865303b60bc41778ae1001e1b1435f81370c790ece0648413125a245c36885770dae13541b8897300ce2c7459583b304c203342cc86a5041e15ac585854f0ca51b464b9898d028e30544c6806713222c7c5ac8b2d16a2098406786d09323019c1d88b1d16562d3c13080cd0da126360328af507622bda496c413125a245c1d7492d8192040c05985771716063c22e847512590ebe4c683ad075e2d624c6cb5307622d524b9c35512f1256621e81168e5711141c6441380c6032453c8959082509360598017049a02722fec07d033a12c2209c06300ca297c0748973061202fc059896f12f2258c1ab8413151a2dac20d441392f2018c0328a5f06922a0c0c4806714da0d545398261059e25bc068841318c217f403c8a6502e6294a209c4130e5500f601e8169022d260e5d389778a6e0ee24acc44d12ed255622f845d128b11cc496c42b07711e762438a8b073e2a42399c06500c629741cf8a60890f0e9424346ed89222e9a372c4450b1102e605f80bd00460f4405c80108be70674303450984ce14221b4c0cd00ce2bfc55b8039048e0da42f946d183121e72054c0a90b451b3e2a78655176d19fe01180170a8615041c845e5993a043a064c0c90e5513b608a8442835f15ac276869c819302fc05980630e6603240d7841f14ad06be0648733017e02cc03181af083e2a32243c3a115110c9e36b856f17a615c42a386d109aa13744ac41af81921ccc4b384870cfe0c9c2f2814b0dca13541d081af09721b5c36884dd0ade1b3c2a3892c8dcb03244b38733090e19fc2f2814b064e15c436b41af80ce018c4a28a6a819715144aa40c98e66263406581af0dca1bb41d18967128a02fc0598067083e2c6410a8979031e05e4594833902ce032456246ed817e02cc033841f163a08544bc818f02f22cac19c816701922b1a372c98d035e1ccc37283a3041e02fc059841f16151b960658967128a1ccc05f80b30dca263410781ae8dcb107c58444d1902a180a266c26d0f3906be0658733035e13341d78967017e02cc4a2841f16a5133605f80b3083e2d620d7c733017e02cc1d183a9035e107c5ab41af8196259c4a240cb8e6602fc05980cb035e0ea420f8adc8907187c15e41af8e6602fc05981ae8513134429584cc81971ccc05f80b3019606be20f8ad88197263439983a31322245c56b8983088a0a24065820f1591032e26a86ed12ce25e4065848305ee06ba065c31101950a260338acb12ce02cc24e8383094e2b2401c81990dca08f40d985d50c2e085456680cd04c20a2419c81948dcb1354059801701422aa43728247042a2b32372c4830dc9264601180170a8615041c889a6931b1ccc05f80b3131a107c569498d8e66259c22f84491319120e2418570931f263c1d783a3167d263e59a83a91671263648b898b967a26261d18b368c13008c00b86088e67259c03187450e6629e444c8989128a2b424c4c74500c61ccc53c80650da72ba40a386d2930f0da404645ad8b5a2e92399c96708be150c37680b3031e258c39946af885611cc357498581360fca481c19912051d164b38745074a25f24c1c96708bd1cce0ca847501950ef61b183bc8ddb02fc62641af8dca1bb40d78732910322042b8497d884215c24bdc89914f116ae2d5810e92f302cc0ca4159802600140ac4977817e11fa4bac06500c6298c1d28a5e92e3018c53b496f8166063a44cc3a7075a2cd2179c56105e622624b6c1110885259e4b1896692d3078c60b813c92cf02fc23e857b0a7e02cc0ca818f0b2224ba4b2c14715d5258e05981950626063a4b0c325177a257e19d895b8b921ae24acc92d0d9d255618b8b6a925f11c42c447058e0a0b0a496c067125712442674917817e02cc20f44238222108a481c2610c0d16962d281dc8c4f189c19e49018332236e13781dc91b302dc0ca4519816e02d428c43c987c60d941e448d5830a03b409e48cf86da14f2459c26703c522be0c4813c8d1f1a3c2b8484f89ee217240ec89d09ee22da3d8c90509fe1ffa3cdc4f712011d6627b87ae8e9b1d643cd874d02221ec23cdc10b02261df23acc7590f36043440e451d8856159c29e451b8a36147442748ab85fa2262453c2af023a0b22452c3190136095a44fc3250679226e2ae88998b220eda448c8910dc522560408085039e0962448c081010a0a5c447c1c104a922360e082ca83570c3c16140bb817602c40438081035513be27785bf087d220e23b83ee91031a7c30f810e90f30444439cc9d057521b6150810b057521a61948b6890bf1354225485b884a1102420c087010611b4420455b8ab60b4a42cc6230b7e108a428c4250222213e220884b8576171433648438102021412b4841885a1072419c081010a096239dc31510651a0e1fe86828dc71cec27c86e290730a5c12b48338382096240fcbb10d691aae2a286aa8357107c1f741a9835206ac29e43c387fa0d8c1ce8833078512be02f8199095d0ffe1ff83630976) (q (ReplayFast.packedGroup 6 0x13f43f149078aca126429e48fd88e623f2482cb81044923f604b838507e523c624a81bb0895196e2b781ad0cb523be2b1853c91d70a1c19f48db82221102467c0570721162e28185510b151b0608886c09167212c22145958b2a193a34cc3d908960e1c34c450b8a162d8a3fcc08902dd1fc617a83b685730a8415c436b86d6233a3f6c4f709f21fc23f5c7eb0ff213f427d87ec8ff31fe427f88fc9003200427f89068fd713dc27a84f90fd5225608986c08fef013c04f479d850e094a360c51b0d811d161b6849a8e7f0714129450b8542142a399c403083d1cc614b8b81043d182618886088e5b2f2c2b8472b849e100c1f9469788e60e1434b46f785e20b82378c311025d1bb647984f511d917f62fe89508dcb00ac016823b0182093a36fc14d06151b5e016801d02591b4e27a89488da30c6404d85b28d971b7c2b746c78aaa0c942c641af891a152c0d746258642168c5d986248d8b043c5e585a28d8315bc288c69f0c3e045428846bf81c6107a35ec50b0ae11aee27084910d5917be27385ee8d63138437645b3852e16ca356c55d099119fe28188f08ce3140c489465b89061a7a329c4370a7910fe2128687176a10fa291c5230b1118fe5ec8442825f14fc097463d86162ee41224619891a140c2794609852e096a2ffc4e3089517f627a89468bf7015c1f945f183a20f022f7c1c507b1175e0e2844a8b67071412d45a58b32235a2bcc5790f85166627a88d285330a6412d457989ea1efa2abc4f51271148627a89108a3b20bc28188368a232f1c220450f905a13d441844d78aaa1cfa257c1870cb512ae200867082d3103c0b444878752121a247c5430a39106e26b87f6882709dc11c441181b6301a1fdc3fd0bfd09ae13585fa87df11dc4c243e9864a2ef20a0c0f702810f2617b86ac856f01ec03f89d313a201f44e386f5138a300c4ec85310a520ada1d9c31511290dee02683e886d3013c0ea432f89760562193c07b00fa0c2a191c0b5016e08d401783ca856f12ec2698736849b14e4267422d819a05620dac40b04fe144a0acc1590b4906c60ce88b28327064c4a184fb1209064e27b84f511fd05a61d383ae82bf23bc35888ea81a7066413681da808b034c0224107808e2df2064c53d06ce02fe24c80308173069c255408f80860eac250837a81171024234847c80b3067c0f8403f8a1e0304288402380962e02010c4bb11b5005e0328063011e090c010803f12c6005c4ae891700b202e453089750dca2e2a00bc06500c6090c05f80b30046005c1d180c90116106c05c838d00b21b92045c3a3020e032403280630486022a083c0b30bf10326032867f137102e6032873307460e9c578408f804200fc08383a3074e0ea4047891716ae15dc0648147064e1a9c2e180b882af11cc1dc4107819200fc010808f020d04de0b9809e820f04dc083845c826f018c2bb89170f39041e08180b312ce117c21583b908ea063a05cc4890d9502a62ab858a811f008433f80b30046005c05c818f12c6016404786e50719023e05c867f16d5022e2c4805986ae25e201ec46108f10086064802100c600fc032803d14b60e9c48b8964807b03240108147007a018c01f8971073e245c53d403d92f2008c00b8059071a111401e40598166063c23b803d80ce018c01080c9028e29a44b5816100ca258c2c4835105c229d416786f680430084031803f122e29ec1d2806700ca1d144b3872d00b21bc4170831b007901664b3872d00c6019452d806714d20b3c01ec0a90e61008601f80bf01660e9c1d48021018e00f44c78b4715820f9c20d403d80420334063803f074e00f4592808b157100f605f80b3083e00fc1d3898b0042031c55f803d0192019457580e900ce2c44513803700c6058405e80b304162c140cc805906a60a7c04d819280b302cc0118017071e0284083849d047a175c2bc81b2807b008c00b83eb0e550086064803700de00fc1d483a7019200dc05f80bd0166019c0328059004216cc5f6803d131e2c4c5768b4701d2106c1e983df07ce2d145608363011e17f411e8235164500f62d98137122e055c064803f074e019457580e9181a2fb401b8023003e005c0b4838d020e10f455f8117007a059c0af4169803e0f4c1f18abf011a059c0b4815f82be2bea0abc0c9007e0e9c0328aeb01d2019c58885b3181a16c401b80590046005c5a1807f06c612bc2fe8b0516421824253843d088a0e3c08b8167049a0fba09bc03f07460e9c48b8b36807f104c0648065007e1b4a083c0b30046005c04f838d02ce2562045c0bf0c3100fe49680c9082625cc03289170da215dc1078107028e01b45738ae1182a2bbc01f8aaf12de04dc0b980eb15bd00fe0328067028e2b8c01b80b3007e059c0c7403f848e0664130803f01160ce42e085d5190e06c40ed82b7059a0bfa09bc06500ce2b8c130891715ea02cc02c801712de05cc09b8adf0be217bc03d818716fe03c41fb828d15e608f41f180a0826f01940338ae304c202fc05e80590042059c0b98adf00f6061c31b815715ca11841e4823515e608f41fb8bef067225e2045c2470115041e20980c912e624b448b86d10aee00dc03283b3019e01bc2d885d9036a041c57380e9026e18fc4bc41b5922e1b441078973006e019c586806500ce2b8c06786bb00b201bc2d88c15162e098c0c485cd0822) (ReplayFast.packedGroup 6 0xf54292808e80c7036c03180c289bf033c039439989be0e622cac36115460d7c55683cb153a08242ca421384262a7a444c3a7073e29441b08aa28e7b08fc14642db85b62a7a2cac4b515461cf41d0877f09bf165426f47e785ae2a7a2f9c07d0be5186e30d869181a209bc1d3832e8c3729442eec20d153d143628b8aa1030e062454a8a9308d22ff21e5c26501a20f2c14684b507f21774348850c8bbb099406883cb051a12d41d285dd09fa137a1e5c3a507f2185c30d8c650b2e1dfc4cd835d06c60f4c1e58aa689572a7413280d1074e0cbc54c84ab0b9707d454f44ab953a1f9c55583a704ca0fe40688a97007201cc2d885bb0b96165c25584f713351f9e13280d1074e0cbc54c87df84062a7a3ebc0211549086610c8a9e8fab12ec1af840107391f3e3e687cf0fae0ca43f347cd8f9a1f5418e87de908f016411243f7908e22221eac3d507ed037e06f8a0690c7218c451831d119129361d3839f1515292e00d802f0721292621588ee92cf048c4b34a4783de088a4b3c31708ea259a522c1c90bfd1cee5b18bb316b9020604080850e75290e239838313f1227e44f83e894830204042858504b128fe2978539099120e6371896a8e870a8c3a143af89aa0ea41d7424d8a5e093239eca9709422a8a371c081010a1b8c18888388d130c4434447358e7a13d439a497788e60e0c4bb86a28be30e242f840d784b2035c04f413b892a06f435140e981b6200a037c06f01d2304409d47b788d211e20efc19903bd19562a7865505711e863db81110f411e7617e868886770c745ae833b044e1e72331c5430632198a51ec1031101184e00d86129023033440849f593ea00c24fec40d13f91fc62b087f0918323041b28010860b0ca41528304947711d41dc464985de192251cc56313162894018432f88020cba4adc27f0475227e4ad889e827303b409c4235835208d24b2cadd074e2b6a1efc3df12c928de27a88f292cb100c4b24a35894a289a057c19b047e02ba519c02f005a0ad41b34a31892213842254a2f81ee050a286c4f90a1917fe24885fe945b029c10d43f787ee105a32dc65b07b1289e02b81d48c970bec0e48a2705861614325844a944f14e42254a25892e133a3b3c1230ecd287e1878a1e94470c3c0e48a1e8b5f0bb42d74a1f85da192250ec05713b516b62d68bc4845b12ec25b8b3e82ff0984116417d82fe05f24cdc0d1082d0e5e02d899a811f0f54047435187fa0d8c1cb434586a20d142c44a1b8626150c331485990b2043a50cc0cd00e5207e2a9881f0551285e4ad89d683b3076425f4a158ad21172439c2a110e5284e1d18b56942314e429582e6941f29a425d8a78941b25dc1e04a0b835208ea2d9c3110b6526e604d89b8909701745c8442388460a8c4254a0980aa2e8c0944a07808e2e02385c3150e152816089810e94032f442fa810e93ff0a8c439c10b10e527f613c82388e871d0c4eb49fb92a213dc484429384b60964149823a93f3020404383f093ef04fc17349f59392273a4f9c52d0a5e04024f8c383174d27be2498381174d0e361ec844b09260e324f6c1fb05d527ae29c852b05c9131e263853c93d3159426748938712224a470c495037a112a096c0550259222644488e093cf10d41b746738ace19ca08cc1d302310b6664682d893cb0e0c1f949e3870210bc1dc46538ac6194a4edc08713b51f3619283210f992786202847e93bf015c5d349db86ca00c21e7c3cf09260d941e049d984fa08ea460c3d100211c3e0a182e684d309a43874119862e0462387c3030e1d2226460831d1111275e190833c93ab0f2c20e411996de272c08c48558aca272429e4847908e215208cc119058903ee07d853c93a702d419949d1874a0ec453c49cf8ace194a4e6c1190061272e15682af0061224e18b83811125272615882b3006102a62a480a89127048c4e2485591260ca442a49c7882a12224e2c8a705920ab401849c382460b2a4e0c567086e0acc29e488b8136220a426c88b06522132423c3250642211a4dfc8f7082a242a4dec5e90d6926ee07980f50a7926e623b83f0936f158c265454d8a92153449249b58a92153c44349b38446200c10e44d989b225324d8c87d0ad526be192833a935b07e41734481816e1202387c0eb0e1d26ae2b1853d017f125c05f498b8932262a4d4c37d0771269e0dc81c7006124b621a849711dd1e4e21a879291a313e446847ff89fa13d43ff46b78542044415d458f8d6e163a3fdc2fd12591cb639684f909ea1fea4d2c3e917760ae24d0c33d0e871d0c15d499f8c3e178a4cec01b005604b2425c111109526661508850932f04444594995816e11fa339c4350a79118e339846293270edc2af845a814302844c8c0510305263e27388aa879710241e5498d8222216a4c5c1e9099d02860c180d50141261600d802f071925e648a84f90fe525d623b801d012e0e1c395487d8a92153c2a5887c92e712540dd83c092e310241e6496f899e13240f6851492d702c40ca4967810602040c143b5876a060a395c72b07e125961b283ca92c7254c27c88068fdf07d41db47b18f6213dc27c87ee900b24c427c87f49003254427c88048fdb1fb440047d389f21f4a4afc56503de124427184ca92bb257c2c649598d8e0c944af492d89ca226a48bc365079d1cb64a184fd0ffd0af639682bc8fc7))))) (q (q (q (ReplayFast.packedGroup 6 0x2a9c204813281ff00f454a802d018203fc03f815b954e04ce234824e81ff03c454c805f1526017412e8c6b190e03fc556827f095a2a6a07fcaa504ba12ec0f040f7807a2a54552846108d20fec55340f180c62944078827505062ab405a803d152a2a940c784ab02ba2dd455440f1807a2a5407f80fd00be2a4c12e80e7005626044bf820101e203dc55684c5015610340f882cd18c2062455083d508fd03de07b82db14a22a942ee84aa81e303dc100803d152a2a9402f8a9304ba11340ad813301e22ab41358aa700fe144a078c05f1526056c09981350402017412e80e7015610340788b9304cd056e0ad873c85b71494552415b954a017c549844d01ee080412e80e700560b6c0ad818915420c0c5568c1b09550c0e206847e85b700f454a807f154e09ae20487b682b7017442585cf0fb60b34328800703e212cc2fb40f7803e00943408aa8815700ac03e84a0807b009401e8a9d01ee007c13580c3154a02ac080c3f90fa102ae0558aa1007a2a7407b8c7500f6040454c805f1526061401e8a9d019a056c259825d0c0902ae01e8a9d02022a6402f8a93059e02aa01ec03d155a007c0128279047209ae01e8a5a82b700f4556840d007a2ab454e80f7004a007c28c80c2815703dc066802b02b602ac250415b954a007c01285ec81ef033401e8aad02022a6402f8a93030a2a9412e80e7005a0304142827f15422a6c167830301ee294c055403d82022a6402f8a93030a2a9412e84bb08020c1c01e8a9d019a0cb416782db154100f618380c1154a040454c84bb00be2a4c0c280e704e609dc54d8aa109860c0c167844d04d6180c614803d02b50c1e1008aa50802040454c84bb00be2a4c0c2807b00ba097418385cf180a19441968413153a0d7c0108a51002600141ce813517d5104e02f8a9302022a6454f8aa50802061412e807b00ba0c1c60284bb040e240454b432d954a100402f8a93030a097403d8101153212ec3024201803e00942634101803e009408088c9019a2aa454e8275077d04060a6832d0202017c549818500f62a9412e8413155a2a7c10182011556294425a88ba882701ec02f8a93030a097402e814d065a04040788b9301ce00ac14181f1059a10341334101954a017c00f802500560fd42008aad050607c406182b3020210ec21b8480865b104c30d40ab80be2a4c03d818501ce097402e830701561c246148637065a059c19c819088270534552805f003e009426a8413050612bc2f6c3f507f21f4406144af80be053426a8413050622e4259805f1526061403d8aa504ba2a7c10088bb14a1104e4f98a3f099214dc08042db84ee09f454e8a9b019a17ca147c05f1526007c012863501ca2a8464b82cf153107760ee8072846728640eec00503b5061e2ee8a9881ef17b4643819d015f0b3c0ed405f954a0b6c1198aad05062a6402f827f1536067412e8279153a077425c8aab050a2a842568a9f059a03dc54a8303019a083c54b8255047e1f34057405f85b608cc55682831532017c07b8a95050a2a8413f8a9b060609e454e80cd030e030403d825d01ce00b43018c871852294c63542338466180c16d828f153a09d454c8273153606743eb423381ee2a5416d828f153a09dc550827315360c0c13a8a99033a061c060825d01ce00b46198c290466056c2788a4e851f2a942098a9900c6294402d80f7152a0b6c1408aa104f62a6c0668187016a01ec12e80e708020c1c2578b7f02ce0a3c19c818c851f0334147435f819a12ec481835e8827190c066818701ee2a5403d825d154a12ec3028405859a183a0c3c2db018202d407b8a95003e00940c38aa10c52018c2098281155a294454e8a99154a1a443d942db954a273c5568025003e101406182db1532097406280630fa20cbe444832f14a1273e28a8405954a101455482db1532273c54d8a5714b710345564a57833a006401084bb0c16194452b836308122a9a52bc0b70bee2e045284a5382b60ff4527c461049e2a9a45cc01f004a031446480c3080e2aa2263c0c51192131c061464388022a9216dc2db0c1d144e200852514a212ac1d381ff117212d455544c7880a2aa2250c23b1535099e09e844d08fd0976133825d155a0994321425d881a099c12e801f004a00ac061823b1536144c2508398898b131426342679532099c54d825d139f00ac11d499b896617dc5524969980a06c2464c0cf0e79228e25c8aa48433086452847e784922a6a3d9c41f15510336066873d80c62942147c265051d190e2ee8a9c8c371f7c55545dd83f62a7a2cac0e10c8514960fe8205153a0f2c55541e3842a2a7a007c18900ba0b3c2928c6b18c2321c00781e28a4b0024005896881a3034412e828104fa2a6454d861b152e14245cc873c8987097413a827715322a840ce82cf03c6305c46a44a18942036c52844a1954a130c55580c500720ea403985b901c22dfc54e80fb84be1cf207cc0f901f50d1e5f98072866b2ab41a3833487ab0a044c0897f005603f41ea853d139e158c0f843d580560a0426287e703e10e6e61087e706562a9425984c307360ea45554399953e07d454b435f8bba2a5a109c3670f65018e1b08aa3154a036c5bd8aa910062a5c03182191555023e06d87d114a2222401c84de80c70d7c44483f91072165410984a1153a03441cc84b915320a0c031840b154e) (q (ReplayFast.packedGroup 6 0xf3202fcaeb15a6051c53d405b972a11fa01ec113179e110a012c3170d1900861b885ac803f073409282c8802714e429582e2801f161c0d582cb01e601340c0809f08e604a2006c1c50bfd002e14280c280130f8c48b4007861e16ba002c15f083623d2000c001000e038454e82631542097c54d8265155a098454c80ad00c6294400285b1073611341814005800e038454e8aa50002098454c808f073100060008aa50202001a000c001153e0d244e980068003001c0328007018a018c528805b01a22a4c5508189000231ac64385cd0b62001454c82cf099a08cc01e806b003e2a92002c0d115262a840c4806314a2016c00380c5000217342d88a9f03ea019c54b40019542034454980070166003c03e807f00162a6c5538001152e068450e8aa3000a16c461580af0b962a62002c00700c6294400987d0800303445498aa1000e000454c82cf01a630ac2d880248003001c00287d100c6294403e8a9b001a0004062832b153e080c55583b100e616c4610899a800b2a840028a990042017c551800f00fa2a6c0d3807f154e001c0598a1d152e01ec54a8009059a034454980670b621764457844d04d5019e012800680bf001c02f806581c22a7202fc02100fe2a9c03e8a9b000e1f4400380c500c629441d6805f0b7216ec5bf8597082e0a341e9823d0645017e031801314a100860688a930312001c062806314a2016c2e685b1007a00840098aa2807b1f44003402181a22a4c0c4806314a2016c00380c50b9a16c405980b1001e26044bf8a9f05aa0b740108a97004b023c5524021833e084a002c2cd01a22a4c5508189000e03140318a510fa2038454e8aa5074e0014000800b0c9a2862003c0071549004e01d83ad09bd001e01e8013004a2a64130806314a203343488021074e0fe455681590966001c54d808504fe030c0328a9300be02ac002c05b0b9a31ac1cb85050b62321c0028075026a076a02fc18900bd001e0128a9900c62944009826107f203341d3815909661a44556800700bf145c5504007804a2a640ce807d07f2018c52883a700260984066805b001e001c6358505190e11340ed82cf02862a4a003c3f900c629441d38013004a2a64130800f03122a4c02f81db0c1630ac2d88a19000e050c226865c80bf06242028a92804b004c143806314a200941418aad00be2aa42558aa480bf009413d8a9b05062ab400980cd00c629443ef8aab0b962a5c2d080fb09e2185c55385b507be19ec5514025804a00f65bd8aa8804b019c00987df155620e40618aa50796296a009c0131539007e1d384de8027017c0c388a300c6294400f806500ce2a4c01e8a99154a0ea401280bd0de60b3c5508a9f040e2a5c01c80730b62004c19a40bd803e018c5288aa50752019c54c803d059a02f454b8207153d00960318a51003e2a941d480671532019401e84d5049a0094166856505ce081c54b80bd83be00e41a34025953e007c01280bd0c8900960318a5100ce2a64552803d154209b407383f90049007e0c3801f155a018c528826f007a2a9420080e78752056200fc83900c6294400f82791552030c464840b154a2a9c61b864f180a1a0c01c8a9703e62a6428487e681a3003c3a74021954a2a642068aad0d220f2c0f040139856308401080130efd02ae0da807f154d028e0718407083d017e0f18aaa807b033454e88c9004b2aa454f835518a1007e13c83be801f00b4552803d152a003c1fa83fd02b5003e00f8025001e028c556840d01861f4400780a3155a02ac10080ff01e22a64552805f1526017412e801f004a018c4fe888914a22a7428280d10c9e194460285bb046604c403a40d1954a03c454c8889004a007c0518aad13fa2a740318a5102fe12cc02f8a9304ba017407f800f040202ac28283510a1a2a9a051c00f003e00f454a80a3153a05dc5548aa501e22a64100825d00c60cba051caa501e22a64007801f004a018c3408a510d222aa2007c0ff01e22a64552805f1526097407b80a302662ab425d800f154209dc13e8a9d153603442848aa90c1619441ff87d5154e2dc455140a3818203fc0788a99154a017c54980e7014623240668aa9153a0a3c13c8273027a2ab454d85e1097625a2099c0ff01e22a6402f8a9304ba039c142827f15422a6c0c482cf05bd03de07f80f1153200f454a805f152609740738469154e01fc07b8133155a0a145508189194104ce07b803d152a11a4553846101fe03c454c8aa500be2a4c12e84bb001e0f0c55084f104fa2a6a07bc0c101fe017c54980e7014623240668aa9153a0a3c13c8273027a2ab454d85db102a03da07fc0f115322a9422680ff119203341008aa9153a0304147827904e611e45568a9b097606c426880f681ff2a9402f8a93089a03c454c801f004a03fc0c48aa100c60c0c5288aad17921a045548691153a08e41a688d881ff04cc02f8a9301e22a6407f8135059a07745508aa500ba097463585b5043203c454c805f1526017412e802b0be6181c54d819909521d9454b8249047a0ce45f78a9c843312e41ca807503c3086455540ff81fe078455680ab081a202c16d41dd954a017c54980f11532017412e82cf01fe02ac63585b5190e0b6c25c83951556034c0ee8267152d0b6e12e80f10c0a2a62133c21114a107860788a99154a097425d8605026700f454a802d00fe) (ReplayFast.packedGroup 6 0xa3c41840ab8706099c010c79b1295004e0558021002613540c2850d0405061617781c9058e11240e484de8157008400980ab07060614133c4db0b0d061605580210a2e252c2898012815702ac26d88f304ce23da055c5270a9a02ac28b8021002613544a585250f821e6c23a84d5072e0f6408d81848a4f02ac01080130a5e136c2a588f30ab60e0c29345878a4e23ca2adc0210856004c26a85250f5a28ec08185e5112d14be28b80210026252c28980ab0a2e253c2a480210856004c26a85250f8228ec08185e511691496085865a8157145c055451387061e6a055c78f09b61dd2010c01309aa008417782ab1446072404282c70cae112c3838b7700aa04a407789eb05ce02ac0f5829f1209008600980210a26080e41784db103102a627c87ca8043008428b891b122a19c405440218d82145c10180211226136c47240218f2e149426d88e7004223ca293c4f711c5008600984d509f200843f44525923e004c26a84d10043071401083d88a2f004c289c4d50a1b15940f7892a89e30724324420380261434101851309b623cc40c808509e1144e417808509a11436009850d0026080c26a83d906e2144c26d854b0eea15bc34f811512da2392289c9130d821e3a286c1c50a1325e436085058f2213e43ab44f189f21fa2101c54109aa12440f7895f0406078c4e084f08a03072c0dd803089e320e426a85ff11e2072c01844df89aa0f6226cc493092a06d2268c94b09f21ff2266c0cd12a50d2e248885e86830d041a5418589aa27bc2a08839174e14dc298852b0309132e08d8a3a8993105c5d344c78fee095a261c37f174d0ff61ec837f07f912fe0d482528977099412c41b5824a06d20c2c185077112ae26e88f682b7056c25544b389ea2452009c0130637137437641b5823a00c2009c0130ad20012009c1ef09aa06d417889490aca02a45ea85010636004a257c11b006112b608d8016895723443f04435886a10da254c135103d128614b8a2d0c11120617b832c88f310ac21b418d816e063216fc3c505bd11a615c81ad0871118e519838e833b0c74313819c887323ac1c943d786320f5a10ec22108720872220c221043a012c21cc0dd17010d4651783b4802f005c1a84347802e0d1a1a7c017069d061600b8184851b005c14640bd802e02f2069c01701a5039e00b80e6817f005c05f4437802e26aa218c0171439002e00b800a8837005c42a4417802e1a52209c0171471103600b89da8233005c08c4409802e272a202c0171125100e00b89c48803005c4e443ff802e269a1fec0170d31032600b80c887f7005c3424031802e00c21fcc01708610de61bc876e87eb042c2d543e38fd20f8627c88f287bf06b430443d7813609621eac8e309f623b21e5c56308b90f0e3208488818b005c0624143802e047c4e640f981f2050a00bc0170e290efe08885e487370e6c16440258246009429d8a3a877b1554194858e873b11b4380439b8a760ee21c9c31907250e660918317147614ec162424980aa26420b4c1691522284c5ac416982d209245474397870611cc4c1435f8dea094a1aac26504b50d4621883b8869f19cc4fa43478af614f421d843900610d0e3ac87c2866b139c3f8432f918623d447b88190c4a225a196c31511190c8e05c8bdb05c50c1e2a1863886072d8c5b386c6845b2d241168b1285db01943a881130eb90b7e072841e82bf057c4ab42dd81361caa16dc85b022a0b5633e8484859f12441e042938f56205c085876c851f13dc40d428d836e070c0184285979e216a0a8c151084a044c22084630cc90a0614087a1021a042c41142818f061d4c089875e84ff0ddc01e427b8ad2117a13cc4f5116d09de369895284df21d427a887e84db1e3427a8790836b234c45881b5129109ae0ff86f504a9099e28180a884cb0c64188819084c714bc29385350a76282a130c5390a5e14d429d81a90dea256c265425f86520aa212ec389032505662a8815884930e9452642398a862922119c3110f3908661fe83bc815b158c056401f862a007a109c473135106960d28a348407158c512409f82f2027a100c4e70c95078e2948531099e00fa0f0c3110525077e158890683bb211c111413781aa04da0c2c053178504e60c2813883b701441b283e3071d073e1a1834f0b1107364bd8b3c836b275c30a8bc4836317a416840af826a02ba0d0c135033f0ca4152881e833b0a942ad418989221a8a0c3c1ef0ded06062ae849109c228c43f784ce818b06ec062417f8c2a275a0bbc311052e1cfa0afc94d0a0625420adc4f50fc505662468503097d055e24c823a81ef112407b4149892223ba070c0e1032904f62bd892e8267075c143821c81a304d4068413189ce0bca093c21b02030a040f840138026132a07fc321055103ee033849b175a006c0934073881201ca07bc0550dae0e42078c0b50319039e015802f130a1a641c840d38d2a073c1e0409f81aa013404f40d1821605244cf8bb6819b13dc4854005800a033426e84db1281033626c8946818b1a541eb40c385722eec36340bd862a272c16440b3870a055a058c58307e502be2b881490bce1a9a056c497099102ae50f89d2811f0c543594085862a07043244075861e0aac50f82ed0ba60d6a039c365049d019e016801d024d0196032810d02221e7a032c7b502162082031c40307c2))) (q (ReplayFast.packedGroup 6 0x3641278ba882cb10b40b283650839099e1c983d704e6282a101c383073906f610e82c482cb10b44ea415b837a0f0208cc39912ce0e0408c410d8242046c20b408187de1034445401f803e020443f40cd801a071415f4081803e1f4c066801f04ca056c0e0808110a613dc3b187a5136a217406983e3021a21820adc26501020714066801f10a620343b187a5136a042c1f140cd803e1f4c2b4845f12d6023c00f85710d4e170c04082c90706215c42e89c710e10206137801f8102007c047854f0ad61a745b283e912a5020646b801f8a9e023c2b5869d16ca007c04083e912c502060df801f84f6056c066808104ca072400f83890702112420140cd819a056c50a8165011e153c2b5869f0c3e099c047854f0ad61a7c30f84f909ee080c3e5416582ca023c2a7856b0d3e187c066815b038a0994147854f00ca2edc1f1879e80cb0bb40328780851f023c0ad80cd02ca28540e282650a9e15ac34f861f09ee080c3cf828f07c6040c3574203976e040c35787af02161dea0b2c08f0a9e15ac34f861f019a205c1498bb6819b056c0478165019a02bc10183170606135c45a4317917e0e5c403420383920c5c2a7856b0d52172434e8b650d3e18ac19d83e9117d03360b280cd0405099e27c89790a0a1adc3e54203811e153c2b586a90b9213e43e7833c819b15a417f8165011e153c2b586a90b921a745b2869f0c3e056c0e2800d04ca0afc143820308d226bc066420389a21b1c41b416582b605942b48025804a117a0b2c165037f13e43f2416582ca231c3b68267102d0596047856905fe09940ad81c5001a0afc0b2866314820b241c181be82cb28ac10b816082b7056c396854f011e15ac35485c90b3202bc2b484e903820c5419f828702ca096c195848682b7080c0ad808f0a9e15ac35485c909ea0e1427c87d8870b0c7419e420383221664047854f0ad61aa42e4869f0c3e13d40c982031059037e06f83a314f90dd6195821a81e303c41fd432d84ea07c20ecc48d0a0e0762164c1c508ea0f0450689730926048425740258392009215fc25304b60cac51640d38d46290c26c8976803f0c5445380d3078214e400f421d8a7613b2073c02701cd009610e8967004908ce2c882328533124c2614213885e084a08fc54f10e5039e00d80e681a70ecc06941198232047a135c4e30a19080e21c81ad0405087e3a684f50c0107ee59c8b3f073e2d1a023c29705ee0cb40e084cb008e07ec316421d92ce101205ec093053102be29381c1017a02bc17b8481052e0874023c04d008e09ac10d41fb852e120417b8125043902be05e8527001a087c05781fa84c3158c29c84d283f707ec0e08315065a1c2c15682910c5a026412cc25b04c20962148c3d707260986148823a83f702140e08315042a0e4c1fc40af8a4e087c05e856903f602ba10ec1c102ca1bd413041fb810a0c5419883750856158c18a81c1114e02042a281fb042a0afc0b2801f017e0872057c527062a0704042821f010200342b4808f070a0afc164810304da1694057826e870b0c541bac70b0a6a164c18342bf8a760afc28e42618e16070410d80a71702223c05a8262843b14f426f84d283fb256c14440bd817a09ea0a9c37706ea1dda05ec527038200342b486ed0a8a023c10f8081017a0cb4385812504c2102410e816506fa07f422e80ad02a605a205ec1fb010211cc18a81c10ad2229c2a280bd0736049415f80bf08ba10ac296843683f7070437a81fb02c902f604081c106fa0e1422480bc8a5b078c4db421f843e149e522872c815f1a3c19280af1249149618b89c287ff0aac2b282ef03de0b9c2a2813f0f260ffa039c073002114860e380550595147610984ec8a2f06d41ff82ca89db0ab40da80b3081113761e2896e89b70a5c3d841d38b0a094a0dfc4f71189009609180251476074c0df43038a060c0a268c51d1061132e17b830f0a8a070414b870b04c2094a1fcc26d0b4a15e4137854f07c60434290891487c715bc365869f050e177c3fc825a871b23ec27b893086bf00343d8431b90721354296898b07f10ae61508844843f00340c94203848a0ae441f41b986be087a0a1c5370996105a055c11f038e06e4055411f862e195c165811f081102ae18b814308120b12047c5691072135418d80ab000a080c28b854f0a4a23842eb8b770a72124c1b8808f020606d431f88e484070c6c2b480050156004c41c84d509b621ec26888e10bae2ddc29c849306e2023c5b18103036a1a7c276891281570c6c26a8203071a1bb41f181c501560f621f1c3e3071b0c6c26d84dd1282080c26a84d1038a0f641c1802084070c6c26a85250a4e1bb410188e5038a0f641b8854d0f5a0e3414382971186145c2a786ca871b0c641c6454d8a2e0a8429744c7898e094a293c5250636135426e84db128220bc0e283d906e2149a297c1131165149e009887b0a9e244c2b7869f022a25b43c7438d8726096c04a838c8a4b0f8c268c4db0636134228bc01310ad144e06a8256837f06fc1fc450d892227c2285c381055a06d226fcc03002111e62a18478890f029c10f43af875e121c54383ab15190d2e4e88a7b07522cf218dc31b001a0d2c0d6831b00262d7c255c50b0fa621fa1a5c34b06350e5e115873a86370e5c18d801310ea135c45842678a9e099a1cbc4ab1291099e1508878830b) (q (ReplayFast.packedGroup 6 0x766436887e82cb11b40b241438ab20762013c01b004d0316012860c804f009c062413d862604f2022c35f0043008402285690b2609ec3d883190cc6050c1e781298cb20042010c0210a9600940c281eb09ee04a20f5c343103a27fc3bd410d8a6e043451d404589b601120e4c0110cc501160e4804506261ec4129825b05e2029c0f1c6f5043501160e487b10622094c12d86f5008a0bc410d40cd86320a5c06641c98392213c43f41c9811e1ec400f8177044e153c2b6869f0c56207418284cc81230a5c04841138226146c288856a82531f0c45b89ff0f21049e1b38085971e19aa00ac363002a0862027c203009d015623b82dc804b0154012808507090156012808500aa200206fcb3f1672037c0fd410783ee078c5c040f58c260d9c24d4055800e0154042801e81df0ecc3ba40558e5a0724003812705de0aac16387b101a601541e0852b020e07ac19982e501de1d3a02ac72d0392049c17782c70f62034c02a82ab0cae04a4077800701ea128c4f589d30cbe241207ac72d0392049c17782c70f62034c02a82ab0cae04a407a8371020613c42c080130a8a14f42a3856b0d3e04541a541e393a60b8a083c2ab0cae0aac1718007058e1a8417381070435070645884fd0fb9049e003801e8197259452c40258196009417d8007003e23744ab8885064a057c36381198d72172419e40cb948a001c00f802505f617f2056c4fd100d02ae37a81fc81471dc41bc8772804b009410080a2804b001c0128315024d028e01283150e59021e39983f0804b04640038261005e04640558087004a0a64396402991b211fa012c119015600bc0438029070a0092043c1c1052100a60438029015a117424b80a28053001c08c80870156007c27283f7148a1bb42c9833100520d9400880ca8053139424b83990052279c22c402989ca00740168029078a116420e8205086d06ae29d8316804b009427440ab851e001c00f89fa8147139435640878232001c13081190442021c0d5803f09ca157405585211316080401680a301021cb2055c03f08ee27e41f680ab080e125c4b741ab800e0cc40438011023208842c980ca810f088408c8007010e02ac00f840b0a2a00fc14181e309ca15740d541e3800e0cc41fb8593019614d40f182370422195a110c221051f08040c9426192d602aa110c11904420704292845e844300fc52287ea843b07dc161420b803a00bc0438347079906c62aa858d03621ad206bc0d704a5071e0228374837b218c4268321064a20ea0d5c49709b905ee112832d0441003e0078756824f007c4004119800e064206ec55d079502f606e825a815f0afc23e4075921213ec4a3400f89fa1e32003c2f7000e0c3c1cb4007815e003c17b8767143e001c22f82f3041615f418782d8800f02bc17c8567001e0bdc3b38545000e117c2c8807502f60d12057c891017a003c17b830f0156070414b802f0a4a02ba05ec72d0402003c17b872d0232117a057c12708bd003e17b8161001d011e2bf857b002223041be400f808e080417b8047015e1cb418786f10382182405e800e808f011c0428047061e13c4396412589d20b0a023c45f015e0bdc1878891037a011c09281c909d2101414e8b7b0735049618782f7112206f417c842b0356034c29c821d0dda13a41b7840505be05a2023c0af05ee224418781bd12aa011c137847317ce0fca057c2f705f20c3c0928a1f0556159c057845705e60a4c4d641b5807e071a057c125061e13c405784e9024a001c18784f1083206d437640af861e13c450f82f907fe02bc39a412585ee049417c8457083208040f94125824a117a0dac43502d1049617b8125052a06d4130828f039210641f1428f8356088415681f084c3224414784e8836b10640da8261148a0e2c1cd426188320bdc27181f387160fe20dac891024a0bdc17c830f036a08e415782ad0a2e007413081f30416104a130c30f05ee10641658449059e0fe20e3c3031691049622f82f705f204941e48b9508d20c3c16581c711220b14204826103f207b428a80ac84c30c3c1628261031e1452092c2f7024a0ab4160821b0902063c0f84481824a0bdc16082250832138c37684490399049608e812511220bdc17c8bdf08f211a62748404886f158c05f84d2886b1124504441d886a10741d183ad169d10d65a68a81074e2d2a217c653086a00c2216c02d07210e5e074839685f3016c22e859105f20c3c22d847502460b1429a86aa878b10641e286be883b2a0c1cf8a84880b063c0ee43b387661e2a201c14715d10fe60e686ec87c70b0c3764303860623ca1d9c4150ef50ebe1d784b709722d021d7cb0f096a2c52093c5910ff6049a1cdc1690dd90e5e2cd82ca870b0804396437d87e60f321a5c44312f1063e05a818e867f02d45054337806e00d4000431f844604041ad4169875e05a2093c12706b50b6616c835a86130c7c180839f06110b0e1a58336839b0734161898914f506f6224837d03790a3e18783c903920a3c382433b8706106219bca7d168e0e9c59f43178a720dba0dac539092e12640da82c4860719fc47b42ed882a2422161c899073e29da15fc0c1066d0a4e16182c500a62df2147c4a70a1606aa137cb950d7d050e2bd84710d2504ee20b8401091d027652183830285013e4bb8a43070611cc4f1872b009e005c09d809d016e) (ReplayFast.packedGroup 6 0xbc00d804c805f019c017848f08aa09942b38543088e16240218a1105d6037e1a0805d88ae164a021c543005e019c22a8447091e115c13285890dea074c0e78592805f115413280bd08920b34226824b0602090c021805d01be00bc1ae825902c60adc12088d501da176c2588199033609c437a82a681bf05842bd8c0b04520042030c067085600240a481c500c20ae4357845713f50186004826500c2115c223869305e2164a030c0670012123c24a82650856071406f838900c20ee4026c04d04b1018622b858308e601844fd40df80ce10ac0048149091e124c13281c5106604ec09f8249017a115c06f81ff07b2008415f8449046e106402f879481bf07140f140858936021400d82208133001406f40678562019c078826508560264059805304b103c603385390be2064a04fc00509d206d2033c09f0a6a019c3318190813f14d41328067060e0bc4331818f04c60a44344406784ca019c200884306b225aa033c583055614d4132854301e20d4c04f8067031e098c147409f8a6a160c2a180f1068a0d4c22b8339013e09940b381950426278c22a82e10dea074c12b8137030e07e40028268832b027c2a185830a6a03c41a9834504ca05e412b86f508aa0b82078c265032206540bc80f0832b160c0c8826504260ed409b80f1832a038405a8316813f160c15982b10a6a159c132842b0a860d5c4b580310596064412c8267013e03c41da42cb86ae160c29a856704ca10ac2a1819105960cbc10983b5040e04dc12b833f03290cbe224853913cd0b2e158820d0566103423581c5041e0e6a05ec0a7017a2e020e7c1cf05950cb62a08277094a0d3a18bc26304ad0c562fe89fb008e2002187c0b50eb501461c8805104b50c2e27d8910818b015c062418d86ae0642078c0f102e6063217fc02505fd00ae22b82c0804f00ac013410785ca20d2024c049020d05ae085816a860b004c2b84303848a043c17dc1ad020617fc15c4061838a018402242f985e207bc25042f7828e29f2078c17301e10bbe351804485db277c22542e78aa22572116c3af045905262a08148842f011c10b42e5811e25f441440a99062143c02380a8844f11dc18c809b044e0f5a16fca0f14fd031e063898685bb0ec402742998a822daa127cc2306b5089e0c182270dbd08ce15185710d7a08cc3544217838a0112071c2990a020ff2030c2650a8200240e2806107b223842c483eb04b101860048265060e139c22f401580c201fc00a40098a6215ec2c0800d038a175c01f83c101c6004400481d184b6085c10a816081c7024432c40478da2236404d854101c6164c5b68c4b18a2011a071c6d111b2038c273829903a1038e44580e305a1074623b80bb03a21b4446c824f07a20b720e8c4e703a10b7636888d9013611dc18c854102ba10ec0c1847f18a203cc2af83ef01c214f4252839285a3107c4454233835a172421c41c7821608cc4364177894e0e2a096c44902590416442810510e904ce230847a819b00340bb85b3052e071406681c681ff06b4099404f809e03fc04788f4809f23dc376804f1186001c40c80ff11ea168c34f861f05ba06b416842dd809e230c003881901fe23d42a48045112e1b14081897711ca0efc3ba404f81fe23d42d1869f0c3e1bb40128819009e0b461228896809f0ce407f88f50b461aa42e4804f0f5a06b40228897065e18ec113823f07ae1fa2027c2dd01fe23d402781fb11c613ec27f88ed038a1fa2027ca3711da059c07f88f5011e0b4402781031102225a168c0ff11ea023c08988e481ff03fc3ba42ad8aba0ab207fc2dd01fe225a146c55505a226f45de416f85420c944d040ff854614fc07f88c30b220b7c47281111166214408788e90c4604f42d483e10f5a1fa4146816f07b6238a16fc2a311ee0b7c22b885711ce0ca425440ff91ee0a8c19089a1022203fc47242d582220b5415dc61f022a0aea16fc6ed11ee0cd42c888c301ff03fc22b88e681ff285c07f42dd804a206216cc10b14010aee15d851f11b50b3e0cb88a4859714ac29c89ed13d5035606a87f6858f006421642c5816a31f2160c02905270a4c049402180420afe1c183d8857325dc01042938262117203ac1fb00e909a61668b3316462b541348afc812711742c8845b14360bc42b081e70ff600fc396831101260a4a157cc010d42095a156c4e1076d0a7663189e6852b164c3314293831e2fdc11d828e85230c441a6828e83a3238401881d107f9078600d81d1013207820adc49502b50a3e28984c6851b15ec23786f08493159c1244283838a05dc37a84a0821b128c08641bf837e235a13bc37f070e1002119c5f502dd021e043841881270c4414b823301221bc461180930bf1092615989f680cf019c109412188ea04841248a3a84c314643234237927a0bb447a42218352035a10cc05303a9055e0ab86f513d108164ec86f505c5079e01582b103ce1c3a0f1c1e304a5025e23b80970bf508060a6801e836f06dc0e184ad051905360128105811e15c434f84f50c5607ac100847704f6150c3ff809b062620c41028183029a04141a988a5044e0c2c45b42058206026c41883df0905080e2948522840312740c941eb811e07ac24e827683d713d401288310b461a7c30f81ea83fb0a8c15c41fb808a064a0a9c7790efa0dcc3b940a382a6028a0f5c7910f86)))) (q (q (ReplayFast.packedGroup 6 0x9410f408b812e075203fc07f0fb900061b482190001021e2b48509020d01464678050810b05342b482e5020a1efc08f878c810715a425581068043008408682ee80ff13e445b4049809213aa03ec895121901ee27a893080f301144ba809d05dd01d608882ba80e7158c495406780ce0bcc44d85910d120a5c05380730202069c0fb825480e7036c4d9406785e6226c2c88311052e077418f81e50445012e08182268093012c0248571011e0122030c025020d012e38680250d3e18ac19382e50093012c0248190809701240254055822205ba026c111121d012e02586e109f21ce2025c31900960abc03f807900aa013456140558096022c03d807900fa2ac46008ab3009b1c443a583210e19012e04d871909ee1ce2024c04b00921d1c012804d00aa1bac03f807b08ca19d433c85eb0b8e0c9c3fd873700c21bfc22b86fc80c310a422786fa80ab01ec03f807d0d0e10fc33b83710b4e015441884f50dde1ba430c86b10e6d015603f807b0d0e19e42e386750cd2263419386c2809b1b9c364804d0e3e115c38d81110e061a6c193404d8d921b9c2c8807b00fa013438d87130e060c9c31e862f0c6218cc0d68baf0b3a16a4087816b02061b6402a89770e5213d4393405588ea01fc03c8717082a0f741b88a1b0a660ee2026c4230e05012e024872f0e4a012c390842900f601fc0128467105219e42e383271159012e00384571052243c36681110cc101263a385910a7e15ec3a5870d00921be4012804b0e3a115c149404b80f601e43758327027a18cc0b686dc809301ec03e82a506520c3431785c7175e1ae41548723000e115c375871d0d6e1b52016c54308bd007600d842b08ae00b451d83610092007423a8265005a060c04d801b0096033400e847504ca00b40c1809b0325012e025801d08ea09940168183085628ec00d8bff06ae00340ed81c88097007423a8265005a060c04d842b1476006c0b28917009601345ff835703910136025801d08ea099401681830136006c0668475005a10ac00e82650306026c51d836108ae1064092809e80930bfc0b08048805b006c026802d0661013602a802d809a0074132842b0242048c08d802d00ce0a5c03040678dc602fa016c475089200740c5805d0832099421581210b36046c22b86e3005a019c20b839a80cf1b8c22480670dda11d4224818b00ba10642cd8457005a05a2033c04d0246046c22b842b04ca0074090801b0a86056c5d38031056a24b401640618036099421585430ac608e415a81a3097d017604d808707dd0156224859b08ae006c17f801f07ee2cbc53a804f07462cc2026c01b089215ec29880af002225c414e8054805b0b24274401d82e210ac51d804d0702084c00e802d0096001c00d854300c20174026842b147600741c0804b08ae006c274818b02e60a5c12a832b0e6101762158a3b009a0e04109801d005a012c00384570036050403380e900b9019e2a1806181ba2f74231405d883213a400286ed019601740a689b10d4e170c49c89c711fd017620c823715222be40a38794809b012c2158a3b009a0a5c02e838f038a05cc1aa405d809a10ac12e8a3a809b012c14b804b08561a5c04d808304ca00bc018815d04ca026c01788a5031608ec37280c105a1012e00d801f08ae0bfc19883f71442012622b8294805f1d0412d401b8036018422b80670ace10ac2a1802f00860124025812714760bc4274804c80970bc407481608093006c024820f005e006c030845700ce159c215854300ba049c002804a80bb012402184750036018403385670856150c51d896b188623640bc81b7040e01741b5836d059e082a02ec20d137201ca024c043005e006c03080670ace10ac2a18049091e2e3c0938745147626e402e859b11b201ce174816907a90176030802f08ae13a2026c099013d010e0218190809301240b04043805e001c02182f1170a0582021c01b00c2019c2b3842b0a86123c09380fb0085012e515820d0461010e00d826508560ee44a28583008500be00d81c300ce00bc2a1856700960994183804d03de04fc175847301be0922026c02f009611cc03380bb08f1012e030819280870bc414b80d5049d00be00d8043189a15ec2988567016e200c0b0802f05ae01ca021c57f0a62159c21583b9189a02dc503816103ea00be10784ce803700bc17c801b0086115c4a281fb13f5010e22282650086012c12d80a70371012e13280610a86012c05381db00ba02942c4404b808600bc25d827302ad010e00d806104ca10ac021857f0772074402581db0251012e14b825b014e076c0b083490021010e01782650036018422b88330086094c03a8067091e13042b3842b0a86251405980c9042a0922021c265106600bc033848f098210ac2a181df00c2115c00d804308f202cc03a40438ace04fc4ec82ea805f018422b84e900c21bb4017801b128a10ac2a185670086084c0308067091e126c0d484bb07ce0f5c1328307016602f40c682c28087006c0308457008500be1328067003601842b3842b0a86012c51d83b90afe1bb42478085005e00741628a0b01ad012e00d806108ae019c0258043800a010a025c5670a8603d4247404384ca10ac2bf82310772012c05e402f80c2019c2b38543091e03d4033848f003601842b382650856150c51d8169017a0074042401b84ca) (q (ReplayFast.packedGroup 6 0x1644008400b800e1644005808280bb1fec003405b80b600c422d405b800e00942af898f0a1d013e52a80af15a1013602688288097001c29488aa808b04cc02e40318062006c02d4031800e0bf4018403f807e0b7407880f9150d00fe01f8a8b009e2a3a01fc0f5015e2d52018c00708ea0c4c2c8803104060eda018c0070b2215dc50d803108ea14cc1dc818b020500c60038475062604bc01885770316008c0b04031800e11d41898591040622aa017c0a1002629e2002c005002702840098b3e800b29f453c80050141007600e86f08043044405b401f800e00c43584017800e1574270892a80270b7459e400989ca001e003801b08b9001e010801700c2004c03f8045000e05440314007805e09940048007003a164c3494007805e01e40048025020e004c03f80450182024400f800700c6078450281510c3a2d9401f858b019900fe06b8491007e021c13b807b0355001e0098025020e16cc044804b000d02460318013012201140128107012a2162069c31301b60052068c0af08062b42050c0a1014a03e453d40a181f629f2049c05314ee02bc59a4053809e03d453c404381422b3a01fc0d70291006e22b801708ae006c35780208037010c01f838301a6014c52184c9023a115c08480070036034201fc0d30212127c021838308ae10ac108820f02c20524066803f012607e408082de8087115c02181c501a7042422b801b0216034c00380d181b2034404481070097012c0e3807e81b3115c0c88b7b01b216cc017410b88ae0082084c4570025006e22b801b005d041659b8a7b013e2cf2081ca0702c1040659d809f1681028e05181528143295404f8ad0811f2afc5928247160900c601887fb032100c600684750aba0e0c1c083891072135435d892b13160c6c0188449011e03f405085850301023e047857d030100160808017070600140068042800b040419d80048203115c4f040fb815e2d1a027c39f009d03e61d2804e81eb0eb4027406d80da013a035c06b009d03c61d5804e81db0e8402740df872a013a03dc3c700f5036e238807a81af10cc03d40d58af601ea054c0a90309034623989e4814712740514007800e1e52066c007129903060038748812b001c1404093800e057a048c007124501fe00387c480f3001c4ab4063800e22f2025c0071109011600389188087001c3f6402f800e2002010c00713f5007e0038950802f001c2fe4013862a001e031801f00260c1434f861f000e01e2009c063060a001c04880450381001e13d8013000e010c50a4013804213e400b807f000e0c1434f862b0c3e018c012802f0126004c409804b0fc1004e00b80930e5a01fc0038013004a08cc1724093802e00bc4584021802e00bc4a1401780fe09ec0038013004a00841c181ad0376072c00b8103057a0b9203fc193042e1ec203cc27b004a15a403c4063800e0c1434f861f012609ec012856900fe018c3964093800e025413d801b0182070c178827b0036024c5c1816081830bc41888297012614a429a825303ce081204ac2f105050246017894880f301fc031c303020d0116017817f11a5008603c804503122104010405d873a01ea017c201060a13d435385c3090a24ea00bc47313f2005a008c0cd00f5002e0058313052e094c37a825b012a0e4c2be802f00220d6c13e8411051500be005829707260584008c57b069225c4008400b8afa0c4c017820903ee210c106835b03160244108814f001500be0b0857b038a0d24008804f005e018c0ed8308805f0a5c18980110af600bc12b81970dca0304218805d0799031629a83231405012e122810f035a012a016c02d01890336016813c813b00b42174099805a03e2047c02d0989021e016841a810b00b411a4083805a2db2024c02d02f9011e01689ba808300b41284015805a1622003c015004a001c0d681c5010500560038045002a010417782bf14860432020c007008a00540238025010d00560038045002a023c2b48025020e027404c8844802b009400a8569020e1ed4430811f0f0100560128007011e01141e985ff10fa15ac352859f0d3e1a2c2b4810702261f0c3d287c10f8e1b6c15086550d9e12340a1850302b206bc0208109097a21a40cc8427084a012400a861109f2199c279401d88de01ea003c01f0e5a00740038084803b15a422f801d08b901ce02780730832087203ec1cd009d01ee03d892900fa03343fa80470719033611e880480bb11dc0c5805c81970ddc02740bf863a0f0a04ec08f147a25da03ec025104e22a403e88cd0f7a24d419083f50f0d01f6493807d013a24cc2108304813b01f42c880bf013a0cd402788a90f7a243413f8928819301d433e409d88ae11ea03ec09d00fa24cc0f5892880fb027449980bf10d61ef4047809900f902fe0128826813b027422b855f004a1e1c41380bf131e24a205fc04f10d624341508377132d027648e8935004a0274404875d026a067c407409d813a02fc3c3810b0f4606843d340bf817e1d845db861d16ca097c3b440bf8aa6013c06487a3026a2edc30e866f08a20e5405f40c981a2121433e861f021e20f204ec02510521ee44338785054221b430e8621013a22b205fc7fb0f7502de0a580750bc502ce27a81b2815f0e9c02740a58752013a04fc3a3009d00b629f802c813b154c19482d28133195417d86ce812f) (ReplayFast.packedGroup 6 0x19c0028491174e002c19d845a8017005403380050016005c0fb802e800b005400581c500ce007c0028013061e0062009c0a1001e014c009808e800b007c003844d08b6005400581c500ce02d40ee8099001e0014049401f800e113400589951005002e00a80670bfe23c40114007802a001c030800b0bfe00fa00cc09903b9002e00a81c500f6001e00a8067001612445d385ff01ba001c135801f089224ac04a8aed15aa07dc17b4007802a002c2ff81bb00ce001c24882ed0b0a160c2be845b002220e4039809d011203cc07e807080170094005891f0036253c3c7891310f60154417400b8056249400a80670036018c013803d010a160c2c280bb01120064018803f0096016c005805880b7088c03f822c80972e040fb8519045900fe00a80670036009c011c3d9088205ec0f880b5004500c600a8067038a02f40bd402b8aa200ac0128015003600c43b18861101a0b544384031864a00c4012858f105100c6033804a80570054033802510ca20940158503124100ae150832512b2030c07f81b0802b005402480150056227c3b14015802a21c400a8087090a19f408a802510c2203443a80cb12d9005600a802b0aaa0c942c78096802b0054008805b09fa00c427d803f00b9021e00d801480a310640f9402b80561e5c0438051110d021e4a48085124a0044056803f803600fa042c93f083226fc007403f807e11dc04d846b00160fcc4418a4b058e0d8421881f100d7021c10d405181be04d4574402b807e1e3c015803f00a2006c48f887b033a22d2028c03f12260094028893705aa20aa028c025019620bc08882d511660a84437404b85420c944d2896101fe0a3201fc1930012004401f804b011a02ac04388a4809711ac00488fd010a2e04045804b00d609d4144403f8022028c2078051007e021605a8021010a022a01fc40f0012009401f8a4b144e008c220808b03da021201fc40f01ba002401e80b1014e00fa045c009004a088c11281e90115014606e8009007a16141f7888b06ca021c02840a388d6003a04cc0e50095025e2ab893a812b1064077800e81232ce459a80a514ed023e59a802314f1009e03381bb004d023606e80091315022603380e28017002c621408780160382042c00b16f1001e156800680ff002c130407b801606fa03cc00b0b4901de00581bc80e3002c1da406d8bde001a035c00b0c8d01962b0800680c7157c00340618016232a02fc00b118d017600588c480b7002c469404b80160a7a024c00b0ed9011e0058852808b15dc003403d876e001a018c00b0fc900ae00588de805315d40034015801600a2007c00b0322001c018803d09ce00c40158015166e028c1f7800e807b2cdc5a380ed167900c600a803115a60d8453d8037000e0d8453d8167145200ac023857509ce0e2c1e98049018e2afa00ac03100360114003800b007a2cf400d843d00622b4c0158445009615d42b9836114f600dc0c8816700ba037c3c4876b002a2bec07581170ba201c42ec80770b6e016c575829b017e055202dc00b032225ac62188d9145200ac012805a80bb002c0c8896b02ce310c46c8ad3006e006c21e8025005628a400a8afb01d6045c2e880710bb216dc09c8aeb00b716541a88099164a0c640d288111609005651481750029012e59e801b01422654011403d807a0024023cb3d06c2028201ec01b008a00c60128a29167a00c4016859b00f900b6096802d01ed00c62cd80a080570094514802114f600ac02f8105025a03dc009802d800e15cc25180468057001c005802b188623641fd8abf01c22c9400d801102ce157c0108a7b00d601b45148453020a004c2ba803107160f4c041808d005a02142e085bd160a023c59085d513ba066c059822e8063001c0108a7b09ce004a015c00714520514015845a8043002c1dd401d85ea001a008c1910017001c17e8007002200c402e800b00b600942c8812b1326139c03280210f6a1efc3e087a50f8e13f4065855109160a843cc89a3159e13bc1c584250039008600385910062264c273801100b6012c3c68911127221d401e82a1004203d4297404b806212cc06584f50f2200c4012800b00ca110c33685c500b600440ec403d80b603242444011800e04c40088279116100460038025001600c4095806100c62b4c09880111346016c08786230bce16fc01e8079159e110c27e838b009600743f940798062032c07a814b0f0100f602d803112221e3401e807581ea0082031c007026200c4005809680c3002c137404d96062c0404f8a668097016c01882d90f01004602d802500621ea43df87b50546032c03288b2801700c4025806300c22284025801100c600c4030800b11f20c2c09880068017001c2b080310626164400589150fe613f41158911018a0a62025c8ad0f16001c02d8031121e1644010804d00950186003805b0b22044401082db0097000c069401180c21e5c03080310022246c02d804b0222032c459404b85460a844244011800e018402584e7000e00c402d859110ee24444cc801080c3012c018806300ce0184488805b00ea19f4242893880c3018c018805b09fa01840fe8079009a21441de886080f31f7427d800b1139019e273800680c7001c02584e704d9012e003804b0626019c09784770f61013602d802500620134142890e804f039c0134061800e))) (q (ReplayFast.packedGroup 4 0x44448d8087000e0014088805f0012218408c8bbc8013021c0038005022201da002c005004a001e0548010800b001c0028003008d001e0038743000a000c4224007800a000c4434005810e001402f82a111660dc403d806d00f100160b7808712362edc31185c30c3a2d9415088b3000a0fa449f400580ea1222000c0450001000e00e8001800a00040f780090042291c60e800500ca09341714001800203a400880010016006c235807d005e000c25382c68007009403e802f02ee129c02b8a4b01020752000c021000211ac0174001804205840128001005a001a000c001004229540148a6702c2002c00d802500ce004402880830006003c0ff80b914e229bc11f87c9122604443aa400f804201aa001c0210002000c10d807f05bd000e000802114ce002c00d802503fe29c405c8a6f047e1d5c3f981110f95000600180690016009400a80370002003c017807d005a013a000c005006a00ec01c80370066000c00d8025083200041f383e5066e2ad405d899d065a03da000c00300d2006c012809100860134009802900ce26741bd80410001005600a80af01450056005845508d60014574800300d211341668025001e00bc03e80cf005a2b44068806e80272aec04f8abc8017001409980d50581001e235807c800b183c003844d002a) (q (ReplayFast.packedGroup 1 0xe0028797004a1d74004800700061d8c00681c505420c943c78c4905ce06c414381d7090e0d52004c0050091001e1368005804a000c0438005000e) (ReplayFast.packedGroup 0 0x400180050a09))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22241 : (runProg 6 (evenMask 217) (s22241,get4 s22241 0) p22241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u79 := (R u111 (R u80 (R u71 Z740 71) 80) 111)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u108 (R u80 Z2487 80) 108) 111)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s22241 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5308 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1004 84),Z6452,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u7 Z1996 7),Z3498⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5504 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z6848,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R u111 (R Z2453 u79 79) 111) u127 127),Z3762⟩,⟨⟨Z436,(R (R Z5744 u56 56) u120 120),Z436,Z436⟩,⟨Z1458,(R Z7523 u28 28),Z1458,Z1458⟩,Z2825,(R Z4390 u93 93)⟩,⟨⟨Z696,Z6032,Z696,Z696⟩,Z1746,(R u126 Z3199 126),(R (R (R Z4865 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5379 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1020 84),(R Z6536 u28 28),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3566⟩,⟨⟨Z296,(R (R (R Z5548 u56 56) u93 93) u120 120),Z296,Z296⟩,⟨(R u57 Z1239 57),Z6892,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2576,Z3860⟩,⟨⟨Z484,(R (R (R Z5811 u56 56) u117 117) u120 120),Z484,Z484⟩,⟨Z1557,(R Z7647 u28 28),Z1557,Z1557⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4595 u112 112)⟩,⟨⟨(R u65 Z843 65),Z6128,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1821,Z3324,Z4950⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5426 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,(R Z6648 u99 99),Z1079,Z1079⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3618⟩,⟨⟨(R u71 Z332 71),(R (R Z5586 u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1322,(R Z6999 u28 28),Z1322,Z1322⟩,Z2643,(R Z3990 u76 76)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5854 u56 56) u120 120),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1633,(R (R Z7753 u28 28) u99 99),Z1633,Z1633⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u84 Z901 84),Z6232,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1895,Z3375,(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5470 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z6759,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2295,Z3690⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5652 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1388,(R Z7208 u99 99),Z1388,Z1388⟩,Z2694,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5968,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,(R u1 Z1666 1),(R u121 Z3048 121),(R Z4805 u76 76)⟩,⟨⟨(R Z942 u20 20),(R Z6364 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1954,Z3428,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5319,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1008 84),(R Z6468 u99 99),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u111 (R u71 Z2018 71) 111),Z3505⟩,⟨⟨Z247,(R Z5508 u127 127),Z247,Z247⟩,⟨(R Z1203 u20 20),Z6858,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z3799⟩,⟨⟨Z450,(R (R Z5750 u56 56) u120 120),Z450,Z450⟩,⟨(R (R Z1471 u30 30) u61 61),Z7541,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2839,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u7 Z722 7),Z6052,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1758,(R u126 (R Z3210 u118 118) 126),(R (R Z4884 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5400 u56 56) u112 112) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R Z6552 u28 28),Z1025,Z1025⟩,(R u57 Z2095 57),Z3575⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1254 57),Z6896,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2607 u118 118),Z3864⟩,⟨⟨(R Z488 u76 76),(R (R Z5825 u56 56) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1566,Z7707,Z1566,Z1566⟩,(R u121 Z2954 121),(R Z4635 u117 117)⟩,⟨⟨(R u65 Z854 65),Z6148,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1828,Z3328,(R (R (R Z4976 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5430 u93 93) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z6672,Z1103,Z1103⟩,(R u108 Z2177 108),Z3642⟩,⟨⟨(R u7 Z337 7),(R Z5616 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1339,Z7090,Z1339,Z1339⟩,(R Z2660 u99 99),(R Z4019 u76 76)⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z5861 u56 56) u120 120) u127 127),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u80 Z1638 80),(R Z7768 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u57 Z3019 57),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R u84 Z905 84),Z6252,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1919,Z3385,Z5203⟩⟩,⟨⟨⟨Z141,Z5483,Z141,Z141⟩,⟨(R u7 Z1143 7),(R Z6808 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u111 Z2336 111),Z3710⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R (R Z7250 u28 28) u99 99),Z1392,Z1392⟩,(R (R Z2713 u100 100) u120 120),Z4291⟩,⟨⟨Z657,Z5988,Z657,Z657⟩,(R u65 Z1695 65),Z3071,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120)⟩,⟨⟨(R u84 Z947 84),Z6384,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1965,Z3441,(R (R (R Z5255 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5336 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1012 84),Z6492,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2031,Z3521⟩,⟨⟨Z287,(R (R (R Z5518 u56 56) u93 93) u120 120),Z287,Z287⟩,⟨(R u84 Z1209 84),Z6876,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 Z2535 121),Z3821⟩,⟨⟨Z456,(R (R Z5776 u56 56) u120 120),Z456,Z456⟩,⟨(R u126 Z1541 126),(R Z7592 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R (R u80 (R (R Z807 u76 76) u79 79) 80) u112 112),Z6068,(R (R u80 (R (R Z807 u76 76) u79 79) 80) u112 112),(R (R u80 (R (R Z807 u76 76) u79 79) 80) u112 112)⟩,(R Z1762 u100 100),(R u126 Z3303 126),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1047,Z6580,Z1047,Z1047⟩,(R u121 Z2119 121),Z3594⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),Z6920,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2612 u118 118),Z3880⟩,⟨⟨Z499,(R (R (R Z5832 u56 56) u117 117) u120 120),Z499,Z499⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z7734 u28 28) u99 99),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u121 Z2958 121),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R Z885 u20 20),Z6188,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1837,Z3351,Z5015⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5439 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,Z6713,Z1119,Z1119⟩,(R (R Z2214 u44 44) u47 47),Z3651⟩,⟨⟨(R u7 Z344 7),(R Z5639 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R (R Z7130 u28 28) u99 99),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2664 u99 99),(R Z4030 u76 76)⟩,⟨⟨Z609,(R (R (R Z5869 u56 56) u117 117) u120 120),Z609,Z609⟩,⟨(R u80 Z1642 80),(R Z7780 u99 99),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u57 Z3029 57),(R (R (R Z4748 u56 56) u76 76) u120 120)⟩,⟨⟨Z909,(R Z6268 u99 99),Z909,Z909⟩,(R Z1923 u117 117),Z3412,(R Z5218 u117 117)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5491 u56 56) u112 112) u120 120),Z163,Z163⟩,⟨(R u7 Z1149 7),(R Z6829 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2384 126),Z3719⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1425 84),Z7267,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2735,(R Z4342 u112 112)⟩,⟨⟨(R u80 Z679 80),Z6000,(R u80 Z679 80),(R u80 Z679 80)⟩,Z1712,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4839 u76 76) u100 100)⟩,⟨⟨Z969,(R Z6412 u28 28),Z969,Z969⟩,(R Z1975 u118 118),Z3447,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1016 84),Z6512,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3550⟩,⟨⟨Z292,(R Z5537 u93 93),Z292,Z292⟩,⟨(R u84 Z1220 84),Z6888,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 Z2548 121),Z3840⟩,⟨⟨Z472,(R (R Z5786 u56 56) u120 120),Z472,Z472⟩,⟨(R u126 Z1546 126),Z7607,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4543 u56 56) u120 120)⟩,⟨⟨(R u1 Z814 1),Z6100,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1788,Z3319,(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5420 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z6604 u99 99),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u121 Z2126 121),Z3613⟩,⟨⟨(R u71 Z325 71),(R (R Z5582 u93 93) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6982 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2623,Z3886⟩,⟨⟨Z515,(R (R (R Z5840 u56 56) u112 112) u120 120),Z515,Z515⟩,⟨Z1606,(R Z7746 u28 28),Z1606,Z1606⟩,(R u121 Z2962 121),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨(R u84 Z892 84),Z6202,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1885,Z3357,(R Z5029 u112 112)⟩⟩,⟨⟨⟨Z88,Z5459,Z88,Z88⟩,⟨(R Z1127 u118 118),Z6746,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R u108 (R Z2289 u100 100) 108) u112 112),Z3668⟩,⟨⟨(R u71 Z364 71),(R Z5648 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,(R Z7153 u99 99),Z1373,Z1373⟩,Z2669,Z4091⟩,⟨⟨Z623,Z5956,Z623,Z623⟩,⟨(R u80 Z1652 80),(R Z7825 u99 99),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u57 Z3033 57),(R Z4793 u76 76)⟩,⟨⟨Z935,Z6292,Z935,Z935⟩,Z1928,Z3422,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5499 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z6841 u28 28) u99 99),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R u111 (R Z2449 u79 79) 111) u112 112),Z3741⟩,⟨⟨(R u65 Z427 65),(R (R Z5714 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1433,Z7285,Z1433,Z1433⟩,(R u62 (R u54 Z2781 54) 62),(R (R Z4359 u56 56) u120 120)⟩,⟨⟨(R u80 Z689 80),Z6012,(R u80 Z689 80),(R u80 Z689 80)⟩,Z1729,Z3119,(R Z4853 u76 76)⟩,⟨⟨(R u84 Z1000 84),Z6428,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u7 Z1984 7),Z3488,(R Z5299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5309 u117 117) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1005 84),(R Z6456 u28 28),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u71 Z2007 71),Z3500⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5505 u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z6849 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z3763⟩,⟨⟨Z440,(R Z5746 u127 127),Z440,Z440⟩,⟨Z1461,(R (R Z7524 u28 28) u99 99),Z1461,Z1461⟩,Z2836,(R Z4391 u93 93)⟩,⟨⟨Z703,Z6036,Z703,Z703⟩,Z1755,(R u126 Z3202 126),(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1021 84),(R (R Z6544 u28 28) u99 99),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u57 Z2086 57),Z3569⟩,⟨⟨(R u7 Z304 7),(R (R Z5550 u93 93) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),Z6893,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2589,Z3861⟩,⟨⟨Z485,(R (R Z5814 u56 56) u120 120),Z485,Z485⟩,⟨Z1559,(R Z7650 u28 28),Z1559,Z1559⟩,(R u121 Z2949 121),(R (R Z4611 u56 56) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z6132 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1822,Z3325,Z4958⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5427 u93 93) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 Z1080 54),(R Z6652 u99 99),(R u54 Z1080 54),(R u54 Z1080 54)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3619⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z5595 u56 56) u100 100) u120 120),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1336,Z7003,Z1336,Z1336⟩,Z2646,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1634,(R Z7754 u28 28),Z1634,Z1634⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u84 Z902 84),Z6240,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1897,Z3378,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5472 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z6762,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3696⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1389,(R Z7220 u99 99),Z1389,Z1389⟩,(R u84 Z2696 84),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R Z650 u93 93),Z5976,(R Z650 u93 93),(R Z650 u93 93)⟩,(R u1 Z1672 1),(R u121 Z3058 121),(R (R (R Z4810 u56 56) u76 76) u120 120)⟩,⟨⟨Z943,Z6368,Z943,Z943⟩,Z1957,Z3433,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5323 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1009 84),Z6472,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u71 Z2019 71),Z3506⟩,⟨⟨Z268,(R Z5511 u93 93),Z268,Z268⟩,⟨(R (R Z1204 u20 20) u56 56),Z6861,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,(R u57 Z2509 57),Z3803⟩,⟨⟨Z452,(R (R (R Z5751 u56 56) u120 120) u127 127),Z452,Z452⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7547 u99 99),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2842,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u80 Z798 80),Z6056,(R u80 Z798 80),(R u80 Z798 80)⟩,(R Z1759 u100 100),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R (R Z4886 u56 56) u76 76) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5403,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z6564 u28 28),Z1032,Z1032⟩,(R u121 Z2112 121),Z3589⟩,⟨⟨(R u7 Z314 7),(R (R Z5565 u93 93) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1265 121),Z6899,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2608 u118 118),Z3866⟩,⟨⟨(R Z489 u76 76),(R Z5828 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1569,(R Z7713 u99 99),Z1569,Z1569⟩,(R u121 Z2955 121),(R (R (R Z4662 u56 56) u112 112) u120 120)⟩,⟨⟨(R u65 Z856 65),Z6152,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1830,Z3333,(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5432,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z6684,Z1105,Z1105⟩,Z2187,Z3644⟩,⟨⟨(R u7 Z338 7),(R (R Z5622 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1340,Z7102,Z1340,Z1340⟩,Z2661,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1639,(R Z7769 u99 99),Z1639,Z1639⟩,(R u57 Z3020 57),(R (R (R Z4727 u56 56) u120 120) u127 127)⟩,⟨⟨(R u84 Z906 84),(R Z6256 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z1920 u117 117),Z3386,(R (R Z5205 u56 56) u120 120)⟩⟩,⟨⟨⟨Z156,(R (R Z5485 u56 56) u120 120),Z156,Z156⟩,⟨(R u7 Z1145 7),Z6810,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2346,Z3713⟩,⟨⟨(R u1 Z392 1),(R Z5693 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z7252 u28 28),Z1393,Z1393⟩,(R u54 Z2722 54),(R (R Z4303 u56 56) u120 120)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5990 u28 28),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,(R u65 Z1703 65),(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4833 u76 76)⟩,⟨⟨(R u84 Z948 84),Z6400,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1968,Z3443,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5346,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1013 84),(R Z6496 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2035,Z3545⟩,⟨⟨Z289,(R Z5519 u93 93),Z289,Z289⟩,⟨Z1210,Z6884,Z1210,Z1210⟩,(R u121 Z2541 121),Z3823⟩,⟨⟨Z459,(R (R Z5780 u56 56) u120 120),Z459,Z459⟩,⟨(R u126 Z1542 126),(R Z7595 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R Z2874 u117 117) u120 120),(R Z4483 u100 100)⟩,⟨⟨(R (R u80 (R Z808 u79 79) 80) u112 112),(R Z6076 u99 99),(R (R u80 (R Z808 u79 79) 80) u112 112),(R (R u80 (R Z808 u79 79) 80) u112 112)⟩,(R Z1764 u100 100),(R (R (R Z3315 u112 112) u120 120) u127 127),(R (R (R Z4900 u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5414 u117 117) u127 127),Z35,Z35⟩,⟨Z1049,Z6584,Z1049,Z1049⟩,(R u121 Z2121 121),Z3595⟩,⟨⟨(R u71 Z319 71),(R (R Z5577 u93 93) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),Z6923,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2613,Z3881⟩,⟨⟨Z500,(R (R Z5835 u56 56) u120 120),Z500,Z500⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z7739 u28 28),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R u121 Z2959 121),Z4686⟩,⟨⟨(R Z887 u20 20),Z6192,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z1839 u44 44),Z3352,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5440 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u118 118),(R Z6724 u99 99),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u108 Z2219 108),Z3656⟩,⟨⟨(R u71 Z361 71),(R (R Z5640 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R Z7132 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2665 u99 99),(R (R (R Z4038 u56 56) u76 76) u120 120)⟩,⟨⟨Z615,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z615,Z615⟩,⟨(R u80 Z1646 80),(R Z7798 u99 99),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u57 Z3030 57),(R Z4749 u76 76)⟩,⟨⟨Z910,Z6272,Z910,Z910⟩,Z1924,Z3413,(R (R Z5219 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5495 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),(R Z6832 u99 99),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2391 126),Z3733⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,(R Z7272 u99 99),Z1427,Z1427⟩,(R Z2745 u61 61),Z4350⟩,⟨⟨(R u80 Z680 80),(R Z6002 u99 99),(R u80 Z680 80),(R u80 Z680 80)⟩,Z1723,(R u108 Z3105 108),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u84 Z997 84),Z6416,(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z1976 u118 118),Z3452,(R (R Z5274 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5370 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),Z6516,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z2078 u100 100) u112 112),Z3551⟩,⟨⟨Z293,(R (R Z5538 u93 93) u117 117),Z293,Z293⟩,⟨Z1222,Z6889,Z1222,Z1222⟩,(R Z2556 u117 117),Z3854⟩,⟨⟨Z473,(R (R (R Z5787 u56 56) u120 120) u127 127),Z473,Z473⟩,⟨Z1553,(R Z7612 u99 99),Z1553,Z1553⟩,(R u57 Z2940 57),Z4559⟩,⟨⟨(R u1 Z817 1),Z6108,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1790,Z3320,Z4946⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5421 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z6628,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u121 Z2128 121),Z3614⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6993 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2632,(R Z3895 u76 76)⟩,⟨⟨Z517,(R (R (R (R Z5847 u56 56) u112 112) u117 117) u120 120),Z517,Z517⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7747 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2963 121),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨(R u84 Z894 84),(R Z6208 u99 99),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1888,Z3359,Z5031⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5460 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u118 118),(R Z6754 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z3670⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5649 u117 117) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1375,(R Z7156 u99 99),Z1375,Z1375⟩,Z2674,(R (R Z4109 u56 56) u120 120)⟩,⟨⟨Z625,Z5960,Z625,Z625⟩,Z1654,(R u57 Z3034 57),(R (R Z4795 u76 76) u117 117)⟩,⟨⟨(R Z938 u20 20),Z6352,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u54 Z1943 54),Z3424,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5500 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z6843 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R u111 (R Z2450 u79 79) 111) u112 112) u127 127),Z3756⟩,⟨⟨(R u65 Z428 65),(R (R Z5729 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1435 84),(R Z7357 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u62 (R u54 Z2789 54) 62),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨(R u80 Z691 80),Z6024,(R u80 Z691 80),(R u80 Z691 80)⟩,Z1735,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4856 u56 56) u76 76) u120 120)⟩,⟨⟨(R u84 Z1001 84),Z6432,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1987 7),Z3489,(R (R Z5300 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5310 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1006 84),Z6460,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u111 (R u71 Z2012 71) 111),Z3501⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5506 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),Z6851,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u47 47) u64 64),Z3789⟩,⟨⟨Z443,(R (R (R Z5747 u56 56) u117 117) u120 120),Z443,Z443⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7526 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2837,(R Z4392 u93 93)⟩,⟨⟨(R u7 Z716 7),Z6040,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1756,(R u126 Z3203 126),(R (R Z4876 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5387 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1022 84),(R Z6548 u28 28),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u57 Z2089 57),Z3570⟩,⟨⟨(R u7 Z305 7),(R Z5561 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),(R Z6894 u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2596,Z3862⟩,⟨⟨Z486,(R (R (R Z5815 u56 56) u120 120) u127 127),Z486,Z486⟩,⟨Z1560,(R Z7692 u28 28),Z1560,Z1560⟩,(R u121 Z2950 121),(R Z4623 u112 112)⟩,⟨⟨(R u65 Z847 65),Z6136,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1824,Z3326,(R (R Z4963 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z6656,Z1082,Z1082⟩,(R u108 Z2173 108),Z3620⟩,⟨⟨Z334,(R (R Z5605 u56 56) u120 120),Z334,Z334⟩,⟨Z1337,Z7011,Z1337,Z1337⟩,Z2652,(R Z3998 u76 76)⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5859 u117 117) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u80 Z1635 80),(R Z7757 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4722 u56 56) u120 120)⟩,⟨⟨(R u84 Z903 84),Z6244,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1898,Z3382,(R (R Z5054 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5478 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6772 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3707⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,(R Z7231 u99 99),Z1390,Z1390⟩,(R u84 Z2701 84),Z4246⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5980,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,(R u65 Z1692 65),(R u121 Z3059 121),(R (R Z4818 u76 76) u93 93)⟩,⟨⟨(R u84 Z944 84),(R Z6376 u99 99),(R u84 Z944 84),(R u84 Z944 84)⟩,Z1961,Z3434,(R (R Z5244 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5324 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1010 84),Z6476,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u111 (R u71 Z2023 71) 111),Z3517⟩,⟨⟨Z269,(R Z5513 u93 93),Z269,Z269⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6864 u99 99),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u57 Z2518 57),Z3806⟩,⟨⟨Z453,(R (R Z5765 u56 56) u120 120),Z453,Z453⟩,⟨(R Z1473 u61 61),(R Z7581 u99 99),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R Z2848 u56 56),(R (R (R Z4411 u56 56) u93 93) u120 120)⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),Z6060,(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,(R Z1760 u100 100),(R (R Z3233 u61 61) u64 64),(R (R (R Z4891 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5405 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z6568 u28 28),Z1044,Z1044⟩,(R u121 Z2115 121),Z3591⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z5569 u56 56) u93 93) u112 112) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),Z6900,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2610,Z3868⟩,⟨⟨(R Z490 u76 76),(R (R Z5829 u56 56) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1574,(R Z7716 u99 99),Z1574,Z1574⟩,(R u121 Z2956 121),(R Z4666 u112 112)⟩,⟨⟨Z864,Z6168,Z864,Z864⟩,Z1831,Z3337,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5433,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z6688,Z1108,Z1108⟩,Z2189,Z3645⟩,⟨⟨(R u7 Z340 7),(R (R Z5629 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z7123,Z1341,Z1341⟩,(R Z2662 u99 99),(R (R Z4023 u76 76) u112 112)⟩,⟨⟨Z599,(R (R Z5866 u56 56) u120 120),Z599,Z599⟩,⟨(R u80 Z1640 80),Z7771,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u57 Z3021 57),(R Z4745 u76 76)⟩,⟨⟨Z907,Z6260,Z907,Z907⟩,(R Z1921 u117 117),Z3388,(R Z5208 u93 93)⟩⟩,⟨⟨⟨Z159,(R Z5487 u127 127),Z159,Z159⟩,⟨(R u7 Z1146 7),(R Z6811 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2380 126),Z3715⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1421,(R Z7255 u28 28),Z1421,Z1421⟩,(R u54 Z2723 54),Z4306⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5992 u28 28),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u65 Z1704 65),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4835 u56 56) u76 76) u120 120)⟩,⟨⟨(R u84 Z950 84),Z6404,(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z1971 u118 118),Z3445,(R Z5264 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5348 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1014 84),Z6500,(R u84 Z1014 84),(R u84 Z1014 84)⟩,Z2041,Z3546⟩,⟨⟨Z290,(R (R (R Z5528 u93 93) u100 100) u117 117),Z290,Z290⟩,⟨(R u84 Z1213 84),Z6885,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u121 Z2542 121),Z3830⟩,⟨⟨Z461,(R (R (R Z5783 u56 56) u117 117) u120 120),Z461,Z461⟩,⟨(R u126 Z1544 126),(R Z7596 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z4502 u56 56) u100 100) u120 120)⟩,⟨⟨(R (R u80 (R (R Z809 u76 76) u79 79) 80) u112 112),Z6080,(R (R u80 (R (R Z809 u76 76) u79 79) 80) u112 112),(R (R u80 (R (R Z809 u76 76) u79 79) 80) u112 112)⟩,Z1773,Z3317,(R (R (R Z4901 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5415 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),Z6596,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u121 Z2123 121),Z3596⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1282 u93 93),(R Z6949 u28 28),(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2619,Z3883⟩,⟨⟨Z503,(R (R (R Z5836 u56 56) u120 120) u127 127),Z503,Z503⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z7741 u28 28) u99 99),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u121 Z2960 121),Z4688⟩,⟨⟨(R Z888 u20 20),(R Z6196 u28 28),(R Z888 u20 20),(R Z888 u20 20)⟩,Z1876,Z3353,(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5441,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1125 u118 118),(R Z6738 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u111 (R u108 Z2222 108) 111),Z3661⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5644 u56 56) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1369,(R Z7135 u28 28),Z1369,Z1369⟩,Z2666,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩,⟨⟨Z620,(R (R Z5871 u117 117) u127 127),Z620,Z620⟩,⟨(R u80 Z1649 80),(R Z7801 u99 99),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u57 Z3031 57),(R Z4779 u76 76)⟩,⟨⟨Z915,Z6276,Z915,Z915⟩,Z1925,Z3417,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5496 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1161 71),(R Z6839 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2393 126),Z3737⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1429 84),(R Z7273 u99 99),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4355 u117 117)⟩,⟨⟨(R u80 Z681 80),(R Z6004 u99 99),(R u80 Z681 80),(R u80 Z681 80)⟩,Z1724,(R u108 Z3114 108),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120)⟩,⟨⟨(R u84 Z998 84),Z6420,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1977,Z3454,(R (R Z5289 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1018 84),Z6528,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R (R Z2079 u100 100) u120 120),Z3563⟩,⟨⟨Z294,(R (R (R Z5539 u56 56) u93 93) u120 120),Z294,Z294⟩,⟨(R u84 Z1225 84),Z6890,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2560,Z3858⟩,⟨⟨Z476,(R (R Z5793 u56 56) u120 120),Z476,Z476⟩,⟨Z1554,(R Z7613 u99 99),Z1554,Z1554⟩,(R u57 Z2941 57),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),Z6120,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1791,Z3321,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5423 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z6632 u99 99),Z1076,Z1076⟩,Z2136,Z3615⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z6994 u28 28) u99 99),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2634,(R Z3974 u76 76)⟩,⟨⟨Z519,(R (R (R Z5850 u56 56) u112 112) u120 120),Z519,Z519⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z7749 u28 28) u99 99),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u121 Z2964 121),(R Z4716 u117 117)⟩,⟨⟨Z897,Z6212,Z897,Z897⟩,Z1893,Z3372,(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5461 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z6756,Z1129,Z1129⟩,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z3675⟩,⟨⟨(R u71 Z366 71),(R (R Z5650 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,Z7165,Z1376,Z1376⟩,Z2680,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨Z632,Z5962,Z632,Z632⟩,Z1659,(R u121 Z3046 121),(R (R (R Z4796 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z940 u20 20),Z6356,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z1946 u46 46),Z3425,(R (R (R Z5232 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5502 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6846 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R u111 (R Z2451 u79 79) 111) u112 112) u127 127),Z3759⟩,⟨⟨(R u65 Z430 65),(R Z5739 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1438 84),(R Z7360 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u62 (R u54 Z2790 54) 62),(R Z4383 u93 93)⟩,⟨⟨(R u80 Z692 80),Z6028,(R u80 Z692 80),(R u80 Z692 80)⟩,Z1743,(R u126 Z3195 126),(R Z4862 u76 76)⟩,⟨⟨(R u84 Z1002 84),Z6444,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1990 7),Z3491,(R (R Z5304 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1007 84),Z6464,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u71 Z2013 71),Z3503⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z6856 u99 99),Z1182,Z1182⟩,(R (R (R (R Z2479 u16 16) u44 44) u47 47) u64 64),Z3795⟩,⟨⟨Z446,(R Z5748 u117 117),Z446,Z446⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7532 u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2838,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u7 Z719 7),Z6048,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1757,(R u126 Z3209 126),(R (R (R Z4880 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5394 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z6550 u28 28),Z1023,Z1023⟩,(R u57 Z2091 57),Z3572⟩,⟨⟨(R u7 Z306 7),(R (R Z5562 u93 93) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1253 57),Z6895,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2602,Z3863⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5820 u56 56) u112 112) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1565,(R Z7698 u99 99),Z1565,Z1565⟩,(R u121 Z2953 121),Z4627⟩,⟨⟨(R u65 Z849 65),Z6138,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1825,Z3327,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5429 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z6668,Z1088,Z1088⟩,(R u108 Z2175 108),Z3633⟩,⟨⟨(R u7 Z335 7),(R (R Z5614 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1338,(R Z7017 u99 99),Z1338,Z1338⟩,Z2657,(R Z4006 u76 76)⟩,⟨⟨Z548,(R (R Z5860 u56 56) u120 120),Z548,Z548⟩,⟨Z1637,(R Z7761 u28 28),Z1637,Z1637⟩,Z3018,(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R u84 Z904 84),Z6248,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1902,Z3384,(R (R (R Z5055 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5481 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z6796 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2320 u46 46) u61 61),Z3708⟩,⟨⟨Z387,(R (R (R Z5677 u56 56) u100 100) u120 120),Z387,Z387⟩,⟨Z1391,(R Z7241 u99 99),Z1391,Z1391⟩,(R u84 Z2707 84),Z4283⟩,⟨⟨Z652,Z5984,Z652,Z652⟩,(R u65 Z1694 65),(R u121 Z3060 121),(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨(R u84 Z945 84),Z6380,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1963,Z3437,(R Z5246 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5332 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1011 84),Z6488,(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z2030,Z3519⟩,⟨⟨Z270,(R (R Z5517 u93 93) u117 117),Z270,Z270⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z6867 u99 99),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R u57 Z2521 57),Z3818⟩,⟨⟨Z454,(R (R (R Z5771 u56 56) u112 112) u120 120),Z454,Z454⟩,⟨(R u126 Z1539 126),(R (R Z7590 u28 28) u99 99),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4456 u117 117)⟩,⟨⟨(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112),(R Z6064 u28 28),(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112),(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112)⟩,(R Z1761 u100 100),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z4895 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5409 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z6576 u99 99),Z1046,Z1046⟩,(R u121 Z2117 121),Z3593⟩,⟨⟨(R u7 Z317 7),(R (R Z5573 u93 93) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R Z6910 u99 99),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2611 u118 118),Z3875⟩,⟨⟨(R Z492 u76 76),(R Z5831 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z7733 u28 28),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,(R u121 Z2957 121),(R Z4667 u112 112)⟩,⟨⟨Z882,Z6172,Z882,Z882⟩,Z1834,Z3341,(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5435,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z6712,Z1114,Z1114⟩,(R (R Z2210 u44 44) u47 47),Z3649⟩,⟨⟨(R u7 Z341 7),(R Z5631 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z7129 u28 28),Z1358,Z1358⟩,(R Z2663 u99 99),(R Z4026 u76 76)⟩,⟨⟨Z606,(R (R (R Z5867 u56 56) u120 120) u127 127),Z606,Z606⟩,⟨Z1641,(R Z7777 u99 99),Z1641,Z1641⟩,(R u57 Z3022 57),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z908,Z6264,Z908,Z908⟩,(R Z1922 u117 117),Z3390,Z5209⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5489 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1148 7),(R Z6819 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2382 126),Z3716⟩,⟨⟨(R u65 Z415 65),(R Z5696 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1422 84),(R Z7258 u99 99),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u54 Z2729 54),(R Z4311 u127 127)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5996,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,(R Z1706 u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4838 u76 76) u100 100)⟩,⟨⟨(R u84 Z952 84),Z6408,(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z1974 u118 118),Z3446,(R (R Z5265 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5349 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1015 84),(R Z6508 u99 99),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R Z2053 u56 56),Z3547⟩,⟨⟨Z291,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),Z291,Z291⟩,⟨(R u84 Z1219 84),Z6887,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2547 121),Z3833⟩,⟨⟨Z462,(R (R Z5785 u117 117) u127 127),Z462,Z462⟩,⟨(R u126 Z1545 126),(R Z7598 u99 99),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2876 u120 120) u127 127),Z4523⟩,⟨⟨Z811,Z6084,Z811,Z811⟩,Z1787,Z3318,(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z6600,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u121 Z2125 121),Z3611⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,(R Z6964 u99 99),Z1288,Z1288⟩,Z2620,Z3885⟩,⟨⟨Z514,(R Z5838 u112 112),Z514,Z514⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z7743 u28 28),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R u121 Z2961 121),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u84 Z891 84),Z6200,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1879,Z3355,Z5019⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u118 118),Z6743,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u108 Z2271 108),Z3663⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,Z7147,Z1372,Z1372⟩,Z2668,(R Z4042 u76 76)⟩,⟨⟨Z621,(R (R (R Z5872 u56 56) u120 120) u127 127),Z621,Z621⟩,⟨(R u80 Z1651 80),Z7810,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u57 Z3032 57),(R (R (R Z4781 u56 56) u76 76) u120 120)⟩,⟨⟨Z917,Z6288,Z917,Z917⟩,(R u54 Z1927 54),Z3418,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5498 u127 127),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1163 71),(R Z6840 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2394 126),Z3738⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1431 84),(R Z7276 u99 99),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4358 u56 56) u120 120)⟩,⟨⟨Z683,Z6008,Z683,Z683⟩,Z1726,(R u108 Z3117 108),(R Z4849 u76 76)⟩,⟨⟨(R u84 Z999 84),(R Z6424 u99 99),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1981 7),Z3456,(R Z5291 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5378 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),Z6532,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3564⟩,⟨⟨Z295,(R (R Z5541 u93 93) u127 127),Z295,Z295⟩,⟨(R Z1232 u120 120),(R Z6891 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u54 Z2573 54),Z3859⟩,⟨⟨Z483,(R (R Z5808 u56 56) u120 120),Z483,Z483⟩,⟨Z1556,(R Z7616 u99 99),Z1556,Z1556⟩,(R u57 Z2947 57),Z4591⟩,⟨⟨(R u65 Z840 65),Z6124,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1819,Z3322,(R (R Z4949 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5425 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z6636 u99 99),Z1077,Z1077⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3616⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1317,(R Z6996 u28 28),Z1317,Z1317⟩,Z2635,(R Z3986 u76 76)⟩,⟨⟨Z535,(R (R (R (R Z5851 u56 56) u112 112) u120 120) u127 127),Z535,Z535⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z7752 u28 28) u99 99),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4718 u117 117) u127 127)⟩,⟨⟨Z899,Z6216,Z899,Z899⟩,Z1894,Z3373,(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5463 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6757 u99 99),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),Z3689⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,(R Z7181 u99 99),Z1384,Z1384⟩,(R (R Z2689 u20 20) u56 56),(R Z4240 u117 117)⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5964,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,(R u1 Z1663 1),(R u121 Z3047 121),(R Z4797 u76 76)⟩,⟨⟨(R Z941 u20 20),Z6360,(R Z941 u20 20),(R Z941 u20 20)⟩,Z1951,Z3427,(R (R Z5234 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6847 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R u111 (R Z2452 u79 79) 111) u112 112) u127 127),Z3760⟩,⟨⟨(R u65 Z431 65),(R (R Z5740 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1443 u76 76),(R Z7494 u99 99),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4387 u93 93)⟩,⟨⟨(R u80 Z693 80),Z6030,(R u80 Z693 80),(R u80 Z693 80)⟩,Z1744,(R u126 Z3198 126),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u84 Z1003 84),Z6448,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u7 Z1993 7),Z3495,(R (R (R Z5307 u56 56) u117 117) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22241 ok22241)
